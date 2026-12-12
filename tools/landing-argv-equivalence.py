"""Prove that converting landing.yml's expressions to env lookups changes no argv.

For every step whose script carried an expression, the body is run twice in a stub
environment: once as it was (each expression replaced by a sentinel that contains a
space, so a quoting mistake changes the word count), and once as it is now (the same
sentinel supplied through the variable the step binds). Every external command is a
stub that prints its argv, so the two runs are compared argv by argv.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

import yaml

BEFORE = '/tmp/landing-before.yml'
AFTER = '.github/workflows/landing.yml'
MAP = json.load(open('/tmp/landing-map.json'))

EXPR = re.compile(r'\$\{\{\s*([^}]+?)\s*\}\}')


def steps_with_expressions(path):
    doc = yaml.safe_load(open(path))
    out = {}
    for job in doc.get('jobs', {}).values():
        for step in job.get('steps', []):
            run = step.get('run')
            if run and EXPR.search(run):
                out[step.get('name') or step.get('id') or '?'] = run
    return out


def sentinel(i):
    # a space and a colon: a quoting slip shows up as a different word count
    return 'SEN T%d:value' % i


def body_lines(run):
    """The script as bash sees it: the block scalar's content, dedented."""
    return run


STUB = '''#!/bin/sh
{ printf 'ARGV'; for a in "$@"; do printf '\\x1f%s' "$a"; done; printf '\\n'; } >> "$ARGV_LOG"
printf 'STUB:%s\\n' "$*"
exit 0
'''

BASE_CMDS = ['gh', 'git', 'tar', 'zip', 'unzip', 'dot', 'dpkg-deb', 'rpm', 'rpmbuild',
             'appimagetool', 'sha256sum', 'md5sum', 'install', 'cp', 'mv', 'mkdir', 'rm',
             'ls', 'cat', 'sed', 'awk', 'grep', 'head', 'tail', 'cut', 'wc', 'find',
             'chmod', 'chown', 'file', 'ldd', 'objdump', 'strip', 'rsvg-convert',
             'convert', 'python3', 'patch', 'diff', 'sort', 'tr', 'xargs', 'test',
             'stat', 'readlink', 'basename', 'dirname', 'touch', 'gzip', 'bzip2',
             'xz', 'zstd', 'ar', 'readelf', 'strings', 'date', 'sleep', 'true', 'false']


def make_stubs(dirpath, bodies):
    names = set(BASE_CMDS)
    for body in bodies:
        for line in body.split('\n'):
            s = line.strip()
            m = re.match(r'^([a-z][a-z0-9_.-]+)\s', s)
            if m:
                names.add(m.group(1))
            for m in re.finditer(r'\$\(\s*([a-z][a-z0-9_.-]+)', s):
                names.add(m.group(1))
            for m in re.finditer(r'\|\s*([a-z][a-z0-9_.-]+)', s):
                names.add(m.group(1))
    skip = {'set', 'if', 'then', 'else', 'fi', 'for', 'do', 'done', 'while', 'case', 'esac',
            'echo', 'printf', 'export', 'local', 'return', 'exit', 'cd', 'shift', 'read'}
    made = []
    for n in sorted(names - skip):
        p = os.path.join(dirpath, n)
        with open(p, 'w') as f:
            f.write(STUB)
        os.chmod(p, 0o755)
        made.append(n)
    return made


def run_body(body, extra_env, workdir, tag):
    log = os.path.join(workdir, 'argv-%s.log' % tag)
    open(log, 'w').close()
    env = {
        'PATH': os.path.join(workdir, 'bin'),
        'ARGV_LOG': log,
        'GITHUB_OUTPUT': os.path.join(workdir, 'out-%s.txt' % tag),
        'GITHUB_STEP_SUMMARY': os.path.join(workdir, 'sum-%s.txt' % tag),
        'GITHUB_SHA': 'SENTINELSHA',
        'RUNNER_TEMP': os.path.join(workdir, 'rt'),
        'HOME': workdir,
        'PWD': os.path.join(workdir, 'cwd'),
    }
    os.makedirs(env['RUNNER_TEMP'], exist_ok=True)
    os.makedirs(env['PWD'], exist_ok=True)
    env.update(extra_env)
    # `set -e` would stop at the first command the stub environment cannot satisfy -
    # `./target/release/sigha` is a path, not a stub - and the lines after it would go
    # uncompared. The quoting is what this measures, so the body runs with -e off.
    body = re.sub(r'(?m)^\s*set -[a-z]*e[a-z]*.*$', ':', body)
    script = os.path.join(workdir, 'step-%s.sh' % tag)
    with open(script, 'w') as f:
        f.write(body)
    syntax = subprocess.run(['/bin/bash', '-n', script], capture_output=True, text=True)
    proc = subprocess.run(['/bin/bash', script], cwd=env['PWD'], env=env,
                          capture_output=True, text=True, timeout=120)
    return {
        'syntax': syntax.returncode,
        'syntax_err': syntax.stderr.strip(),
        'rc': proc.returncode,
        'stderr': proc.stderr.strip(),
        'argv': open(log).read(),
        'stdout': proc.stdout,
    }


def main():
    before = steps_with_expressions(BEFORE)
    after_doc = yaml.safe_load(open(AFTER))
    after_steps = {}
    for job in after_doc.get('jobs', {}).values():
        for step in job.get('steps', []):
            after_steps[step.get('name') or step.get('id') or '?'] = step

    # var name -> expression, per converted step, keyed by the step's position
    var_map = {}
    for entry in MAP:
        var_map.update(entry['vars'])

    work = tempfile.mkdtemp(prefix='landing-argv-')
    bodies = list(before.values())
    os.makedirs(os.path.join(work, 'bin'), exist_ok=True)
    make_stubs(os.path.join(work, 'bin'), bodies)

    same = 0
    differ = []
    for name, run in before.items():
        step = after_steps.get(name)
        if step is None or not step.get('run'):
            differ.append((name, 'step not found after conversion'))
            continue
        exprs = []
        for m in EXPR.finditer(run):
            if m.group(1) not in exprs:
                exprs.append(m.group(1))
        sent = {e: sentinel(i) for i, e in enumerate(exprs, 1)}

        before_body = EXPR.sub(lambda m: sent[m.group(1)], run)

        # after: the step's env binds a variable per expression
        env = step.get('env') or {}
        extra = {}
        for var, value in env.items():
            m = EXPR.fullmatch(str(value).strip())
            if m and m.group(1) in sent:
                extra[var] = sent[m.group(1)]
        after_body = step['run']

        b = run_body(before_body, {}, work, 'before')
        a = run_body(after_body, extra, work, 'after')
        if b['syntax'] != 0 or a['syntax'] != 0:
            differ.append((name, 'bash -n: before=%s after=%s %s %s'
                           % (b['syntax'], a['syntax'], b['syntax_err'], a['syntax_err'])))
            continue
        # Two stubs in one pipeline (`rpm ... | awk ...`) append to the same log from
        # separate processes, so their order races. The multiset of invocations is what
        # the conversion could change; the interleaving is this harness's own noise.
        if sorted(b['argv'].split('\n')) != sorted(a['argv'].split('\n')):
            differ.append((name, 'argv differs:\n--- before\n%s\n--- after\n%s'
                           % (b['argv'], a['argv'])))
            continue
        same += 1

    print('steps compared: %d' % len(before))
    print('argv identical: %d' % same)
    print('differ: %d' % len(differ))
    for name, why in differ:
        print('\n== %s\n%s' % (name, why))
    shutil.rmtree(work, ignore_errors=True)
    return 0 if not differ else 1


if __name__ == '__main__':
    sys.exit(main())

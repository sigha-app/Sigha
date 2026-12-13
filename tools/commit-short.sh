#!/bin/sh
# The commit a build names, as exactly eight characters.
#
# One place decides the shell side of this. `git rev-parse --short` prints the
# shortest prefix unique in *this* clone, so a shallow macOS checkout answered
# seven where the linux job answered eight; `--short=8` only asks for at least
# eight and git lengthens it silently on a prefix collision. build.rs cuts the
# same eight from the full sha for `sigha --version`, and the version check in
# the workflows compares the two: on c8e7f072 they disagreed and the macOS job
# refused the build.
set -eu
sha="$(git rev-parse HEAD)"
if [ "${#sha}" -lt 8 ]; then
  echo "commit-short: git rev-parse HEAD printed '$sha', which is not a commit sha" >&2
  exit 1
fi
printf '%s\n' "$sha" | cut -c1-8

#!/usr/bin/env bash
# bench.sh: the search matrix, as one table.
#
# `crates/burhan/src/bin/search.rs` walks one statements file at one depth with one
# node cap, and prints one line per goal. What a round needs before it writes a patch
# is the same walk at several depths and several caps, summed: does a wider cap buy a
# closure, and what does the wider cap cost in nodes. That is a loop and an addition,
# not a program - the binary the tree already builds does the walking - so it is a
# script over `search` and not a second search.
#
# Usage:
#   gates/bench.sh --depths "3,6" --nodes "60,120" --goals 601 --with-library 0
#
#   --depths LIST       depths to run, comma-separated            (default: 6)
#   --nodes LIST        node caps to run, comma-separated         (default: 120)
#   --goals N|FILE      the first N entries of `crates/burhan/library.proofs`, or a
#                       `name<TAB>goal` file such as `gates/laws-statements.tsv`
#                                                                (default: 601)
#   --with-library 0|1  pass `--library` to every cell            (default: 0)
#   --search PATH       the `search` binary. Default: $SEARCH, else
#                       `target/release/search`, else `cargo run --release --bin search`
#   --timeout SECS      wall clock per cell, 0 for none           (default: 0)
#   --witness NAME      pass `--witness NAME` to every cell, repeatable (default: none).
#                       A goal whose proof names a witness it cannot spell closes zero
#                       times without this, and that zero is the alphabet's and not the
#                       goal's.
#
# The matrix is depths x nodes. `--with-library` is one value for the whole run and
# not an axis: `search` measured the library at 300 -> 633 nodes on one real goal at
# depth three, so it is a cost the caller chooses and not a dimension to sweep blind.
#
# The table, one row per cell:
#   depth       the depth that cell walked
#   nodes_cap   the cap that cell walked under
#   library     1 when `--library` was passed
#   goals       goals the cell read
#   closed      goals with at least one closing sequence (goals, not sequences)
#   nodes       kernel nodes the walk spent, summed over the goals
#   mean        nodes per goal
#   per_closed  nodes per closed goal, `-` when nothing closed
#   advanced    goals the walk moved into: at least one accepted step and no closure,
#               which is `deepest_open > 0` in `search`'s own line
#   ms          wall clock for the cell
#
# WHAT THIS DOES NOT SAY: a cell is a number about one alphabet at one depth under one
# cap, on the tree named in the header, and about nothing else. `closed` counts goals
# and hides sequences, so a goal that closed in one word and a goal that closed in six
# are one row here. A cell that closes fewer goals than another is not a proof that
# the other alphabet cannot reach them; it is what this walk found before its cap.
#
# Exit codes: 0 the table printed; 1 refused before running anything; 2 a cell failed
# or timed out (a truncated cell would print a smaller `nodes` and look like a saving).

set -euo pipefail

usage() {
  awk '/^# Usage:/{f=1} f && /^#$/{exit} f{sub(/^# ?/, ""); print}' "$0" >&2
}

refuse() {
  echo "bench: REFUSED - $*" >&2
  exit 1
}

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo"

depths="6"
caps="120"
goals="601"
with_library=0
search_bin="${SEARCH:-}"
cell_timeout=0
witnesses=()

while [ $# -gt 0 ]; do
  case "$1" in
    --depths)       depths="${2:?--depths takes a list}"; shift 2 ;;
    --nodes)        caps="${2:?--nodes takes a list}"; shift 2 ;;
    --goals)        goals="${2:?--goals takes a number or a file}"; shift 2 ;;
    --with-library) with_library="${2:?--with-library takes 0 or 1}"; shift 2 ;;
    --search)       search_bin="${2:?--search takes a path}"; shift 2 ;;
    --timeout)      cell_timeout="${2:?--timeout takes seconds}"; shift 2 ;;
    --witness)      witnesses+=("${2:?--witness takes a name}"); shift 2 ;;
    -h|--help)      usage; exit 0 ;;
    *)              echo "bench: unknown argument \`$1\`" >&2; usage; exit 1 ;;
  esac
done

case "$with_library" in 0|1) ;; *) refuse "--with-library is 0 or 1, not \`$with_library\`" ;; esac
case "$cell_timeout" in ''|*[!0-9]*) refuse "--timeout takes a whole number of seconds" ;; esac

# Every list item is a number and nothing else: a depth of `6x` is a typo that would
# otherwise reach `search` as a positional argument and be read as the depth anyway.
for list in "$depths" "$caps"; do
  case "$list" in
    ''|,*|*,|*,,*) refuse "an empty item in the list \`$list\`" ;;
  esac
  IFS=',' read -r -a items <<<"$list"
  for item in "${items[@]}"; do
    case "$item" in
      ''|*[!0-9]*) refuse "\`$item\` in \`$list\` is not a number" ;;
    esac
  done
done

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# THE GOALS FILE IS BUILT FROM THE LIBRARY ITSELF and not from a copy of it: an entry
# that left the library must leave the bench with it, or the table measures a tree that
# is not this one. A number larger than the library is clamped and said out loud.
if [ -f "$goals" ]; then
  goals_file="$goals"
  goals_desc="$goals"
else
  case "$goals" in
    ''|*[!0-9]*) refuse "--goals is a number or a file, and \`$goals\` is neither" ;;
  esac
  goals_file="$work/goals.tsv"
  awk -v want="$goals" '
    /^=== / { name = substr($0, 5); sub(/[ \t]+$/, "", name); next }
    /^goal: / {
      if (name != "" && printed < want) { print name "\t" substr($0, 7); printed++ }
      next
    }
  ' crates/burhan/library.proofs > "$goals_file"
  built="$(wc -l < "$goals_file" | tr -d ' ')"
  if [ "$built" -lt "$goals" ]; then
    echo "bench: --goals $goals but the library holds $built entries; measuring $built" >&2
  fi
  goals_desc="library:$built"
fi
[ -s "$goals_file" ] || refuse "the goals file is empty: \`$goals_desc\`"

# THE BINARY IS NAMED ONCE AND CHECKED BEFORE THE FIRST CELL: a run that dies on cell
# nine because the path was wrong has already printed a header that looks like a run.
run_search=()
if [ -n "$search_bin" ]; then
  [ -x "$search_bin" ] || refuse "--search \`$search_bin\` is not executable"
  run_search=("$search_bin")
elif [ -x "target/release/search" ]; then
  search_bin="target/release/search"
  run_search=("$search_bin")
elif command -v cargo >/dev/null 2>&1; then
  search_bin="cargo run --quiet --release --bin search --"
  run_search=(cargo run --quiet --release --bin search --)
else
  refuse "no \`search\` binary at target/release/search and no cargo to build one; pass --search PATH"
fi

tree="$(git rev-parse --short HEAD 2>/dev/null || echo unknown)"

echo "# bench depths=$depths nodes=$caps goals=$goals_desc with_library=$with_library witnesses=${witnesses[*]:-none} tree=$tree search=$search_bin"
printf 'depth\tnodes_cap\tlibrary\tgoals\tclosed\tnodes\tmean\tper_closed\tadvanced\tms\n'

best_closed=-1
best_nodes=-1
best_row=""

IFS=',' read -r -a depth_items <<<"$depths"
IFS=',' read -r -a cap_items <<<"$caps"

for depth in "${depth_items[@]}"; do
  for cap in "${cap_items[@]}"; do
    out="$work/out-$depth-$cap.txt"
    err="$work/err-$depth-$cap.txt"
    args=("$goals_file" --depth "$depth" --nodes "$cap")
    if [ "$with_library" = 1 ]; then args+=(--library); fi
    for w in ${witnesses[@]+"${witnesses[@]}"}; do args+=(--witness "$w"); done

    started="$(date +%s%N 2>/dev/null || echo 0)"
    rc=0
    if [ "$cell_timeout" != 0 ] && command -v timeout >/dev/null 2>&1; then
      timeout "$cell_timeout" "${run_search[@]}" "${args[@]}" >"$out" 2>"$err" || rc=$?
    else
      "${run_search[@]}" "${args[@]}" >"$out" 2>"$err" || rc=$?
    fi
    if [ "$rc" != 0 ]; then
      tail -3 "$err" >&2 || true
      if [ "$rc" = 124 ]; then
        echo "bench: cell depth=$depth nodes=$cap TIMED OUT after ${cell_timeout}s. A truncated cell prints a smaller nodes and looks like a saving, so the table stops here." >&2
      else
        echo "bench: cell depth=$depth nodes=$cap failed with exit $rc. The table stops here." >&2
      fi
      exit 2
    fi
    finished="$(date +%s%N 2>/dev/null || echo 0)"
    if [ "$started" != 0 ] && [ "$finished" != 0 ]; then
      ms=$(( (finished - started) / 1000000 ))
    else
      ms=0
    fi

    # The per-goal line is `name<TAB>nodes=..<TAB>deepest_open=..<TAB>closed=..` and the
    # sequence lines under it start with a tab, so a field that begins `nodes=` is the
    # one line per goal and nothing else.
    read -r closed nodes_total advanced seen < <(awk -F'\t' '
      $2 ~ /^nodes=/ {
        goals++
        for (i = 2; i <= NF; i++) { split($i, kv, "="); v[kv[1]] = kv[2] }
        nodes += v["nodes"]
        if (v["closed"] + 0 > 0) closed++
        if (v["deepest_open"] + 0 > 0) advanced++
        delete v
      }
      END { printf "%d %d %d %d\n", closed, nodes, advanced, goals }
    ' "$out")

    if [ "$seen" -eq 0 ]; then
      echo "bench: cell depth=$depth nodes=$cap printed no goal lines; search said nothing and a silent cell is not a zero." >&2
      exit 2
    fi

    row="$(awk -v d="$depth" -v cap="$cap" -v lib="$with_library" -v g="$seen" \
               -v c="$closed" -v n="$nodes_total" -v a="$advanced" -v ms="$ms" 'BEGIN {
      mean = (g > 0) ? n / g : 0
      pc = (c > 0) ? sprintf("%.1f", n / c) : "-"
      printf "%d\t%d\t%d\t%d\t%d\t%d\t%.1f\t%s\t%d\t%d", d, cap, lib, g, c, n, mean, pc, a, ms
    }')"

    if [ "$closed" -gt "$best_closed" ] ||
       { [ "$closed" -eq "$best_closed" ] && { [ "$best_nodes" -lt 0 ] || [ "$nodes_total" -lt "$best_nodes" ]; }; }; then
      best_closed="$closed"
      best_nodes="$nodes_total"
      best_row="$row"
    fi
    printf '%s\n' "$row"
  done
done

# THE BEST CELL IS THE ONE THAT CLOSED THE MOST GOALS, and among equals the one that
# spent the fewest nodes. A tie on both is not broken: the first cell reached wins, and
# the table still shows the other with the same numbers, so the choice costs nothing.
if [ -n "$best_row" ]; then
  printf 'BEST\t%s\n' "$best_row"
fi

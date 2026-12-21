#!/bin/bash
# OpenBeaver: record solved targets on top of the LATEST main and push, retrying if someone
# else pushed in between. Used by the record and proof-submission workflows; runs no Lean code.
#   tools/record_push.sh RESULT_JSON
# Any local commits not yet on main (e.g. a submitted proof file) are pushed first; a new
# proof file never conflicts, so a plain rebase is enough for them. The task list is then
# re-recorded from scratch on each attempt, so a conflict on data/tasks.json cannot happen.
set -u
result="$1"
git config user.name "openbeaver-bot"
git config user.email "41898282+github-actions[bot]@users.noreply.github.com"
for i in 1 2 3 4 5 6 7 8; do
  git fetch -q origin main
  if [ -n "$(git log origin/main..HEAD --oneline)" ]; then
    git rebase -q origin/main || { git rebase --abort; echo "rebase of local commits failed"; exit 1; }
    git push -q origin HEAD:main || { sleep $((3 * i)); continue; }
    git fetch -q origin main
  fi
  git reset -q --hard origin/main
  python3 tools/record_solved.py "$result" "$(date -u +%F)" > changes.txt
  python3 tools/make_feed.py > feed.xml
  if git diff --quiet; then echo "Nothing to record."; exit 0; fi
  git add data/tasks.json feed.xml
  git commit -q -m "Record Lean-verified results" -m "$(cat changes.txt)"
  if git push -q origin HEAD:main; then cat changes.txt; exit 0; fi
  echo "push raced with another update; retrying on the latest main"
  sleep $((3 * i))
done
echo "FAILED: could not record after 8 attempts"; exit 1

#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "${1-}" != "--locked" ]; then
  exec python3 ./with-lock.py sh ./build.sh --locked
fi
rc=0
{
  printf '%s\n' '$ lean --version'
  lean --version &&
  printf '%s\n' '$ lake build' &&
  lake build &&
  printf '%s\n' '$ lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean' &&
  lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
} > build.log.raw 2>&1 || rc=$?
sed -E 's@(/Users|/home)/[^[:space:]:]+@[local-path]@g' build.log.raw > build.log
rm -f build.log.raw
printf 'exit=%s\n' "$rc" >> build.log
cat build.log
exit "$rc"

#!/bin/bash
# Write a paper for every test file: bash bench/papers.sh [names...]   (needs bench/*-out/*.json)
cd "$(dirname "$0")/.." && mkdir -p bench/papers && export PYTHONIOENCODING=utf-8
one() {
  if [[ $1 == Putnam* ]]; then
    y=${1:6:4}; f=bench/putnam-out/$1.json; about=(--about "Problem ${1:10} of the $y Putnam competition")
  else f=bench/goedel-v3-out/$1.json; about=(); fi
  python paper.py --from-json "$f" "${about[@]}" --out "bench/papers/$1.pdf" > "bench/papers/$1.run.txt" 2>&1
  echo "$1: $(tail -2 "bench/papers/$1.run.txt" | tr '\n' ' ')"
}
export -f one
printf '%s\n' "${@:-A15 A16 A29 A36 A51 A73 Putnam1962A3 Putnam1962A4 Putnam1962A5 Putnam1962A6 Putnam1962B1 Putnam1962B2 Putnam1962B3 Putnam1962B5 Putnam1963A2}" \
  | tr ' ' '\n' | xargs -P 4 -I{} bash -c 'one {}'

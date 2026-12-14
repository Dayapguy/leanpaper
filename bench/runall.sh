#!/bin/bash
source ~/.elan/env
mkdir -p ~/out
cd ~/gp
for row in $(~/venv/bin/python -c "import json; print(' '.join(str(a['row']) for a in json.load(open('attempts.json'))))"); do
  decls=$(~/venv/bin/python -c "import json; a=[x for x in json.load(open('attempts.json')) if x['row']==$row][0]; print(' '.join(a['decls']))")
  start=$(date +%s)
  PYTHONIOENCODING=utf-8 python3 ~/leanpaper/leanpaper.py ~/gp $decls --file GP/A$row.lean --no-llm --skeleton \
    --json ~/out/A$row.json --out ~/out/A$row.html > ~/out/A$row.skel.txt 2> ~/out/A$row.err
  echo "A$row exit=$? $(( $(date +%s) - start ))s"
done
echo ALL_DONE

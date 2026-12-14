#!/bin/bash
set -e
sudo apt-get update -q >/dev/null && sudo apt-get install -y -q git curl python3-venv >/dev/null
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none >/dev/null
source ~/.elan/env
python3 -m venv ~/venv && ~/venv/bin/pip install -q pyarrow
mkdir -p ~/gp/GP && cd ~/gp
echo 'leanprover/lean4:v4.34.0' > lean-toolchain
cat > lakefile.toml <<'T'
name = "gp"
defaultTargets = ["GP"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.34.0"

[[lean_lib]]
name = "GP"
T
echo 'import Mathlib' > GP.lean
lake update 2>&1 | tail -2
lake exe cache get 2>&1 | tail -2
curl -sSfL -o ~/val.parquet https://huggingface.co/datasets/PrincetonPLI/Goedel-Prover-V3-train/resolve/main/iter2/val.parquet
echo SETUP_DONE

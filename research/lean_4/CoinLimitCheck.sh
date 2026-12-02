#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
worker=$(pwd)
base=/root/Projectless/2026-12-01/read-https-lefttosolve-com-join-txt/work
export PATH="$base/lean-4.33.1-linux/bin:$PATH"
ref=refs/remotes/upstream/inspect-174718-lean4
git -C oma show "$ref:statements/mo-119134.lean" > fc/OMAStatements/S_mo_119134.lean
git -C oma show "$ref:reductions/mo-119134.R1.lean" > fc/OMAReductions/R_mo_119134_R1.lean
cd fc
lake build OMAReductions.R_mo_119134_R1
lake env lean "$worker/${1:-CoinFlipPoisson.lean}"
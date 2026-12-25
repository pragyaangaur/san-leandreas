#!/bin/sh
# Compile the Lean game to web/game.wasm. wasm-opt is optional and only makes the file faster.
set -e
cd "$(dirname "$0")/.."
lake build Wasm wasmc SL.Main
lake env .lake/build/bin/wasmc SL.Main .lake/game.wasm
if [ -z "$RAW" ] && command -v wasm-opt >/dev/null; then
  # -O3 takes several minutes on this file and -O2 takes half a minute
  wasm-opt -O2 --enable-bulk-memory --enable-nontrapping-float-to-int --enable-mutable-globals .lake/game.wasm -o web/game.wasm
else cp .lake/game.wasm web/game.wasm; fi
ls -l web/game.wasm

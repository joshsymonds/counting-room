#!/usr/bin/env bash
set -euo pipefail
: "${LLAMA_BIN:?Set LLAMA_BIN to the directory containing libllama.b9842.so}"
: "${TINYLLAMA_GGUF:?Set TINYLLAMA_GGUF to the TinyLlama Q8_0 model file}"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
cd "$(dirname "$0")"
python3 -B law.py
python3 -B tail.py

"""TinyLlama CPU replay for the pinned llama.cpp b9842 Linux x64 ABI."""
import ctypes as c
import hashlib
import os
from pathlib import Path
from struct import unpack
import sys
import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
BIN = Path(os.environ["LLAMA_BIN"]).resolve()
MODEL = Path(os.environ["TINYLLAMA_GGUF"]).resolve()

# include/llama.h:240,291,336. Unchanged fields grouped by ABI layout.
P, I, B = c.c_void_p, c.c_int, c.c_bool


class Model(c.Structure):
    _fields_ = [("lists", P*2), ("ngl", I), ("split", I*2), ("ptrs", P*4), ("flags", B*8)]


class Context(c.Structure):
    _fields_ = [("ctx", I), ("batch", I), ("ubatch", I), ("seq", I), ("rs", I),
                ("outputs", I), ("threads", I), ("threads_batch", I), ("kind", I),
                ("modes", I*3), ("flash", I), ("rope", I*8), ("eval", P*2),
                ("k", I), ("v", I), ("abort", P*2), ("flags", B*6),
                ("samplers", P), ("count", c.c_size_t), ("other", P)]


class Batch(c.Structure):
    _fields_ = [("n", I)] + [(key, P) for key in "tokens h pos counts ids logits".split()]


library = BIN / "libllama.b9842.so"
# The staging symbols and struct layouts are specific to this build.
digest = "c6947087e0ada78baf86e84884c74a94d844e6d2ef4345e9275fa5f9e47f6234"
assert hashlib.sha256(library.read_bytes()).hexdigest() == digest
lib = c.CDLL(str(library))


def bind(name, ret, *args):
    return c.CFUNCTYPE(ret, *args)((name, lib))


@c.CFUNCTYPE(None, I, c.c_char_p, P)
def errors(level, msg, _):
    if level == 4:
        sys.stderr.buffer.write(msg)


get_logits = bind("llama_get_logits", P, P)
decode = bind("llama_decode", I, P, Batch)
free = bind("llama_free", None, P)


def run(ctx, pos, tokens, outputs=None):
    n = len(tokens)
    ids = (I*n)(*tokens)
    positions = (I*n)(*range(pos, pos+n))
    if outputs is None:
        outputs = n
    flags = (c.c_int8*n)(*([0]*(n-outputs) + [1]*outputs))
    batch = Batch(n, c.addressof(ids), None,
                  c.addressof(positions), None, None, c.addressof(flags))
    rc = decode(ctx, batch)
    assert rc == 0, rc
    if outputs:
        return unpack(f"<{outputs*32000}f", c.string_at(get_logits(ctx), outputs*32000*4))


def softmax(x):
    p=np.exp(x-x.max(axis=-1,keepdims=True))
    return p/p.sum(-1,keepdims=True)

"""Finite continuation tree. Evaluate the checked CPU decoder without exporting logits."""
import os
import numpy as np
import cpu as lib
from cpu import c

WORDS="One day/morning a/the little/big girl/boy saw/found a red/blue dog/cat in/near the"
BITS=np.unpackbits(np.arange(256,dtype='u1')[:,None],axis=1)
CHILDREN=[(),(0,),(1,),(0,0),(0,1),(1,0),(1,1)]


def teacher(template=WORDS):
    import hashlib
    with lib.MODEL.open("rb") as f:
        assert hashlib.file_digest(f,"sha256").hexdigest()=="f5dd458612bcc24e6f55ae5863293869465583c99fd696c572c9505c866f368a"
    P,I,B=lib.P,lib.I,lib.B
    call=lib.bind
    call("llama_log_set",None,P,P)(lib.errors,None)
    assert call("ggml_backend_load",P,c.c_char_p)(os.fsencode(lib.BIN/"libggml-cpu-x64.so"))
    call("llama_backend_init",None)()
    mp=call("llama_model_default_params",lib.Model)()
    mp.ngl=0
    model=call("llama_model_load_from_file",P,c.c_char_p,lib.Model)(os.fsencode(lib.MODEL),mp)
    assert model
    vocab=call("llama_model_get_vocab",P,P)(model)
    vocab_size=call("llama_vocab_n_tokens",I,P)(vocab)
    assert vocab_size==32000
    cp=call("llama_context_default_params",lib.Context)()
    cp.ctx=cp.batch=cp.ubatch=cp.outputs=256
    cp.threads=cp.threads_batch=1
    result=np.empty((7,256,vocab_size),dtype='f')
    pair=[2654,7254]
    for i,row in enumerate(BITS):
        bits=iter(row)
        text=" ".join(w.split("/")[next(bits)] if "/" in w else w for w in template.split())
        arr=(I*256)()
        n=call("llama_tokenize",I,P,c.c_char_p,I,P,I,B,B)(vocab,text.encode(),len(text),arr,256,True,False)
        assert n==12
        assert arr[8]==pair[row[5]]
        for j,suffix in enumerate(CHILDREN):
            ctx=call("llama_init_from_model",P,P,lib.Context)(model,cp)
            assert ctx
            ids=arr[:n]+[pair[b] for b in suffix]
            result[j,i]=lib.softmax(np.array(lib.run(ctx,0,ids,outputs=1)))
            lib.free(ctx)
    call("llama_model_free",None,P)(model)
    call("llama_backend_free",None)()
    return result


def cuts(y):
    grams=[]
    for p in y:
        a=np.sqrt(p.astype(float))
        grams.append(a@a.T)
    joint=np.mean(grams,axis=0)
    e,u=np.linalg.eigh(joint)
    for tol in (.05,.01,.001):
        def rank(g):
            spectrum=np.linalg.eigvalsh(g)[::-1]
            return 1+np.searchsorted(spectrum.cumsum(),(1-tol)*spectrum.sum())
        print("energy loss",tol,"individual",list(map(int,map(rank,grams))),"joint",rank(joint))
    r=8
    for g in grams:
        print("rank8 separate / shared loss", *np.round([1-np.linalg.eigvalsh(g)[-r:].sum()/256,
            1-np.trace(u[:,-r:].T@g@u[:,-r:])/256],6))


if __name__=="__main__":
    y=teacher()
    cuts(y)
    from distinguish import study
    study(y)
    from closure import experiment
    experiment(y)
    from repair import measure
    measure(y,BITS)
    from sparse import compare
    compare(y,BITS)

"""Find and independently reproduce high growing consecutive deletion events."""
import argparse
import heapq
import json
from pathlib import Path
import struct
import subprocess
from verify_global import checkpoints,decode,RECORD

ROOT=Path(__file__).resolve().parent
def z(n):return int(str(n).replace('0',''))
def locate(data,keys,mild):
    top=[]
    keymap={k:i for i,k in enumerate('abc')}
    for k in keys:
        cap=checkpoints(data/('371916-global-'+k+'.log'))[-1][0]
        if k=='a':cap=min(cap,1000190133959)
        with (data/('371916-global-'+k+'.bin')).open('rb') as f:
            while True:
                block=f.read(72*16384)
                if not block:break
                for pos in range(0,len(block)-71,72):
                    n,state=decode(block[pos:pos+72])
                    if n>=cap:break
                    entry=(sum(state),n,keymap[k],state)
                    if len(top)<4000:heapq.heappush(top,entry)
                    elif entry>top[0]:heapq.heapreplace(top,entry)
    best=None
    for _,start,ki,initial in top:
        k='abc'[ki];state=initial;last=None;clean=0
        for n in range(start,start+150):
            raw=sum(state);zeros=str(raw).count('0');step=(state[1],state[2],state[3],z(raw))
            if zeros:
                if last and raw>last['raw'] and (not mild or last['zeros']==1 and last['preceding_clean']>=5) and n-last['n']<=32:
                    if best is None or last['raw']>best['raw']:
                        best=dict(last,chunk=k,next_n=n,next_raw=raw,next_state=state)
                last=dict(n=n,raw=raw,state=state,preceding_clean=clean,zeros=zeros)
                clean=0
            else:clean+=1
            state=step
    assert best is not None
    return best
def main(data,keys,out,mild):
    result=locate(data,keys,mild)
    logs=checkpoints(data/('371916-global-'+result['chunk']+'.log'))
    n=result['n'];pad=result['preceding_clean']
    assert not mild or pad>=5
    i,state=next(q for q in reversed(logs) if q[0]<n-pad)
    replay=out.with_suffix('.log')
    subprocess.run([str(ROOT/'tetra_group5'),str(i),str(n-pad),*map(str,state),str(replay),str(out.with_suffix('.bin'))],check=True)
    _,window=checkpoints(replay)[-1]
    trajectory=[]
    for j in range(n-pad,result['next_n']+1):
        raw=sum(window);zeros=str(raw).count('0')
        trajectory.append(dict(n=j,state=window,raw=raw,zero_count=zeros))
        if j==n:assert tuple(result['state'])==window and zeros==result['zeros']
        elif j==result['next_n']:assert tuple(result['next_state'])==window and raw>result['raw'] and zeros>0
        else:assert zeros==0
        window=(*window[1:],z(raw))
    result['independent_start']=(i,state)
    result['verified_trajectory']=trajectory
    out.write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k!='verified_trajectory'})
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=ROOT)
    p.add_argument('--chunks',default='a')
    p.add_argument('--any-event',action='store_true')
    p.add_argument('--output',type=Path,default=ROOT/'tetra-drift-witness.json')
    args=p.parse_args();main(args.data,args.chunks,args.output,not args.any_event)
"""Certify a terminal marked quartet over each contiguous early-stop range."""
from pathlib import Path
import hashlib,json,struct,subprocess
from verify_global import RECORD,decode,checkpoints
w=Path(__file__).resolve().parent
def segment(name):
    prefix=w/('371916-global-'+name+'.log')
    log=checkpoints(prefix)
    assert all(0<q[0]-p[0]<=10**9 for p,q in zip(log,log[1:]))
    if name in 'bc':
        old=checkpoints(w/('371916-interrupted-'+name+'.log'))
        assert dict(log)[old[-1][0]]==old[-1][1]
    return (name,log,prefix.with_suffix('.bin'))
def run(keys):
    segments=[segment(k) for k in keys]
    for x,y in zip(segments,segments[1:]):assert x[1][-1]==y[1][0]
    start=segments[0][1][0][0];end=segments[-1][1][-1][0]
    with segments[-1][2].open('rb') as f:
        lo,hi=0,f.seek(0,2)//72
        while lo<hi:
            mid=(lo+hi)//2;f.seek(72*mid);n,_=decode(f.read(72))
            if n<end:lo=mid+1
            else:hi=mid
        f.seek((lo-1)*72);target=f.read(72);t,tup=decode(target)
    found=[];count=0;certs=[]
    for key,logs,p in segments:
        n0=logs[0][0];cap=min(t+1,logs[-1][0])
        last=n0-1;sub=0;digest=hashlib.sha256()
        with p.open('rb')as f:
            while block:=f.read(72*8192):
                reached=False
                for pos in range(0,len(block)-71,72):
                    row=block[pos:pos+72];n,a,ah=struct.unpack_from('<3Q',row)
                    if n>=cap:reached=True;break
                    assert n>last and ((ah<<64)+a)%1000000==123456
                    last=n;sub+=1;digest.update(row)
                    if row[8:]==target[8:]:found.append(n)
                if reached:break
        count+=sub
        certs.append(dict(chunk=key,start=logs[0],end=logs[-1],ledger_records=sub,sha256_through_witness=digest.hexdigest()))
    assert found==[t]
    base,state=next(q for q in reversed(segments[-1][1]) if q[0]<t)
    replay=w/('final-'+keys+'-cross.log')
    subprocess.run([str(w/('native_group5.exe' if (w/'native_group5.exe').exists() else 'tetra_group5')),str(base),str(t),*map(str,state),str(replay),str(replay.with_suffix('.bin'))],check=True)
    assert checkpoints(replay)[-1]==(t,tup)
    return dict(start=start,through_checkpoint=end,terminal_marked_index=t,terminal_marked_tuple=tup,terminal_occurrences=found,markers_compared=count,independent_terminal_start=(base,state),segments=certs,period_lower_bound_if_start_at_most_range_start=t-start)
result={k:run(k) for k in ['ab','c']}
(w/'final-partial-result.json').write_text(json.dumps(result,indent=2))
for k,v in result.items():print(k,{x:y for x,y in v.items() if x!='segments'},flush=True)

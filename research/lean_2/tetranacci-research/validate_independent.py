"""Verify the independently replayed half-open intervals tile the requested prefix."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from verify_global import checkpoints,decode,RECORD,PARTS,END

ROOT=Path(__file__).resolve().parent
def verify(data,out,partial):
    rows=[json.loads(line) for line in (data/'tetra-integer-audit.jsonl').read_text().splitlines()]
    result=[];allmarks=0
    for i,k in enumerate('abc'):
        start,anchor=PARTS[i]
        end=PARTS[i+1][0] if i+1<len(PARTS) else END
        idx=start;count=0
        paths=sorted((r for r in rows if r['chunk']==k),key=lambda q:q['start'])
        for row in paths:
            if row['start']!=idx:
                if partial and idx<row['start']:break
                raise ValueError(f'gap, overlap or duplicate in {k} at {idx}')
            assert row['end']-idx==row['steps']>0 and row['markers']>=0
            idx=row['end'];count+=row['markers']
        if not partial:assert idx==end,(k,idx,end)
        if idx>start:
            log=checkpoints(data/('371916-global-'+k+'.log'))
            assert log[0]==(start,anchor)
            known=dict(log);assert idx in known
            if idx==end and i+1<len(PARTS):assert known[idx]==PARTS[i+1][1]
            ledger=data/('371916-global-'+k+'.bin')
            bytecount=ledger.stat().st_size
            with ledger.open('rb') as f:
                # The primary emits records for both endpoints. Each audit job covers [start,end).
                lo,hi=0,bytecount//RECORD.size
                while lo<hi:
                    mid=(lo+hi)//2
                    f.seek(mid*RECORD.size);n,_=decode(f.read(RECORD.size))
                    if n<idx:lo=mid+1
                    else:hi=mid
                assert lo==count,(k,idx,lo,count)
        allmarks+=count
        result.append(dict(chunk=k,start=start,end=idx,expected_end=end,steps=idx-start,markers=count))
        if idx<end:break
    total=sum(r['steps'] for r in result)
    assert total==result[-1]['end']
    obj=dict(independently_replayed_contiguous_steps=total,matched_markers_half_open=allmarks,chunks=result)
    if not partial:
        assert total==END
        obj['source_sha256']=sha256((ROOT/'tetranacci_independent.cpp').read_bytes()).hexdigest()
        obj['audit_log_sha256']=sha256((data/'tetra-integer-audit.jsonl').read_bytes()).hexdigest()
    out.write_text(json.dumps(obj,indent=2)+'\n');print(json.dumps(obj))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',type=Path,default=ROOT)
    p.add_argument('--output',type=Path,default=ROOT/'tetra-independent-result.json')
    p.add_argument('--partial',action='store_true')
    a=p.parse_args();verify(a.data.resolve(),a.output.resolve(),a.partial)
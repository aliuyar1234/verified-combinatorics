"""Collect surviving rank-six seeds from the projection and lookahead outputs."""
import argparse
import json
from pathlib import Path
from seed_tree import read_seed

p=argparse.ArgumentParser()
p.add_argument('logs',type=Path)
p.add_argument('destination',type=Path)
args=p.parse_args()
out=['{']
for cap in (1,2,3,4):
    seed_lines=[line for line in (args.logs/f'projection-cap-{cap}.txt').read_text().splitlines()
                if line.startswith('survivor')]
    records=(args.logs/f'query2-{cap}.txt').read_text().splitlines()
    assert len(records)==1+len(seed_lines) and records[-1].startswith('total')
    live=[]
    for record in records[:-1]:
        idx,verdict,*_=record.split()
        if verdict=='open':
            rows=read_seed(seed_lines[int(idx)],6)
            live.append('    '+json.dumps({'id':int(idx),'rows':rows},separators=(',',':')))
    out.extend([f'  "{cap}": [',',\n'.join(live),'  ]'+(',' if cap<4 else '')])
out.append('}')
args.destination.write_text('\n'.join(out)+'\n')

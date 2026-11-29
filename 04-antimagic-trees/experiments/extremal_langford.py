"""Independently verify the extremal perfect Langford construction."""
def check(d):
    t=2*d-1
    pairs=[(i, t+(2*i)%t) for i in range(t)]
    assert sorted(p for pair in pairs for p in pair)==list(range(2*t))
    assert sorted(b-a for a,b in pairs)==list(range(d,d+t))
for d in range(1,1001):
    check(d)
print('Perfect Langford extremal family: every defect 1..1000 passed.')

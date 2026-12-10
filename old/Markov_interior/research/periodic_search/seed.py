from bisect import bisect_left,bisect_right
from fractions import Fraction
from pathlib import Path
import json,sys
from prepare import derivative_reference,state_r_bounds

base=Path('Markov_interior/certificates/original')
old=json.loads(base.with_suffix('.meta.json').read_text())
old_bits=base.with_suffix('.alive.bin').read_bytes()
old_ids={(x,p,tuple(w)):i for i,(x,p,w) in enumerate(old['keys'])}
G=old['grid']
cuts0=[Fraction(old['base'])**k for k in range(old['low'],old['high']+2)]
nb0=len(cuts0)-1
mask={}
for filename in sys.argv[1:]:
    out=Path(filename)
    m=json.loads(out.with_suffix('.meta.json').read_text())
    assert m['grid']==G
    cuts=[Fraction(m['base'])**k for k in range(m['low'],m['high']+2)]
    forbidden=tuple(m['language'].split(','))
    sides=[]
    for (l,p,w),a in zip(m['keys'],m['prototypes']):
        oldid=old_ids[(l,p,tuple(w[-old['memory']:]))]
        word=''.join(map(str,a)); tail=''.join(map(str,w))
        r=state_r_bounds((l,p,tail),word)
        x=derivative_reference(word,forbidden)
        z=derivative_reference(word,forbidden,m['periodic_anchor_digit'])
        scales=sorted(((1+y*z)/(1+y*x))**2 for y in r)
        if scales[0]==scales[1]==1:
            g=(Fraction(1),)*2
        else:
            k=1<<72
            g=(Fraction(int((scales[0]*k).floor()),k),Fraction(int((scales[1]*k).ceil()),k))
        sides.append((oldid,g))
    results=bytearray()
    maps={}
    for i,x in sides:
        for j,y in sides:
            factors=y[0]/x[1],y[1]/x[0]
            if factors not in maps:
                pairs=[]
                for a,b in zip(cuts,cuts[1:]):
                    l,h=a*factors[0],b*factors[1]
                    if l<cuts0[0] or h>cuts0[-1]:
                        pairs.append(None)
                    else:
                        pairs.append((bisect_right(cuts0,l)-1,bisect_left(cuts0,h)-1))
                maps[factors]=pairs
            key=i,j
            if key not in mask:
                offset=(i*len(old_ids)+j)*nb0*G
                mask[key]=[int.from_bytes(old_bits[offset+k*G:offset+(k+1)*G],'little') for k in range(nb0)]
            mask0=mask[key]
            for pair in maps[factors]:
                if pair is None:
                    results.extend(bytes(G))
                    continue
                l,h=pair
                z=mask0[l]
                for k in range(l+1,h+1):
                    z &= mask0[k]
                results.extend(z.to_bytes(G,'little'))
    out.with_suffix('.seed.bin').write_bytes(results)
    print(out,sum(results),len(results),flush=True)

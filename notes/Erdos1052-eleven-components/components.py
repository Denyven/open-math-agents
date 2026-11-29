"""Enumerate unitary-perfect candidates with a fixed count of odd prime powers.

Normalize the still-required unitary divisor ratio to N/D. The dyadic part
exponent equals sum v2(x+1) over all odd prime powers minus one. Every odd
factor of D must occur among the unseen components. The final odd component
is forced for a proposed exponent. Only ordinary integer arithmetic is used.
"""
from collections import Counter
from functools import lru_cache
from math import gcd, isqrt
import argparse
import json
import gzip
import time
from array import array
from bisect import bisect_left, bisect_right

parser = argparse.ArgumentParser()
parser.add_argument('--odd', type=int, default=8)
parser.add_argument('--window', type=int, default=1000000)
parser.add_argument('--forced-only',action='store_true',help='Generate powers directly whenever every remaining odd prime base is already forced')
parser.add_argument('--shifted',action='store_true',help='Enumerate admissible shifts for the only still-unforced odd base')
parser.add_argument('--control',action='store_true',help='Follow the published twelve-component solution as a positive control')
parser.add_argument('--common-floor',action='store_true',help='Use only the minimum denominator for each odd component in the ratio bound')
parser.add_argument('--residue-floors',action='store_true',help='Use the coprimality of consumed prime bases to bound remaining powers and the binary exponent')
parser.add_argument('--known-support',action='store_true',help='Reuse exact factorizations of consumed components and prune immediately when every remaining base is forced')
parser.add_argument('--sieve',type=int,default=0,help='Enumerate odd prime powers up to this bound with Eratosthenes')
parser.add_argument('--relax-chosen',action='store_true',help='Explore extra composite odd candidates as an overapproximation')
parser.add_argument('--relax-terminal',action='store_true',help='Explore final odd components without checking prime power')
parser.add_argument('--small-primes',type=str,default='',help='Reject a chosen value divisible by a listed prime unless it is a pure power of it')
parser.add_argument('--trace',help='Write the exact branch choices and arithmetic hints to a gzipped JSON trace')
parser.add_argument('--prefix',default='',help='Restrict to a given increasing list of initial odd components')
parser.add_argument('--frontier',help='Save all unresolved intervals, including the search parameters')
args = parser.parse_args()
if args.odd<1 or args.window<0 or args.sieve<0:
    parser.error('The odd component count must be positive and the window and sieve must be nonnegative')
if args.known_support and args.relax_chosen:
    parser.error('--known-support requires actual prime-power components')
composite_powers={}
small_primes=tuple(int(p) for p in args.small_primes.split(',') if p)
def passes_small_primes(x):
    for p in small_primes:
        if x%p==0:
            t=x
            while t%p==0:t//=p
            if t!=1:return False
    return True
def prime_power_table(limit):
    if limit<3:return bytearray(),array('I')
    prime=bytearray(b'\x01')*(limit+1)
    prime[0]=prime[1]=0
    for t in range(2,isqrt(limit)+1):
        if prime[t]:prime[t*t::t]=bytes((limit-t*t)//t+1)
    pp=prime.copy()
    for t in range(3,isqrt(limit)+1,2):
        if not prime[t]:continue
        v=t*t
        while v<=limit:
            pp[v]=1;composite_powers[v]=t;v*=t
    return pp,array('I',(x for x in range(3,limit+1,2) if pp[x]))
pp, prime_powers=prime_power_table(args.sieve)

control=(3,7,11,13,19,37,79,109,157,313,625) if args.control else ()
if control: assert args.odd==len(control) and not args.prefix
follow=control or tuple(int(t) for t in args.prefix.split(',') if t)
if len(follow)>args.odd or any(x<3 or x%2==0 for x in follow) or tuple(sorted(set(follow)))!=follow:
    parser.error('The prefix must consist of increasing positive odd components within the requested length')
count = Counter()
depths = Counter()
blocks = []
solutions = []
max_window = (0, ())
started = time.monotonic()
trace = []

@lru_cache(maxsize=65536)
def factors(n):
    values = []
    q = 2
    while q*q <= n:
        if n % q == 0:
            a = 0
            while n % q == 0:
                n //= q
                a += 1
            values.append((q,a))
        q = 3 if q == 2 else q+2
    if n != 1:
        values.append((n,1))
    return tuple(values)

def even_exponent(x):
    return (x & -x).bit_length()-1

def possible_seed(numerator, bases, weight):
    # Each unseen prime power contributes either 1 or v2(p+1) to the weight.
    exponents={weight+len(bases)-1}
    for p,_ in bases:
        extra=even_exponent(p+1)-1
        exponents|={a+extra for a in exponents}
    for a in exponents:
        seed=(1<<a)+1
        rest=seed//gcd(seed,numerator)
        for p,_ in bases:
            while rest%p==0:
                rest//=p
        if rest==1:
            return True
    return False

def strip_bases(n,bases):
    present=[]
    for p in bases:
        if n%p==0:
            e=0
            while n%p==0:
                n//=p;e+=1
            present.append((p,e))
    return n,present

def visit(prefix, k, N, D, selected, twos, used_bases=(), denominator=None):
    global max_window
    depths[len(prefix)] += 1
    lo = prefix[-1]+2 if prefix else 3
    def record(reason,**fields):
        if args.trace:
            row=dict(prefix=prefix,k=k,state=[N,D,lo,selected,twos],rule=reason,**fields)
            trace.append(row)
            return row
    if N <= D:
        record('ratio')
        return
    if k == 1:
        record('terminal')
        # If (1+1/x)(1+1/y)=N/D, x<=y, both x,y <= D*(1+3*D/(N-D)).
        # The smaller u satisfies u*(N-D)<=3D, the larger v satisfies
        # v=[D*(u+1)]/[(N-D)*u-D] <= D*(u+1).
        limit = D*(1+3*D//(N-D))
        a = max(1,twos)
        while (E:=1<<a)<=limit:
            den = (N-D)*E-D
            if den>0:
                x,r=divmod(D*(E+1),den)
                if not r and x>=lo and x%2 and gcd(x,selected)==1 and a==twos+even_exponent(x+1)-1 and (args.relax_terminal or len(factors(x))==1):
                    if len(prefix)<len(follow) and x!=follow[len(prefix)]:
                        a+=1
                        continue
                    answers=tuple(prefix)+(x,E)
                    from math import prod
                    assert prod(y+1 for y in answers)==2*prod(answers)
                    solutions.append(answers)
            a+=1
        count['final']+=1
        return

    # Odd primes still needed in the reduced denominator have distinct
    # prime-power suppliers. Track them using the small shifted factors.
    if gcd(selected,D)>1:
        record('used')
        return
    F=denominator if denominator is not None else [(r,a) for r,a in factors(D) if r!=2]
    if len(F)>k:
        record('too_many',forced=F[:k+1])
        count['too_many_primes']+=1
        return
    if args.residue_floors and len(F)==k and not possible_seed(N,F,twos):
        count['dyadic_support']+=1
        record('dyadic_support',forced=F)
        return
    # A positive remaining product requires (E+1)/E < N/D.
    a=max(1,twos+k-1,(D//(N-D)).bit_length())
    if args.residue_floors:
        # Used bases are coprime to the remaining components. A factor of a
        # shift supported there must divide N, with its full multiplicity.
        used_square=selected*selected
        for _ in range(32):
            if N%gcd((1<<a)+1,used_square)==0:
                break
            a+=1
        lo=max(lo,D//(N-D)+1)
        lo+=1-lo%2
    E=1<<a
    assert N*E>D*(E+1)
    def enough(m):
        if args.common_floor:
            return D*(E+1)*(m+1)**k>=N*E*m**k
        num=D*(E+1); den=N*E
        for r,v in F:
            w=r**v
            while w<m: w*=r
            if args.residue_floors:
                for _ in range(12):
                    if N%gcd(w+1,used_square)==0:
                        break
                    w*=r
            num*=w+1
            den*=w
        left=k-len(F)
        return num*(m+1)**left>=den*m**left
    if not enough(lo):
        record('floor')
        return
    left=lo;right=lo+1
    while enough(right):
        right*=2
    while right-left>1:
        mid=(left+right)//2
        if enough(mid):left=mid
        else:right=mid
    n_choices=(left-lo)//2+1
    if n_choices>max_window[0]:max_window=(n_choices,tuple(prefix))
    if (args.forced_only and len(F)==k) or (args.shifted and len(F)==k-1):
        choices=set()
        for r,e in F:
            x=r**e
            while x<lo:x*=r
            while x<=left:
                choices.add(x);x*=r
        if len(F)==k:
            count['forced_windows']+=1
        else:
            # If x has the one missing prime base, all later odd bases are
            # exactly the forced bases. The balance implies x+1 divides
            # N * 2^a * x * product(later parts). As gcd(x,x+1)=1, all
            # its other odd prime powers divide N with full multiplicity.
            forced={r for r,_ in F}
            allowed=[(2,None)]+[(r,None) for r in forced]
            if args.known_support:
                spare,numerator_factors=strip_bases(N,(2,)+used_bases)
                assert spare==1
            else:
                numerator_factors=factors(N)
            allowed.extend((r,e) for r,e in numerator_factors if r>2 and r not in forced)
            def shifts(i,v):
                if i==len(allowed):
                    if lo+1<=v<=left+1 and v%2==0:choices.add(v-1)
                    return
                r,bound=allowed[i];e=0
                while v<=left+1 and (bound is None or e<=bound):
                    shifts(i+1,v);v*=r;e+=1
            shifts(0,1)
            count['shift_windows']+=1
        choices=sorted(choices)
    else:
        if n_choices>args.window:
            record('unresolved',cut=left)
            blocks.append((tuple(prefix),lo,left))
            return
        if left<=args.sieve:
            low_index=bisect_left(prime_powers,lo);high_index=bisect_right(prime_powers,left)
            choices=memoryview(prime_powers)[low_index:high_index]
        else:
            choices=range(lo,left+1,2)
    count['bounding_interval_slots']+=n_choices
    count['odd_candidates']+=len(choices)
    if args.trace:
        mode='full' if args.forced_only and len(F)==k else 'shift' if args.shifted and len(F)==k-1 else 'interval'
        row=record(mode,cut=left,forced=F if mode!='interval' else [],children=[])
        if mode=='shift':
            row['numerator_factors']=factors(N)
    for x in choices:
        if len(prefix)<len(follow) and x!=follow[len(prefix)]:continue
        if gcd(x,selected)>1:continue
        if not passes_small_primes(x):continue
        if not args.relax_chosen and not args.known_support:
            if x<=args.sieve:
                if not pp[x]:continue
            elif len(factors(x))!=1:continue
        if len(F)==k and all(x%r for r,_ in F):continue
        N1=N*x;D1=D*(x+1);g=gcd(N1,D1);N1//=g;D1//=g
        if gcd(D1,selected*x)>1: continue
        bases_next=used_bases
        forced_next=None
        if args.known_support:
            if N1<=D1 or (x<=args.sieve and not pp[x]):continue
            after_two=D1>>even_exponent(D1)
            spare,inherited=strip_bases(after_two,(r for r,_ in F))
            if len(inherited)>k-1 or (spare>1 and len(inherited)==k-1):continue
            if len(inherited)==k-1 and not possible_seed(N1,inherited,twos+even_exponent(x+1)):
                count['early_seed']+=1
                continue
            # If a forced base divides this prime power, it is its unique base.
            if x<=args.sieve:
                base=composite_powers.get(x,x)
            else:
                base=next((r for r,_ in F if x%r==0),None)
                if base is not None:
                    leftover,_=strip_bases(x,(base,))
                    if leftover!=1:continue
                else:
                    xf=factors(x)
                    if len(xf)!=1:continue
                    base=xf[0][0]
            bases_next=used_bases+(base,)
            if k>2:
                # After stripping all the old denominator bases, the remainder
                # divides x+1. This avoids factoring a large product afresh.
                assert (x+1)%spare==0
                forced_next=inherited+list(factors(spare))
        if args.trace:row['children'].append(x)
        visit(prefix+[x],k-1,N1,D1,selected*x,twos+even_exponent(x+1),bases_next,forced_next)

visit([],args.odd,2,1,1,0)
if args.trace:
    with gzip.open(args.trace,'wt',encoding='utf-8') as dest:
        json.dump(dict(parameters=vars(args),complete=not blocks,solutions=solutions,nodes=trace),dest,separators=(',',':'))
summary=dict(odd=args.odd,restricted_prefix=follow,complete=not blocks,solutions=solutions,
  unresolved=len(blocks),unresolved_examples=blocks[:10],max_window=max_window,counts=count,
  depths=depths,seconds=round(time.monotonic()-started,2))
if args.frontier:
    with open(args.frontier,'w') as out:
        json.dump(dict(summary,parameters=vars(args),blocks=blocks),out)
print(json.dumps(summary),flush=True)

#!/usr/bin/env python3
"""Verification companion to Jizhou Zhang, An improved upper bound on the
packing density of regular tetrahedra.

Run: python3 -I verify.py   (CPython 3.9+, standard library only).
All mathematical decisions use integers or fractions. No network or files.
This checks the finite computations. The geometric reductions and proofs of
the enclosures are in the paper. No optimized mode (-O or -OO).
"""
from math import comb, isqrt
from functools import cache, lru_cache
from fractions import Fraction

if not __debug__:
    raise RuntimeError("The certificate requires assertions. Remove -O/-OO.")
Q = Fraction


# Integer kernel and angular enclosures

P = 10**20                      # reported ordinate scale
PI = 314159265358979323846      # floor(P*pi)
E = P // 10**11                 # safe absolute padding, in output units
U = 100000 * 2**24              # parent radius in coordinate units
BILLION = 10**9
COEF = tuple(P // (2*i+1) for i in reversed(range(36)))


def constants():
    def series(k, n):
        return sum(Fraction((-1)**i, (2*i+1) * k**(2*i+1)) for i in range(n))
    lower = 16*series(5,20) - 4*series(239,21)
    upper = 16*series(5,21) - 4*series(239,20)
    assert PI < P*lower < P*upper < PI+1
    a = S(0,0,U)
    assert 195913276*P//BILLION < a-E < a+E < 195913277*P//BILLION


def angle(y, x):
    """atan2(y/P,x) in units of 1/P, y nonnegative. Never called at (0,0)."""
    if x < 0:
        return PI - angle(y, -x)
    if not x:
        assert y > 0
        return PI//2
    x *= P
    swap = y > x
    if swap:
        x, y = y, x
    shift = 2*y > x
    if shift:
        y, x = y-x, y+x
    a = (P*y)//x
    assert 2*abs(a) <= P
    t = a*a//P
    h = 0
    for coeff in COEF:
        h = coeff - (t*h)//P
    h = a*h//P
    if shift:
        h += PI//4
    return PI//2-h if swap else h


@lru_cache(131072)
def fractions(d,s,r):
    """S, V times P, each within E. All coordinates are integers."""
    assert d >= 0 and r > 0
    if d >= r or s <= -r:
        return 0,0
    Z = 8*r*r-9*d*d-9*s*s+6*d*s
    if s >= r or Z <= 0:
        if s < r and 3*s <= d:
            return 0,0
        # Difference of cap fractions. t=r makes the subtracted cap empty.
        t = s if 3*d < s < r else r
        return ((t-d)*P//(2*r), (3*(t-d)*r*r+d**3-t**3)*P//(4*r**3))
    z = isqrt(Z*P*P)
    a, b = d-3*s, 3*d-s
    u, v = angle(z,a), angle(z,b)
    g = angle(r*z,r*r-3*d*s)
    area = P*(r*g-d*u+s*v)//(2*PI*r)
    F, G = 8*(r*r-d*d)*u-a*z, 8*(r*r-s*s)*v-b*z
    return area, area + P*(s*G-d*F)//(32*PI*r**3)


def S(d,s,r):
    return fractions(d,s,r)[0]


def V(d,s,r):
    return fractions(d,s,r)[1]


@lru_cache(131072)
def arc(L,b):
    """Half-angle for the circular segment of squared disk radius L."""
    if L <= 0:
        return 0
    z = isqrt(max(0,8*L-b*b)*P*P)
    return angle(z,b)


def disk(L,b):
    if L <= 0:
        return 0
    return L*arc(L,b) - b*isqrt(max(0,8*L-b*b)*P*P)//8


def slope(l,h,a,b,cert):
    """Absolute derivative bound in parent units, times P, before padding."""
    m = 0 if l <= 0 <= h else min(l*l,h*h)
    M = max(l*l,h*h)
    lo = 3*disk(U*U-M,b)*P//(4*PI*U*U)
    hi = 3*disk(U*U-m,a)*P//(4*PI*U*U)
    for r,w in cert:
        L,R = r*r-M, r*r-m
        if R <= 0:
            continue
        amin = 0 if L <= 0 else arc(L if b >= 0 else R,b)
        amax = arc(R,a) if a >= 0 else (PI if L <= 0 else arc(L,a))
        hi -= w*amin*U*P//(2*PI*r*BILLION)
        lo -= w*amax*U*P//(2*PI*r*BILLION)
    return max(abs(lo),abs(hi))


def bound(x,y,l,h,cert):
    """H upper bound times P with the two unpadded variation estimates."""
    assert 0 <= x <= y <= U and -U <= l <= h <= U
    assert (x+y)%2 == (l+h)%2 == 0
    assert len(cert)<=32 and sum(w for r,w in cert)<=2*BILLION
    assert all(3*U <= 100*r <= 100*U and w>=0 for r,w in cert)
    d,s = (x+y)//2, (l+h)//2
    center = V(d,s,U) - sum(w*S(d,s,r) for r,w in cert)//BILLION
    dx = slope(x,y,x-3*h,y-3*l,cert)*(y-d)//U
    ds = slope(l,h,3*x-h,3*y-l,cert)*(h-s)//U
    return center+dx+ds+E,dx,ds


def H(x,y,l,h,cert):
    return bound(x,y,l,h,cert)[0]


# A cap and two neighbors, and the near cap grid

def pair_ok(q, d, e):
    """Necessary test for a pair of caps on the sphere of radius q."""
    return q <= 0 or 10*q*q <= 30*(d*d + e*e) + 49*d*e


def cap_two():
    """One cap and two further neighbors. Entries are (d_lo,d_hi,s_lo,s_hi)."""
    cutoff = 66*U//100
    assert 54*cutoff**3 > 15*U**3
    root = S(0, 0, U)
    radii = [U*i//100 for i in (100, 30, 50, 20, 70, 10, 40, 60, 80, 90, 25, 15, 5)]
    min_volume = tuple(P - root - 4*E - (15*P*U**3 + 1000*r**3 - 1)//(1000*r**3)
                       for r in radii)
    max_area = P - root + 4*E

    @lru_cache(maxsize=20000)
    def upper(d, s):
        return tuple(V(d, s, r) for r in radii)

    @lru_cache(maxsize=20000)
    def lower(d, s):
        return tuple(S(d, s, r) for r in radii)

    def misses(x, y, l, h):
        if y + h < 0:
            return True
        return x > 3*h and 9*(x*x+h*h) - 6*x*h > 8*cutoff**2

    cap = (0, cutoff, U, U)
    wedge = (0, cutoff, -cutoff, U)
    stack = [(cap, wedge, wedge)]
    count = 0
    while stack:
        box = stack.pop()
        count += 1
        if any(misses(*w) for w in box):
            continue
        if any(not pair_ok(box[j][2], box[i][1], box[j][1])
               for i, j in ((0, 1), (0, 2), (1, 2))):
            continue
        if any(a+b+c < m for a,b,c,m in zip(*(upper(x,h) for x,_,_,h in box), min_volume)):
            continue
        if any(a+b+c > max_area for a,b,c in zip(*(lower(y,l) for _,y,l,_ in box))):
            continue

        # Bisect along a longest weighted coordinate. Retain both closed halves.
        i,j = max(((i,j) for i in range(3) for j in (0,2)),
                  key=lambda ij: (box[ij[0]][ij[1]+1]-box[ij[0]][ij[1]])*(2 if ij[1]==0 else 1))
        m = (box[i][j] + box[i][j+1])//2
        assert box[i][j] < m < box[i][j+1], box
        for side in (0,1):
            child = [list(w) for w in box]
            child[i][j+side] = m
            if j == 2:  # enforce s_1 >= s_2
                child[1][2] = max(child[1][2], child[2][2])
                child[2][3] = min(child[1][3], child[2][3])
            if all(w[2] <= w[3] for w in child):
                stack.append(child)
    print("cap with two wedges: nodes", count, flush=True)
    assert count == 440189


def near():
    """One cap at distance at most .475 and three further neighbors."""
    N, K, C = 400, 2000, 190
    events = [[] for _ in range(C+1)]
    for i in range(N):
        for j in range(-i-1, N):
            # Binary search for the first cap interval compatible with this box.
            lo, hi = 1, C+1
            while lo < hi:
                mid = (lo+hi)//2
                if pair_ok(j, i+1, mid):
                    hi = mid
                else:
                    lo = mid+1
            if lo <= C:
                cost = max(0, (S(i+1, j, N)-E)*K//P)
                upper = V(i, j+1, N) + E
                events[lo].append((cost, upper))
    root = S(0,0,N)
    F = [0]*(K+1)
    result = P
    for c in range(1, C+1):
        for k,v in events[c]:
            F[k] = max(F[k],v)
        for k in range(1, K+1):
            F[k] = max(F[k-1], F[k])
        budget = (P-root-S(c,N,N)+2*E)*K//P
        assert 0 <= budget <= K
        total = max(F[i]+F[j]+F[budget-i-j]
                    for i in range(budget//3+1)
                    for j in range(i,(budget-i)//2+1))
        result = min(result, P-root-V(c-1,N,N)-2*E-total)
    print("near cap: minimum scaled void", result)
    assert result == 1008609078098624949
    assert 100000*result >= 1008*P


def run_near():
    cap_two()
    near()


# A far cap and three neighbors

# All radii and cap-distance partition points below are in thousandths.
def scale(n):
    assert U % 1000 == 0
    return (U // 1000) * n


FAR_RADII = tuple(scale(t) for t in
              (1000, 500, 400, 300, 600, 700, 800, 900, 200, 450, 550, 350, 250, 750))
CUTS = (475, 500, 525, 560, 620, 720, 850, 930, 1000)
GAP = 55 * P // 10000
T = scale(470)
W = 10**9
ALPHA = 195913277 * P // 10**9  # strict upper bound, used only if sum(lambda) <= 1
S_MAX = 80408673 * P // 10**8 + 4*E
V_MIN = tuple(80408671 * P // 10**8 - (GAP*U**3 + r**3 - 1)//r**3 - 4*E
              for r in FAR_RADII)


def weights(a):
    # Input a in thousandths. Pairs (radius in thousandths, weight in percent).
    if a < 850:
        pairs = ((500, 30), (1000, 70))
    elif a < 930:
        pairs = ((530, 14), (440, 9), (300, 3), (665, 35), (1000, 31))
    else:
        pairs = ((530, 14), (440, 9), (300, 3), (665, 50))
    return tuple((scale(r), w * (W // 100)) for r, w in pairs)


def impossible(boxes):
    # Each entry is the rectangle [x,y] x [l,h]. The last is the distinguished cap.
    if min(boxes[0][2], boxes[3][0]) >= scale(716):
        return True
    for i in range(3):
        x, y, l, h = boxes[i]
        if y + h < 0:
            return True
        if x > 3*h and 9*(x*x+h*h) - 6*x*h > 8*T*T:
            return True
        # Every preceding slack is at least the current one, as is the cap's.
        for j in range(-1, i):
            z = boxes[j][1]
            if 10*max(l, 0)**2 > 30*(y*y+z*z) + 49*y*z:
                return True
    return False


def children(boxes):
    # Width weighted by 2 in a d coordinate and by 1 in an s coordinate.
    _, i, j = max(((row[j+1]-row[j]) * (2 if j == 0 else 1), i, j)
                     for i, row in enumerate(boxes) for j in (0, 2))
    a, b = boxes[i][j:j+2]
    m = (a+b)//2
    assert a < m < b
    for end in (0, 1):
        new = [list(row) for row in boxes]
        new[i][j+end] = m
        if j == 2:
            assert i < 3
            if end == 0:
                for t in range(i):
                    new[t][2] = max(new[t][2], m)
            else:
                for t in range(i+1, 3):
                    new[t][3] = min(new[t][3], m)
        if all(x <= y and l <= h for x, y, l, h in new):
            yield tuple(map(tuple, new))


def check(a, b):
    cert = weights(a)
    total = sum(w for r, w in cert)
    assert all(w >= 0 for r, w in cert) and total <= W
    # The cap dual score is convex between consecutive radius knots.
    # There is no interior knot in any of the chosen intervals.
    assert all(not scale(a) < r < scale(b) for r, w in cert)
    base = ALPHA*W + (P-ALPHA)*total

    @cache
    def cap(d):
        return ((V(d, U, U)+E)*W - sum((S(d, U, r)-E)*w for r, w in cert))

    @cache
    def dual(row):
        return H(*row, cert)

    @cache
    def surfaces(d, s):
        return tuple(S(d, s, r) for r in FAR_RADII)

    @cache
    def volumes(d, s):
        return tuple(V(d, s, r) for r in FAR_RADII)

    start = ((0, T, -T, U),)*3 + ((scale(a), scale(b), U, U),)
    stack = [start]
    nodes = 0
    while stack:
        boxes = stack.pop()
        nodes += 1
        if impossible(boxes):
            continue
        x, y = boxes[3][:2]
        bound = base + max(cap(x),cap(y)) + sum(dual(row) for row in boxes[:3])*W
        if bound <= (P-GAP)*W:
            continue
        vectors = [surfaces(y,l) for x,y,l,h in boxes]
        if any(sum(vals) > S_MAX for vals in zip(*vectors)):
            continue
        vectors = [volumes(x,h) for x,y,l,h in boxes]
        if any(sum(vals) < limit for vals,limit in zip(zip(*vectors),V_MIN)):
            continue
        stack.extend(children(boxes))
    print('far', a, b, nodes, flush=True)
    for fn in (cap, dual, surfaces, volumes):
        fn.cache_clear()
    return nodes


def run_far():
    assert P % 10**9 == 0
    assert 54*470**3 > 55*10**8 and 15*716**3 > 55*10**8
    return tuple(check(a,b) for a,b in zip(CUTS,CUTS[1:]))


# Four small offsets and the axial polynomials

FOUR_RADII = (6,14,18,20,22,24,26,28,30,32,34,36,38,40,44,66,68)
WEIGHTS = (888128,2788001,1923900,4213752,2257658,1966138,5412244,
           2696305,5611085,6249533,6482216,6921092,7867252,7909783,
           6923667,120178829,722866303)


def small():
    B = 10**9
    assert U%100 == 0 and len(FOUR_RADII)==len(WEIGHTS)==17
    cert = tuple((U*r//100,w) for r,w in zip(FOUR_RADII,WEIGHTS))
    assert 0 <= min(WEIGHTS) and sum(WEIGHTS) < B
    a = S(0,0,U)+E
    base = a*B+(P-a)*sum(WEIGHTS)
    t = 42*U//100
    stack = [(0,t,-t,t)]
    nodes = 0
    while stack:
        x,y,l,h = stack.pop()
        nodes += 1
        score,dx,ds = bound(x,y,l,h,cert)
        if base+4*score*B <= (P-815*P//10**6)*B:
            continue
        if dx >= ds:
            m = (x+y)//2
            assert x < m < y
            stack.extend(((x,m,l,h),(m,y,l,h)))
        else:
            m = (l+h)//2
            assert l < m < h
            stack.extend(((x,y,l,m),(x,y,m,h)))
    print("four wedges: nodes", nodes)
    return nodes


def axial():
    # At t=1/2 the radii are (1+2k)/(2+2k) and (1+2k)(1-k)/(2(1+k)^2).
    # Polynomial 8(1+k)^6*(4*(r1^3+r2^3)-1).
    def power(a,m):
        return [comb(m,i)*a**i for i in range(m+1)]
    p = [-8*x for x in power(1,6)]
    for i,x in enumerate(power(2,3)):
        for j,y in enumerate(power(1,3)):
            p[i+j] += 4*x*y*(1+(-1)**j)
    assert p == [0,0,0,48,168,144,-8] and p[-2]+p[-1]>0
    assert 2*Q('.42')**3*Q('.0055') == Q('.000814968') < Q('.000815')
    print("axial balls: polynomial", p)


def run_four():
    axial()
    return small()


# Constants in the edge integrals

def check_global():
    # Lower rational bounds for alpha, h=sqrt(2/3), sqrt(3).
    # The trigonometric bound for alpha belongs to the angular checker.
    a, h, w = Q(".1959"), Q(".81649"), Q("1.732")
    assert h*h < Q(2, 3) and w*w < 3

    t, R, m = Q("3.13"), Q("2.55"), Q(".0798")
    s = 1 / (2 * (t + 4))
    assert t > 2 and (2*s)**2 < Q(1, 2) and 2*t*s < 1
    assert R*s < h and h/(2*s) - 1 > R
    assert a*a > (2*m)**2 + 1/(12*R*R)
    assert h*t > Q("2.5555") and h/(2*R) > Q(".16") > m
    assert a - (R - h*t + 1)/(2*R) > 0
    assert (3*a-Q(1, 2))/2 > Q(".043") and 1-Q(".043") < 12*m
    assert 2*(t+4)**2 < 102

    c, cutoff = Q(".0845"), Q(".09231")
    assert c/(1-c) < cutoff
    assert Q(".9957")**2 + cutoff**2 < 1
    assert h*Q(".9957") - cutoff > Q(".72")
    assert a - cutoff/(Q("1.44")*w) > Q(".158") > Q(1, 7)
    assert (6*a - 1)*Q("1.44")*w > Q(".437") > 6*cutoff*Q(".78")
    assert (12*(1+c)/(1-c))**2 * (1-Q(".78")**2) < 100

    v, b = Q(".117852"), Q(".000814968")
    assert (12*v)**2 > 2
    A = 15/(Q("6.28318")*c*c) * (1+c/(2*(1-c)))
    gap = b / (102*v*A + b)
    assert gap == Q(8855233646149891, 45686599355233646149891)
    return gap


def elementary():
    """Verify scalar comparisons used in the geometric case splits."""
    c,R,h,w = Q(".0845"),Q(".70"),Q(".81649"),Q("1.732")
    a=Q(".1959")
    assert 9*c*c < 1 and 3*c<R and Q(3,4)*(2*c*c+2*R*R)<1
    assert a-c/(2*w*R) > Q(".161") and h/R-1 > Q(".161")
    vals=[]
    for x in (0,c):
        t=Q(".652")+x
        for y,z in ((0,0),(0,t),(2*t/3,2*t/3)):
            vals.append(Q(3,4)*(x*x+y*y+z*z+(x-y-z)**2))
    assert max(vals)==Q(".971106375")<1
    assert a+(Q(".652")-R)/(2*R)>Q(".161") and a+5*Q(".161")>1

    # Pair test, cap and strip estimates in the two-neighbor argument.
    assert Q("4.9")**2>24 and 3*Q(".577")**2<1
    d=Q(".35")
    assert (2-3*d+d**3)/4 < Q(".25") and (3-d*d)/4>Q(".719")
    assert 81 < 32*Q("3.14159")**2*Q(".51")**2
    assert Q(".719")*Q(".577")-Q(3,8)>Q(".039")
    assert Q(".51")*Q(3,2)*(Q(".577")-Q(1,3))**2<Q(".046")
    assert Q(".046")**2<4*Q(".039")*Q(1,8)
    # Special cases of the fraction kernel including a spherical hole.
    assert S(0,95,100)==Q(19,40)*P and V(0,95,100)==Q(15941,32000)*P
    assert S(0,0,1)==V(0,0,1)
    assert S(100,0,100)==V(0,-100,100)==0
    assert S(0,100,100)==V(0,100,100)==P//2


def main():
    constants()
    elementary()
    print("angle and elementary comparisons: PASS",flush=True)
    run_near()
    counts=run_far()
    assert counts==(6241,8409,13535,16857,31357,97127,453867,322087)
    assert sum(counts)==949480
    assert run_four()==6041
    gap=check_global()
    print("minimum uncovered fraction:", gap)
    print("maximum packing density <=", 1-gap)
    print("PASS: all finite checks completed.")


if __name__ == "__main__":
    main()

"""Join-shape frontier at base 62: for every (t, k), tops, bottoms, pairs and survivors per number.

Monte Carlo with exact big-integer arithmetic. A top P (t digits, n in [P W, P W + W), W = b^(L-t))
certifies the digits common to the endpoints' squares and cubes at positions >= k; a bottom
R = n mod b^k certifies the low k digits of R^2 and R^3. pairs/N = c rho_t rho_b, survivors/N =
pairs/N * P(masks disjoint | both pass), estimated by testing every pair of independent samples.
"""
import random
import sys

B = 62
LO, HI = 3226266762397899821056, 12769214149485414002625  # base-62 range (client)
L = 13
N = HI - LO + 1
C = 2 / 61
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)


def digits(x):
    d = []
    while x:
        x, r = divmod(x, B)
        d.append(r)
    return d  # little-endian


def top_mask(P, t, k):
    W = B ** (L - t)
    a, e = max(P * W, LO), min(P * W + W - 1, HI)
    m = 0
    for p in (2, 3):
        da, de = digits(a ** p), digits(e ** p)
        if len(da) != len(de):
            return None
        i = len(da) - 1
        while i >= k and da[i] == de[i]:
            bit = 1 << da[i]
            if m & bit:
                return None
            m |= bit
            i -= 1
    return m


def bot_mask(R, k):
    m = 0
    M = B ** k
    for p in (2, 3):
        x = pow(R, p, M)
        for _ in range(k):
            x, d = divmod(x, B)
            bit = 1 << d
            if m & bit:
                return None
            m |= bit
    return m


def sample_tops(t, k, n):
    W = B ** (L - t)
    plo, phi = LO // W, HI // W
    masks, tried = [], 0
    while len(masks) < n and tried < 60 * n:
        tried += 1
        m = top_mask(rng.randint(plo, phi), t, k)
        if m is not None:
            masks.append(m)
    return len(masks) / tried, masks


def sample_bots(k, n):
    M = B ** k
    masks, tried = [], 0
    while len(masks) < n and tried < 200 * n:
        tried += 1
        m = bot_mask(rng.randrange(M), k)
        if m is not None:
            masks.append(m)
    return len(masks) / tried, masks


NS = 1500
print("t k  rho_t   rho_t(t-1) rho_b   topcand/N  bottoms/N  pairs/N    pi_disj   surv/N")
rows = []
for t in range(7, 13):
    for k in range(4, 13):
        if t + k <= L or k >= L:
            continue
        rt, tm = sample_tops(t, k, NS)
        rtp, _ = sample_tops(t - 1, k, 400) if t - 1 >= 1 else (1.0, [])
        rb, bm = sample_bots(k, NS)
        if not tm or not bm:
            continue
        dis = sum(1 for x in tm for y in bm if x & y == 0) / (len(tm) * len(bm))
        topc = rtp / B ** (L - t)  # per number: one candidate per block of W numbers whose parent passed
        bots = rb * B ** k / N
        pairs = C * rt * rb
        surv = pairs * dis
        rows.append((t, k, rt, rtp, rb, topc, bots, pairs, dis, surv))
        print(f"{t} {k:2d} {rt:.4f}  {rtp:.4f}     {rb:.4f}  {topc:.2e}  {bots:.2e}  {pairs:.2e}  {dis:.2e}  {surv:.2e}", flush=True)

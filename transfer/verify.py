#!/usr/bin/env python3
"""Exact scalar checks for the one-frequency signed C1d transfer. No network."""
from fractions import Fraction as Q
from hashlib import sha256
import gzip
import json
from math import factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
M = Q(180000000, 134999999)
OLD = Q(10**12, 749999999769)
DELTA = Q(1, 180000000)
TAU = Q(1, 4)
BETA = TAU + DELTA
EPS = Q(1, 10**6)
SCALE = 10**8
PI = 314159265
K = 128
N = 400
# Positive north-east corners, in thousandths. Last eight cover T7b.
CORNERS = [(7020, 1000), (5300, 1078), (6499, 1153), (6557, 1145),
           (6615, 1118), (6673, 1073), (6732, 1006), (6790, 911),
           (6848, 780), (6906, 584)]
PART = "fcab49afcbbfce900a814dd97828755bf3546645740d0d251f37f5171f79e30b"


class Invalid(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise Invalid(message)


def exp_up(x):
    require(0 <= x <= 4, "exponential range")
    return sum(x**k / factorial(k) for k in range(17)) + 2*x**17/factorial(17)


def pi_bounds():
    def arctan(d, n):
        return sum(Q((-1)**j, d**(2*j+1)*(2*j+1)) for j in range(n))
    lo = 16*arctan(5, 8) - 4*arctan(239, 3)
    hi = 16*arctan(5, 9) - 4*arctan(239, 4)
    require(Q(314, 100) < Q(PI, SCALE) < lo < hi < Q(PI+1, SCALE) < Q(22, 7), "pi")


def constants(m=M):
    require(1-1/m == BETA and m > OLD > Q(4, 3), "target")
    pi_bounds()
    pi = Q(22, 7)
    require(exp_up(pi*Q(3, 5)) < 7, "primary magnitude")
    require(7*(2*pi*Q(33, 20))**2 <= 800, "space curvature")
    require(7*((pi*Q(6, 5))**2 + pi*Q(12, 5)) <= 160, "arc curvature")
    rho = Q(26, 5)
    require(pi*Q(33, 20) < rho and rho/28 < Q(1, 2), "Taylor range")
    error = (7*Q(33, 20)+1)/SCALE + 2*rho**27/factorial(27)
    require(error < Q(1, 10**6), "sample error")
    h = Q(9, 400)
    require(2*pi*Q(1153, 1000)*h < Q(1, 6) and
            2*pi*Q(702, 100)*h < 1, "cell size")
    require(2*Q(314, 100)*Q(177, 100) > 11 and
            2*Q(314, 100)*Q(45, 100) > Q(27, 10), "oscillation")
    # min d from a length 1/4096 arc, using sin x >= 2x/pi up to pi/2.
    require(Q(6, 5*4096) > Q(1, 4000), "first arc radius")
    require((TAU-BETA+BETA**2/4)*3/4000 > 180*DELTA, "localization")
    require((TAU-BETA+BETA**2/4) > Q(3, 200), "density slack")
    return error


def saving(mass, cells, freq):
    require(0 < mass <= 1 and cells > 0 and freq > 0, "parameters")
    s = Q(25, 72)*freq**2*mass**3/(48*cells**2)
    require(s > DELTA, "insufficient saving")
    return s


def header(file):
    # Header data from part 000, CC BY 4.0, Tejasvi Singh Tomar.
    raw = file.read_bytes().replace(b"\r\n", b"\n")
    h = json.loads(raw)
    require(h["variant"] == "Cp" and Q(h["tau"]) == TAU and
            tuple(map(Q, h["T1"])) == (Q(21, 20), Q(3, 5), Q(3, 5)) and
            Q(h["iv_eps"]) == EPS, "header parameters")
    require(sha256(json.dumps(h, indent=2).encode()).hexdigest() ==
            "c7d7e68bb50c81938302cb11ee61a4aa3558541e145c58c3fd55c754ffd87d25", "header identity")
    return h


def geometry(h, corners=CORNERS):
    require(len(h["tiles"]) == 26 and len(corners) == 10, "tile cover")
    require(corners[:2] == [(7020, 1000), (5300, 1078)], "wide boxes")
    for key, data in h["tiles"].items():
        x, y, a, b = map(Q, data)
        require(0 < a and 0 < b and x-a >= Q(177, 100) and x+a <= Q(702, 100)
                and abs(y)+b <= Q(1153, 1000), "tile domain")
        if key.startswith("T7b"):
            require((x, abs(y), a, b) == (Q(64396, 10000), Q(488, 10000),
                                         Q(4657, 10000), Q(11037, 10000)), "T7b")
            for j, (u, v) in enumerate(corners[2:]):
                require(Q(u, 1000) >= x+a*Q(j+1, 8) and Q(v, 1000) > abs(y)
                        and (Q(v, 1000)-abs(y))**2 >= b*b*(1-Q(j, 8)**2), "ellipse cover")
        else:
            require(any(x+a <= Q(u, 1000) and abs(y)+b <= Q(v, 1000)
                        for u, v in corners[:2]), "other tile cover")
    require(Q(33, 20) <= Q(5300, 1000) and Q(3, 5) <= Q(1078, 1000), "primary cover")


def tube_limit(u, v, j, cap=180):
    # p is the preserved frequency. The earlier frequency w lies in (u,v).
    # Convex separately in u^2 and q=1/|p|^2. Endpoints suffice.
    lo, hi = Q(j, 10), Q(j+1, 10)
    q = 1/(Q(177, 100)**2+lo**2)
    x, y = Q(u, 1000)**2, Q(v, 1000)
    b = 1 + (y*y+2*y*hi)*q
    d2 = max(1, b*b, (b+x*q)**2 - 4*x*q + 4*x*hi**2*q*q)
    b2 = d2*exp_up(Q(44, 7)*Q(9, 25)*y)**2
    require(b2 < cap**2, "tube cap")
    return b2


def samples(j, sign):
    # t=l/N, s=j/K. Integer Horner for the complex degree-26 Taylor polynomial.
    # Each numerator has common denominator 26! * den^26 after the last step.
    xx = 21*(K*K+j*j) + 12*sign*(K*K-j*j)
    yy = 24*K*j
    den = 20*(K*K+j*j)*SCALE*N
    a, b = 2*PI*yy, -2*PI*xx
    ds = [1]
    for k in range(26, 0, -1):
        ds.append(ds[-1]*den*k)
    pts = []
    for l in range(-N//2, N//2+1):
        x, y = a*l, b*l
        r, t = 1, 0
        for d in ds[1:]:
            r, t = r*x-t*y+d, r*y+t*x
        pts.append((r*SCALE//ds[-1], t*SCALE//ds[-1]))
    require(pts[N//2] == (SCALE, 0), "sample origin")
    return pts


def gap(points, direction, radius=144):
    a, b = direction
    require(abs(a)+abs(b) == 10, "projection")
    z = [a*x-b*y for x, y in points]
    scores = z[:N]+z[1:]
    c = N//2
    inner = (scores[c-radius:c+radius] + scores[N+c-radius:N+c+radius])
    outer = (scores[:c-radius] + scores[c+radius:N+c-radius] + scores[N+c+radius:])
    require(len(inner)+len(outer) == 2*N, "slot count")
    top = sorted(outer+sorted(inner, reverse=True)[:N//50]+[0]*(N//4), reverse=True)
    return sum(scores)-2*sum(top[:N//4])


def direction(sign, j):
    # One direction is used at BOTH ends of each s interval.
    if sign == 1:
        cuts = [6, 17, 29, 41, 52, 64, 75, 84, 91, 97, 121]
        a = -10 + sum(j >= v for v in cuts)
    else:
        a = 4
    return (a, 10-abs(a))


def window(radius=144, selectors=direction):
    require(radius*25 == N*9, "window radius")
    err = (1+BETA)*(Q(100, N*N)+Q(20, K*K)+Q(1, 10**6)) + 7*DELTA
    slack = Q(10)
    n = 0
    for sign in (1, -1):
        left = samples(0, sign)
        for j in range(K):
            right = samples(j+1, sign)
            d = selectors(sign, j)
            g = min(gap(left, d, radius), gap(right, d, radius))
            actual = Q(g, 2*N*10*SCALE) - err
            require(actual > 0, f"projection gap {sign} {j}")
            slack = min(slack, actual)
            left = right
            n += 1
    require(n == 256, "arc count")
    return n, err, slack


def controls(h):
    def reject(msg, thunk):
        try:
            thunk()
        except Invalid as e:
            require(str(e).startswith(msg), f"unexpected diagnostic {e}")
            return
        raise Invalid("accepted control "+msg)
    reject("target", lambda: constants(OLD))
    reject("target", lambda: constants(M+Q(1, 10**10)))
    reject("insufficient saving", lambda: saving(Q(1, 100), 32, Q(11)))
    reject("tile cover", lambda: geometry(h, CORNERS[:-1]))
    reject("ellipse cover", lambda: geometry(h, CORNERS[:2]+[(6499, 1000)]+CORNERS[3:]))
    reject("tube cap", lambda: tube_limit(6499, 1153, 1, 170))
    reject("window radius", lambda: window(136))
    reject("projection gap", lambda: window(selectors=lambda s, j: (10, 0)))
    reject("projection", lambda: window(selectors=lambda s, j: (-10, 1)))
    return 9


def authenticate(path, expected):
    raw = Path(path).read_bytes()
    require(len(raw) == 26666277 and sha256(raw).hexdigest() == PART, "archive part SHA-256")
    with gzip.open(path) as f:
        text, arcs = f.read(8192).split(b', "arcs": [', 1)
    require(json.loads(text+b"}") == expected, "archive header")
    require(arcs.startswith(b'{"type": "N", "s0": "0", "s1": "1/4096", "sc": "1/8192"'),
            "first N interval")
    print("Authenticated part 000, header and initial arc")


def main():
    require(len(sys.argv) <= 2, "usage: python3 verify.py [cert_t25_sub_000.json.gz]")
    constants()
    h = header(HERE/"header.json")
    if len(sys.argv) == 2:
        authenticate(sys.argv[1], h)
    geometry(h)
    s1 = saving(TAU, 50, Q(27, 10))
    s2 = saving(Q(1, 50), 32, Q(11))
    bounds = [tube_limit(u, v, j) for u, v in CORNERS for j in range(12)]
    n, err, slack = window()
    tests = controls(h)
    print("C1d candidate", M, "improvement", M-OLD)
    print("Excess over 4/3", M-Q(4, 3))
    print("Arc intervals", n, "interpolation allowance <", int(err*10**8+1), "/ 10^8")
    print("Window slack >", int(slack*10**8), "/ 10^8")
    print("Guaranteed mass savings", s1, s2, "required", DELTA)
    print("Tube boxes", len(bounds), "max squared factor <", int(max(bounds))+1)
    print("Negative controls rejected", tests, "of", tests)
    print("Finite checks only. Tomar's published nested certificate is an external input.")


if __name__ == "__main__":
    main()

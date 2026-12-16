# /// script
# requires-python = ">=3.11"
# dependencies = ["numpy>=1.26,<3"]
# ///
"""Reproduce Table 1 and check the packet construction on a logarithmic grid.

Run with uv run paper/apparatus.py. Periodic FFT checks on a padded interval
are numerical diagnostics only. They supply no assumptions to the proofs.
"""
from math import fsum, log, pi
import numpy as np

Q = 0.25
INFO = log(2) + Q*log(Q) + (1-Q)*log(1-Q)


def partition(n):
    return [0.5 - j*(0.5-Q)/n for j in range(n+1)]


def budget(n):
    q = partition(n)
    return fsum((r-p)*log((1-p)/p) for r, p in zip(q, q[1:]))


def trial(n, length, resolution):
    """Full transfer into the pointer. Frequencies are angular frequencies."""
    width = (n+2)*length
    pad = 64
    u = np.arange(-pad*resolution, (width+pad)*resolution) / resolution
    k = 2*pi*np.fft.fftfreq(len(u), 1/resolution)
    occupation = (1 - np.tanh(pi*k))/2

    def project(v):
        return np.fft.ifft(occupation*np.fft.fft(v))

    def packet(start, span, r, q):
        v = np.clip((u-start)/span, 0, 1)
        a = v**2*(1-v)**2
        da = (2*v*(1-v)*(1-2*v))/span
        norm = np.sqrt(np.sum(a*a)/resolution)
        a, da = a/norm, da/norm

        def prob(s):
            g = a*np.exp(1j*s*u)
            return np.sum((g.conj()*project(g)).real)/resolution

        if q == 0.5:
            s = 0.
        else:
            lo, hi = 0., 2.
            for _ in range(47):
                s = (lo+hi)/2
                if prob(s) > q:
                    lo = s
                else:
                    hi = s
            s = (lo+hi)/2
        assert abs(prob(s)-q) < 1e-10
        assert abs(prob(-s)-(1-q)) < 1e-10
        phase = np.exp(1j*s*u)
        g, dg = a*phase, (da+1j*s*a)*phase
        # Differentiate the covariance in the first argument at coincidence.
        tau = (((r+q)*dg-project(dg))*g.conj() - dg*project(g).conj()).imag
        # Compare with the spectral cost calculated without derivatives.
        law = abs(np.fft.fft(g))**2/(len(u)*resolution)
        spectral = np.sum(law*(r+q-2*occupation)*2*pi*k)
        weighted = 2*pi*np.sum(tau)/resolution
        assert abs(weighted-spectral) < 1e-7, (weighted, spectral)
        return tau

    # A full transfer destroys the original correlations of both real modes.
    total = 2*packet(0, width, 0.5, 0.5)
    q = partition(n)
    for j, (r, p) in enumerate(zip(q, q[1:]), start=1):
        total += packet(j*length, length, r, p)
    value = 2*pi*np.sum(total)/resolution
    return value, np.min(total)


if __name__ == "__main__":
    print("Equal occupation steps, full transfer, error 1/4")
    print("  N   limiting cost    excess")
    for n in [1, 2, 4, 16, 64]:
        b = budget(n)
        assert 0 < b-INFO <= (0.5-Q)/n*log((1-Q)/Q)
        print(f"{n:3d}   {b:.8f}       {b-INFO:.8f}")
    print("Sampled packets: integrated cost and minimum of transformed stress")
    for n in [1, 2, 4]:
        last = float("inf")
        for length in [16, 32, 64]:
            # Resolve each compact envelope with 8192 and 16384 steps.
            low, _ = trial(n, length, 8192//length)
            high, worst = trial(n, length, 16384//length)
            print(f"N={n}  L={length:2d}   cost={high:.8f}   min={worst:.2e}   grid change={abs(low-high):.1e}")
            assert abs(low-high) < 1e-7
            assert budget(n) < high < last
            assert worst >= -1e-9
            last = high

# physis

**Exact rational stability, symmetry, and bridge checks for embodied developmental dynamics.**

This library audits dynamical controllers before you run a training loop or trust a benchmark. You can check whether leaky fields stay bounded, whether sensory and motor channels commute with zero rational discrepancy under wire swaps, whether contrast survives a $400\times$ shift in brightness, and whether slow memory stays frozen while awake. Because the short name `physis` collides on PyPI, the Python distribution installs as **`physis-dynamics`** (`import physis_dynamics as physis`).

> Certificate schemas, API signatures, boundary specs, and Lean 4 anchors are collected in [REFERENCE.md](REFERENCE.md).

---

## When Divisive Scaling and Discrete Models Diverge

Divisive gain control and continuous-to-discrete approximations often pass casual spot checks while breaking under scale shocks or parameter changes. Take Naka–Rushton Weber normalization $w(x; \varepsilon, \bar{s}) = x / (|x| + \bar{s} + \varepsilon)$ at a true interior contrast of $1/2$ ($x = 1/2$, background $\bar{s} = 1/2$, floor $\varepsilon = 1/16$):

| Test Condition ($100\times$ Brighter Signal) | Normalized Output | Distance from True Contrast ($0.5000$) | Practical Effect |
| :--- | :---: | :---: | :--- |
| Fixed background ($c x = 50$, $\bar{s} = 1/2$) | $800 / 809 \approx 0.9889$ | $+0.4889$ | Contrast hits the ceiling and bright cues saturate. |
| Simultaneous adaptive background ($c x = 50$, $c \bar{s} = 50$) | $800 / 1601 \approx 0.4997$ | $-0.0003$ | Interior contrast stays inside the proved $\varepsilon / (c(\bar{s}+\lvert x \rvert))$ envelope. |

A second trap shows up when comparing continuous differential-equation controllers with discrete nonnegative ("positive-cone") saturating circuits. The two match for one step on nonnegative states with zero deadzone and matched relaxation rate. They diverge as soon as negative inputs, positive deadzones, unadjusted bistable loads, bounded integer edge weights, or sequential updates enter. `physis-dynamics` certifies each valid regime in exact `Fraction` arithmetic and returns a sealed refusal on degenerate inputs.

Out of the box, the package checks three families of laws:
- Continuous invariant boxes for leaky fields, exact half-grain discretization bounds, zero-residual channel and 2D spatial equivariance, and sleep-frozen slow weights.
- Pointwise, $400\times$ finite-sweep, and simultaneous signal-plus-background Weber scaling checks that refuse single-scale vacuities.
- Conditional silence gating for punished transitions, $(K-1)$-of-$K$ anti-deadlock flushing, and eight continuous–discrete bridge receipts.

---

## Quickstart

```bash
pip install "arche-dynamics>=0.1.6" "theia-dynamics>=0.1.6" "physis-dynamics>=0.1.4"
```

```python
from fractions import Fraction
import physis_dynamics as physis

# 1. Certify simultaneous signal + background Weber scaling across 1x -> 10x -> 100x
weber = physis.certify_weber_asymptotic_simultaneous_scaling(
    x=Fraction(1, 2),
    eps=Fraction(1, 16),
    bar_s=Fraction(1, 2),
    scales=(Fraction(1, 1), Fraction(10, 1), Fraction(100, 1)),
)
if not (weber["holds"] and physis.verify_physis_receipt_integrity(weber)):
    raise RuntimeError("Weber scaling certificate failed")

# 2. Verify all 8 continuous-discrete correspondence & conditional obstruction laws
bridge = physis.run_bridge_certificates()
if not all(r["holds"] for r in bridge):
    raise RuntimeError("Bridge certificate verification failed")
print(f"Weber certified: {weber['holds']} | Bridge laws certified: {len(bridge)}/{len(bridge)}")
```

Run the full built-in rational certificate suite from the command line with `physis-dynamics self-check`.

---

## Bridge Laws, Obstructions, and Open Questions

Every leaky field within its convex step-rate range stays inside its invariant box and commutes with zero rational residual (`0/1`) under sensory, motor, and 2D spatial permutations. Slow consolidated weights stay frozen during waking steps. The three Weber propositions remain separate: pointwise boundedness, nontrivial $400\times$ finite-sweep boundedness (single-scale sweeps are refuted), and simultaneous signal-plus-background asymptotic scaling for $x \ne 0$.

In the discrete positive-cone control substrate, two-stage silence gating zeroes spurious visual-flux relief on punished transitions whenever aversive input exceeds the gate's quenching threshold; weak inputs below that threshold do not auto-zero. Conjunctive anti-deadlock flushing keeps up to $K - 1$ rejection latches intact and clears transient latches only when all $K$ channels block at once.

Continuous differential-equation updates and discrete nonnegative updates coincide for one step on nonnegative states at zero deadzone and matched relaxation rate. They also satisfy an exact cross-shunted dual-rail identity, plus uniform (contractive) or finite-horizon Grönwall (non-contractive) scalar error bounds. Five proved conditional obstructions block naive direct identification under fixed single-rail coordinates, full-rate positive deadzones, unadjusted quadratic-latch loads, single-edge bounded integer multiplicities, and sequential Gauss–Seidel updates.

Whether a general nonlinear coordinate change (topological conjugacy) connects the full coupled continuous and discrete architectures remains an open mathematical question. All guarantees keep formal theorems separate from empirical runs and make no claims about consciousness, sentience, general intelligence, or biological equivalence. See [REFERENCE.md](REFERENCE.md) for theorem names, certificate schemas, and formal boundary specifications.

---

## How This Fits With Sibling Tools

Divisive gain normalization, deadzone saddle-node shifts, and symmetry-breaking obstructions recur across biochemical competitive-inhibition circuits, clockless hardware, and saturating hypergraph memory networks elsewhere in the library. Here, the discrete control substrate and bridge laws build on `arche-dynamics` and `theia-dynamics`, while the continuous developmental substrate stands as an independent differential-equation core.

- Companion paper: Manuscript `P09` (*Developmental Physics and Embodied Systems*) in [open-library](https://github.com/OperatorPhoenix/open-library)
- Upstream foundations: [arche-dynamics](https://github.com/OperatorPhoenix/arche-dynamics) · [theia-dynamics](https://github.com/OperatorPhoenix/theia-dynamics)
- Downstream and sister repositories: [physis-worlds](https://github.com/OperatorPhoenix/physis-worlds) · [physis-lab](https://github.com/OperatorPhoenix/physis-lab) · [theia-biophysics](https://github.com/OperatorPhoenix/theia-biophysics)
- Specification and license: [REFERENCE.md](REFERENCE.md) · `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE` and `CITATION.cff`)

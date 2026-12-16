# Noisy readout on a light sheet with arbitrarily small area loss

**Brett Kuprel** · [Main theorem](LightSheet.lean) · [Field experiment](LightSheet/Experiment.lean) · [Verification](https://github.com/Kuprel/light-sheet-readout/actions/workflows/lean.yml)

Can the decrease in the area of a light sheet bound the information a noisy detector can read there?

In a free complex chiral fermion model, a sender can empty or fill one mode on the interval. Both choices have the same null stress. A noisy occupation measurement recovers the input bit with probability **3/4**, with every outcome retained.

For every $\hbar>0$ and tolerance $\eta>0$, there are a mode parameter $R>0$ and a gravitational coupling $G>0$ for which

$$
0 < \frac{\Delta A}{4G\hbar} < \min\{\eta, I(X{:}Y)\},
\qquad I(X{:}Y)=\log 2-h_2(1/4)\approx 0.130812\ \text{nats}.
$$

Here $h_2$ is the binary entropy with natural logarithms. We choose the mode first, then take $G$ sufficiently small to keep the optical perturbation below the tolerance everywhere. The unweighted energy may be large. Only the outgoing field contributes to first-order focusing. The model allows a channel on the whole interval algebra and omits the stress of the auxiliary supply, sender and detector.

The [quantum covariant entropy bound](https://arxiv.org/abs/1404.5635) concerns vacuum-subtracted entropy. For detector information, [Bousso's Eq. (19)](https://arxiv.org/pdf/1611.05821#page=4) retains the mean shift of the individual signal entropies. The positive result here includes that term and gives an area bound for unital encoders under explicit convergence assumptions.

## Verification

Lean 4.33.0 and Mathlib v4.33.0 are pinned. With [Elan](https://github.com/leanprover/elan) installed, run these commands in a fresh checkout.

```sh
lake exe cache get
./verify.sh
```

The script builds the library, prints the declarations in [Audit.lean](Audit.lean), checks their axiom reports against `propext`, `Classical.choice` and `Quot.sound`, and runs `lake env leanchecker -v LightSheet`. The proof needs no numerical inputs.

## Where to read the proofs

| Result | Source |
| --- | --- |
| Exact detector information, main theorem `LightSheet.noisy_readout` and the failed inequality | [LightSheet.lean](LightSheet.lean) |
| Both detector probabilities and the stress from the same states | [Experiment](LightSheet/Experiment.lean) |
| One algebra, one vacuum, local reset and positive output states | [Vacuum](LightSheet/Vacuum.lean), [Mode](LightSheet/Mode.lean) |
| Poisson probes, principal value and the stress derivative | [Point splitting](LightSheet/PointSplitting.lean), [Kernel](LightSheet/Kernel.lean) |
| Nonexpansion, area estimate and weak coupling | [Optics](LightSheet/Optics.lean) |
| Corrected and unital bounds, including their limit hypotheses | [Null slab](LightSheet/NullSlab.lean) |
| Fano and Holevo inequalities, positivity and data processing | [Entropy](LightSheet/Entropy.lean), [Relative entropy](LightSheet/RelativeEntropy.lean), [Holevo](LightSheet/Holevo.lean) |
| Separate example with incoming particle and hole packets | [Packets](LightSheet/Packets.lean) |

The declarations use the field covariance, the point-split stress prescription and the first-order focusing equations as the physical model. They do not construct the laboratory devices in spacetime or solve the nonlinear Einstein equations.

OpenAI Codex assisted with the derivation, Lean formalization and exposition. This research preprint awaits independent review.

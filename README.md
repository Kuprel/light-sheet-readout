# The area cost of noisy readout on a light sheet

**Brett Kuprel** · [Paper (PDF)](output/pdf/light-sheet-readout.pdf) · [LaTeX](paper/light-sheet-readout.tex) · [Lean proofs](LightSheet.lean) · [Verification](https://github.com/Kuprel/light-sheet-readout/actions/workflows/lean.yml)

Can a noisy detector read more information than the decrease in area of a light sheet allows? In this free chiral fermion model, the answer depends on which fields contribute to focusing.

For a fair bit read correctly **75% of the time**, the receiver gets $\log 2-h_2(1/4)\approx0.130812$ nats. We compute the area decrease in the same units, $\mathcal B=\Delta A/(4G\hbar)$.

| Fields contributing to area loss | Infimum (nats) |
| --- | ---: |
| Signal alone | 0 |
| Signal, pointer and one auxiliary field (one swap) | 0.274653 |
| Signal, pointer and two alternating auxiliary fields (staged swaps) | 0.130812 |

All three experiments give the receiver the same noisy bit. In the first, an external source supplies a pure bit and the detector adds noise. In the other two, the supply introduces the noise and the pointer reads the signal directly.

One swap costs at least $(\log 3)/4$ nats. With staged swaps, the cost can approach the information received, $\log 2-h_2(1/4)$ nats. If we keep the first detector's noise mechanism and require an almost pure signal, the best staged cost tends to $\log 2$ as the accuracy approaches 75%.

## What changes when the apparatus gravitates?

In [Theorem 1](LightSheet.lean) the sender empties or fills a real mode. Both choices have identical null stress. A noisy occupation measurement retains every outcome. For any positive tolerance and any fixed positive multiplier of the proposed bound, the area loss can be made small enough to violate that bound.

In **Theorem 4** the supply and detector pointer are themselves fields on the sheet, initially in the vacuum. A sequence of local mode exchanges biases the signal's occupation from $q_0=1/2$ to $q_N$. We calculate each field's stress and show that the sharp total cost for a prescribed decreasing sequence is

$$
\inf \mathcal B_{\mathrm{tot}}=\sum_{j=1}^N(q_{j-1}-q_j)\log\frac{1-q_j}{q_j}
\ \ge\ \log 2-h_2(q_N)\ \ge\ I(X{:}Y).
$$

For each finite sequence, compactly supported modes approach this cost with nonnegative total stress everywhere. Sections 8–12 derive the formula and construct the modes. [Apparatus.lean](LightSheet/Apparatus.lean) proves the lower bound starting from the packet spectrum.

Both experiments use first-order focusing. We choose the modes first, then choose a sufficiently small positive gravitational coupling. The unweighted energy can be large. The rotations act on the interval algebra. The model leaves the external gate controls and the observer reading the final record outside the stress calculation.

## Relation to previous work

The [quantum covariant entropy bound](https://arxiv.org/abs/1404.5635) concerns vacuum-subtracted entropy. [Bousso, Eq. (19)](https://arxiv.org/pdf/1611.05821#page=4) and [Hayden and Wang, Section 2](https://arxiv.org/pdf/2309.07436#page=7) explain why the entropy shifts of individual signals matter for accessible information. Theorem 3 retains this term and gives a positive result for unital encoders under explicit convergence assumptions.

[Reeb and Wolf, Proposition 8](https://arxiv.org/pdf/1306.4352#page=22) used staged swaps to approach the heat cost of erasure. Here the same sum arises from the weighted null stress of localized fermion modes. The construction has to keep the entire sheet nonexpanding, even where a single field contributes negative stress. Proposition 5 gives conditions under which the bound covers a larger device, including controls. See [Section 14](output/pdf/light-sheet-readout.pdf#page=14) and the [comparison with prior work](PRIOR_WORK.md).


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
| Exact detector information, `LightSheet.noisy_readout` and `LightSheet.no_constant_bound` | [LightSheet.lean](LightSheet.lean) |
| Gravitating apparatus, spectral cost, `apparatus_bound` and `mesh_bound` | [Apparatus](LightSheet/Apparatus.lean) |
| Both detector probabilities and the stress from the same states | [Experiment](LightSheet/Experiment.lean) |
| One algebra, one vacuum, local reset and positive output states | [Vacuum](LightSheet/Vacuum.lean), [Mode](LightSheet/Mode.lean) |
| Poisson probes, principal value and the stress derivative | [Point splitting](LightSheet/PointSplitting.lean), [Kernel](LightSheet/Kernel.lean) |
| Nonexpansion, area estimate and weak coupling | [Optics](LightSheet/Optics.lean) |
| Corrected and unital bounds, including their limit hypotheses | [Null slab](LightSheet/NullSlab.lean) |
| Fano and Holevo inequalities, positivity and data processing | [Entropy](LightSheet/Entropy.lean), [Relative entropy](LightSheet/RelativeEntropy.lean), [Holevo](LightSheet/Holevo.lean) |
| Separate example with incoming particle and hole packets | [Packets](LightSheet/Packets.lean) |

Lean checks Theorem 1 and its unbounded ratio, the incoming packet example, and the conditional Theorem 3. For Theorem 4 it checks the inequalities from the spectral formula through the estimate for equally spaced occupations. Sections 8–12 derive the spectral formula and prove that localized modes approach the bound while keeping the sheet nonexpanding. Those arguments, Propositions 2 and 5, the finite-mode entropy identity and the energy-growth estimate are in the paper only.

## Reproduce the paper and numerical checks

The vector figure is included. With [Tectonic](https://tectonic-typesetting.github.io/) installed, run this command from the repository root.

```sh
tectonic --outdir output/pdf paper/light-sheet-readout.tex
```

The optional Python scripts declare their own dependencies for [uv](https://docs.astral.sh/uv/).

```sh
uv run paper/figure.py
uv run paper/apparatus.py
```

The first regenerates Figure 1 and checks the area integral at two quadrature orders. The second reproduces Table 1, then compares the integrated covariance derivative with the frequency calculation for nine finite choices of packet width and swap count on two grids. These checks illustrate the proofs.

OpenAI Codex assisted with the derivation, Lean formalization and exposition. This research preprint awaits independent review.

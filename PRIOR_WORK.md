# How the results compare with earlier work

[The paper](output/pdf/light-sheet-readout.pdf) asks when a classical detector's mutual information fits within a first-order gravitational area loss. This is a focused literature comparison, current to 16 December 2026. It establishes the scope of the claims we make. Historical priority remains unconfirmed.

## Which entropy is bounded?

- [Casini (2008), Sections 3–4](https://arxiv.org/pdf/0804.2182) explains how relative entropy compares a vacuum-subtracted entropy with modular energy. [Bousso, Casini, Fisher and Maldacena (2014), Sections III–IV](https://arxiv.org/pdf/1404.5635) connect that entropy to focusing on a light sheet. Those results remain intact.
- [Bousso (2017), Eq. (19) and footnote 2](https://arxiv.org/pdf/1611.05821#page=4) accounts for the entropy of individual signals. A negative shift can invalidate the step of dropping the correction. Theorem 3 retains it. The unital case follows from data processing and the stated convergence hypotheses.
- [Hayden and Wang (2025), Section 2](https://arxiv.org/pdf/2309.07436#page=7) discuss the accessible-information inequality. Their Rindler model also separates unassisted classical information, entanglement assistance and zero-bits. Our detector observes an ordinary classical bit in a single trial. Theorem 1 uses an external supply of pure modes and no preshared Bell pair. The ratio of detector information to the signal's area cost is unbounded. The affine energy can grow without bound as well.

## What happens when the supply gravitates?

- [Casini and Huerta (2009)](https://arxiv.org/abs/0903.5284) analyze the free fermion vacuum restricted to intervals. The half-line Fermi factor used in Section 9 belongs to this established theory. We calculate the cost of replacing the occupation of a wave packet with a finite spread of frequencies.
- [Reeb and Wolf (2014), Proposition 8](https://arxiv.org/pdf/1306.4352#page=22) approach the Landauer cost by swapping through a sequence of thermal subsystems. For a two-level system the thermal gap gives exactly the log odds in our sum. The staged-swap principle and its limiting entropy cost have a direct precedent.
- [Hackl and Jonsson (2019)](https://arxiv.org/abs/1904.06246) study the minimum energy required to extract entanglement from quadratic ground states. The observable here is a specific weighted null-stress integral. Each packet can affect the sign of the local stress, even at a fixed total cost.
- [Araki (1976)](https://doi.org/10.2977/prims/1195191148) gives relative entropy and its monotonicity under restriction to a finite readout algebra. [Casini, Testé and Torroba (2017), Eq. (1.7)](https://arxiv.org/pdf/1703.10656#page=5) give the full modular generator on a null plane. Proposition 5 is a consequence under the stated unitary, support and modular assumptions. It is included to make clear which hypotheses would cover a larger device.

## The contribution claimed here

Theorem 1 derives a fixed noisy readout and arbitrarily small area loss from the same local reset of a chiral fermion. Theorem 4 gives a sharp cost in a second experiment in which the supply, signal and pointer all focus the sheet. It derives a lower bound from the continuous spectrum, constructs compactly supported packets with exactly the required occupations, and controls the sign of the total stress at every point while approaching that bound. Four fields suffice for arbitrarily many stages.

The two experiments can realize identical input and output statistics using different microscopic sources of noise. Requiring a nearly perfect signal before a half-strength detector changes the limiting cost. The external gate control, a spacetime implementation of mode exchange, and nonlinear gravity at fixed coupling remain separate problems.

The comparison covers communication bounds, null-plane modular energy, free fermion spectra, entanglement extraction and staged thermal erasure. It is a targeted review and may miss related work described using other terminology. The paper makes no first-discovery claim.

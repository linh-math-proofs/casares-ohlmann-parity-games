# Asymmetric One-to-Two-Player Lift for Chromatic Memory of ω-Regular Objectives

**Author:** Linh V. H. Le  
**Typeset Note (PDF):** [`NOTE.pdf`](NOTE.pdf)  
**Markdown Source:** [`NOTE.md`](NOTE.md)  
**Lean 4 Problem Statements (70 lines):** [`CasaresOhlmann/Statement.lean`](CasaresOhlmann/Statement.lean)  
**Lean 4 Proofs:** [`CasaresOhlmann/Proof.lean`](CasaresOhlmann/Proof.lean) (`leanprover/lean4:v4.33.1`, Mathlib `v4.33.1`)  
**Standalone Verification Script:** [`scripts/verify_parity_games.py`](scripts/verify_parity_games.py)

## Overview

> **Author & AI Disclosure:** The author is not a professional mathematician. Both the mathematical proof search and the exposition (`NOTE.pdf` / `NOTE.md`) were developed using AI tools and mechanically verified against the concise 70-line formal problem specification in Lean 4 (`CasaresOhlmann/Statement.lean`).

This repository contains a self-contained mathematical note (`NOTE.md`), a standalone verification script, and a machine-checked Lean 4 formalization resolving:
1. **Conjecture 9.1.2(1) & (2) of Pierre Vandenhove** (*Strategy complexity of zero-sum games on graphs*, PhD Thesis, 2023, p. 236) in the **affirmative (`TRUE`)**: for every ω-regular objective $W \subseteq \Sigma^\omega$ and finite chromatic memory structure $\mathcal{M}$, if $\mathcal{M}$ suffices uniformly for Eve over finite one-player arenas, then $\mathcal{M}$ suffices uniformly for Eve over all two-player arenas (`CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24`).
2. **Question 2 of Antonio Casares and Pierre Ohlmann** (*The memory of ω-regular and $\mathrm{BC}(\Sigma_2^0)$ objectives*, *ICALP 2025*, LIPIcs 334, Art. 149, numbered Question 3 in proceedings; `arXiv:2502.05840v4`, Section 5, Question 2) in the **negative (`NO`)** in the uniform (arena-independent) chromatic-memory sense (`CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24`).

Both Lean 4 theorems are formally verified relative solely to the published $k = 1$ positional lift of Casares & Ohlmann (*TheoretiCS* 2026 / `arXiv:2401.15384`, Theorem 3.3), stated explicitly as `CO24PositionalLift` in `CasaresOhlmann/Statement.lean`, with zero `sorry`s and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.33.1`):

```bash
lake exe cache get
lake build
lake env leanchecker CasaresOhlmann
python3 scripts/verify_parity_games.py
```

## License

Apache-2.0 (see [`LICENSE`](LICENSE)).

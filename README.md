# The Asymmetric Lift for Chromatic Memory of ω-Regular Objectives

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24630173](https://doi.org/10.5281/zenodo.24630173)  
**Source Problem:** [arXiv:2502.05840](https://arxiv.org/abs/2502.05840)  
**Read:** [Research Note](NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Let W subset Σ^ω be an ω-regular objective over a finite alphabet Σ and let M = (M, m_0, χ) be a finite chromatic memory structure. We prove that if M suffices to play uniformly optimally for Eve over all finite ε-free one-player (Eve) arenas, then M suffices uniformly for Eve over all two-player arenas of arbitrary cardinality, with ε-edges allowed (Theorem A). This settles Conjecture 9.1.2(1) and the fixed-M finite-to-infinite Conjecture 9.1.2(2) of Vandenhove (2023) in the affirmative, and answers Question 2 of Casares and Ohlmann (arXiv:2502.05840v4; Question 3 in ICALP 2025) in the negative under uniform chromatic memory: every ω-regular objective has the same chromatic memory over one-player Eve-arenas as over arbitrary two-player arenas. Rather than encoding all memory states simultaneously into M x Σ, we adjoin a priority-0 reset colour # to m_0 and contract excursions from a single memory fiber τ^(-1)(m) into a two-player macro-game over finite transition-priority cycle profiles and infinite-tail acceptance sets, reducing the k-state lift to the k = 1 positional lift of Casares and Ohlmann (TheoretiCS 2026) one memory state at a time.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 2 Lean modules (4,383 lines total), including the 74-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (74 lines, SHA-256 `966a578a1467cb2e…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `CasaresOhlmann250205840Q2.DetParityAut` | Complete deterministic transition-based min-parity automaton A = (Q, q_0, δ, π) |
| `CasaresOhlmann250205840Q2.IsOmegaRegular` | ω-regular objective W subset Σ^ω recognized by a deterministic min-parity automaton |
| `CasaresOhlmann250205840Q2.ChromaticMem` | Finite chromatic memory structure M = (M, m_0, χ) with k = |M| states |
| `CasaresOhlmann250205840Q2.FinArena` | Finite sinkless ε-free two-player arena G = (V, V_E, V_A, E) over Σ |
| `CasaresOhlmann250205840Q2.EveCanWin` | v_0 in W_Eve(G, W), existence of a winning (possibly historyful) strategy for Eve from v_0 |
| `CasaresOhlmann250205840Q2.ChromaticMem.SufficesOn` | Uniform sufficiency of M for Eve on G for W (single nxt : V_E x M -> E winning from every winning v_0) |
| `CasaresOhlmann250205840Q2.EpsArena` | Potentially infinite two-player (Σ U {ε})-arena with no dead-ends and no infinite ε-path |
| `CasaresOhlmann250205840Q2.EpsArena.PositionalSuffices` | Uniform positional (k = 1) sufficiency for Eve on an ε-arena |
| `CasaresOhlmann250205840Q2.CO24PositionalLift` | Published k = 1 positional lift of Casares and Ohlmann (TheoretiCS 2026 / arXiv:2401.15384, Theorem 3.3) |
| `CasaresOhlmann250205840Q2.VandenhoveConj912` | Vandenhove's Conjecture 9.1.2(1): finite one-player M-sufficiency implies finite two-player M-sufficiency |
| `CasaresOhlmann250205840Q2.CasaresOhlmannQuestion2` | Casares-Ohlmann Question 2 (ICALP 2025 Q3 / arXiv:2502.05840v4 Sec. 5 Q2) in the uniform chromatic-memory sense |
| `CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24` | Main Theorem (finite ε-free lift): CO24PositionalLift implies VandenhoveConj912 |
| `CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24` | Negative resolution of Casares-Ohlmann Question 2 under uniform chromatic memory (CO24PositionalLift implies ¬ CasaresOhlmannQuestion2) |

**Scope:** Proves both CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24 (CO24PositionalLift -> VandenhoveConj912) and CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24 (CO24PositionalLift -> ¬ CasaresOhlmannQuestion2) over finite ε-free arenas on a finite alphabet, taking the published k = 1 positional lift of Casares and Ohlmann (TheoretiCS 2026 / arXiv:2401.15384, Theorem 3.3) as an explicit theorem hypothesis CO24PositionalLift rather than a Lean axiom. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** The complete k-state-to-1-state reduction on finite ε-free arenas (vandenhoveConj912_of_co24 and not_casaresOhlmannQuestion2_of_co24) is fully mechanized in Lean 4 (Challenge.lean, Solution.lean) using only standard axioms, with the published k = 1 positional lift CO24PositionalLift taken as an explicit hypothesis. The arbitrary-cardinality ε-arena lift (fixed-M Conjecture 9.1.2(2)), the infinite-alphabet quotient reduction, and Section 3's five-way equivalence corollaries are prose-only in the accompanying note.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=2 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `966a578a1467cb2e…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_parity_games.py`](scripts/verify_parity_games.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install python-sat`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install python-sat`.

```bash
git clone https://github.com/linh-math-proofs/casares-ohlmann-parity-games
cd casares-ohlmann-parity-games
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24\n#print axioms CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install python-sat
python3 scripts/verify_parity_games.py
```

## Repository layout

| path | what |
|---|---|
| [`NOTE.pdf`](NOTE.pdf) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_parity_games.py`](scripts/verify_parity_games.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_casares_ohlmann_parity_games,
  author       = {Linh V. H. Le},
  title        = {The Asymmetric Lift for Chromatic Memory of ω-Regular Objectives},
  year         = {2026},
  doi          = {10.5281/zenodo.24630173},
  url          = {https://doi.org/10.5281/zenodo.24630173}
}
```

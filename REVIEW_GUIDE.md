# Review guide: The Asymmetric Lift for Chromatic Memory of ω-Regular Objectives

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`NOTE.pdf`](NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24630173](https://doi.org/10.5281/zenodo.24630173)
- **Source problem:** [arXiv:2502.05840](https://arxiv.org/abs/2502.05840)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 78 | `b8247e10435c3c9b68e81172405ce6aaf93cc7be9173ca2d95525d9386839693` |
| [`comparator.json`](comparator.json) | 14 | `3304da3b985cc0894cd6ad0e8c8d5bc2aa5580df89f6eb6dce12c185db371d72` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24`, `CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib

@[expose] public section

/-! # Asymmetric 1-to-2-Player Lift for Chromatic Memory (`arXiv:2502.05840v4`, Sec. 5, Q2)
Casares & Ohlmann (`arXiv:2502.05840v4` Q2; `arXiv:2401.15384` Thm. 3.3) & Vandenhove (2023, Conj. 9.1.2(1)). -/

namespace CasaresOhlmann250205840Q2

structure DetParityAut (nQ nSig d : ℕ) where
  qInit : Fin nQ
  step : Fin nQ → Fin nSig → Fin nQ
  prio : Fin nQ → Fin nSig → Fin d
def DetParityAut.run {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d) (w : ℕ → Fin nSig) : ℕ → Fin nQ
  | 0 => A.qInit
  | t + 1 => A.step (A.run w t) (w t)
def DetParityAut.Accepts {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d) (w : ℕ → Fin nSig) : Prop :=
  ∃ x : ℕ, Even x ∧ (∀ N : ℕ, ∃ t ≥ N, (A.prio (A.run w t) (w t)).val = x) ∧
    (∃ N : ℕ, ∀ t ≥ N, x ≤ (A.prio (A.run w t) (w t)).val)
def IsOmegaRegular {nSig : ℕ} (W : (ℕ → Fin nSig) → Prop) : Prop :=
  ∃ (nQ d : ℕ) (A : DetParityAut nQ nSig d), 0 < d ∧ ∀ w, W w ↔ A.Accepts w

structure ChromaticMem (k nSig : ℕ) where
  mInit : Fin k
  upd : Fin k → Fin nSig → Fin k
def ChromaticMem.run {k nSig : ℕ} (M : ChromaticMem k nSig) (c : ℕ → Fin nSig) : ℕ → Fin k
  | 0 => M.mInit
  | t + 1 => M.upd (M.run c t) (c t)

structure FinArena (nV nSig : ℕ) where
  edges : Finset (Fin nV × Fin nSig × Fin nV)
  noDeadEnd : ∀ v : Fin nV, ∃ c v', (v, c, v') ∈ edges
  isEve : Fin nV → Bool
def EveCanWin {nV nSig : ℕ} (G : FinArena nV nSig) (W : (ℕ → Fin nSig) → Prop) (v₀ : Fin nV) : Prop :=
  ∃ strat : List (Fin nV × Fin nSig) → Fin nV → Fin nSig × Fin nV,
    (∀ h u, G.isEve u = true → (u, (strat h u).1, (strat h u).2) ∈ G.edges) ∧
    ∀ (v : ℕ → Fin nV) (c : ℕ → Fin nSig), v 0 = v₀ → (∀ t, (v t, c t, v (t + 1)) ∈ G.edges) →
      (∀ t, G.isEve (v t) = true → (c t, v (t + 1)) = strat (List.ofFn fun i : Fin t => (v i, c i)) (v t)) → W c
def ChromaticMem.SufficesOn {k nV nSig : ℕ} (M : ChromaticMem k nSig) (G : FinArena nV nSig) (W : (ℕ → Fin nSig) → Prop) : Prop :=
  ∃ nxt : Fin nV → Fin k → Fin nSig × Fin nV, (∀ u m, G.isEve u = true → (u, (nxt u m).1, (nxt u m).2) ∈ G.edges) ∧
    ∀ v₀ : Fin nV, EveCanWin G W v₀ → ∀ (v : ℕ → Fin nV) (c : ℕ → Fin nSig), v 0 = v₀ →
      (∀ t, (v t, c t, v (t + 1)) ∈ G.edges) → (∀ t, G.isEve (v t) = true → (c t, v (t + 1)) = nxt (v t) (M.run c t)) → W c

def IsEpsProj {nSig : ℕ} (c : ℕ → Option (Fin nSig)) (w : ℕ → Fin nSig) : Prop :=
  ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ k, c (idx k) = some (w k)) ∧ ∀ t, (∀ k, t ≠ idx k) → c t = none
structure EpsArena (V : Type) (nSig : ℕ) where
  edges : Set (V × Option (Fin nSig) × V)
  noDeadEnd : ∀ v : V, ∃ c v', (v, c, v') ∈ edges
  noInfEps : ∀ v : ℕ → V, ¬ ∀ t, (v t, none, v (t + 1)) ∈ edges
  isEve : V → Bool
def EpsArena.EveCanWin {V : Type} {nSig : ℕ} (G : EpsArena V nSig) (W : (ℕ → Fin nSig) → Prop) (v₀ : V) : Prop :=
  ∃ strat : List (V × Option (Fin nSig)) → V → Option (Fin nSig) × V,
    (∀ h u, G.isEve u = true → (u, (strat h u).1, (strat h u).2) ∈ G.edges) ∧
    ∀ (v : ℕ → V) (c : ℕ → Option (Fin nSig)) (w : ℕ → Fin nSig), v 0 = v₀ → (∀ t, (v t, c t, v (t + 1)) ∈ G.edges) →
      (∀ t, G.isEve (v t) = true → (c t, v (t + 1)) = strat (List.ofFn fun i : Fin t => (v i, c i)) (v t)) → IsEpsProj c w → W w
def EpsArena.PositionalSuffices {V : Type} {nSig : ℕ} (G : EpsArena V nSig) (W : (ℕ → Fin nSig) → Prop) : Prop :=
  ∃ nxt : V → Option (Fin nSig) × V, (∀ u, G.isEve u = true → (u, (nxt u).1, (nxt u).2) ∈ G.edges) ∧
    ∀ v₀ : V, G.EveCanWin W v₀ → ∀ (v : ℕ → V) (c : ℕ → Option (Fin nSig)) (w : ℕ → Fin nSig), v 0 = v₀ →
      (∀ t, (v t, c t, v (t + 1)) ∈ G.edges) → (∀ t, G.isEve (v t) = true → (c t, v (t + 1)) = nxt (v t)) → IsEpsProj c w → W w
def CO24PositionalLift : Prop :=
  ∀ (nSig : ℕ) (W : (ℕ → Fin nSig) → Prop), 0 < nSig → IsOmegaRegular W →
    (∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → (⟨0, fun _ _ => 0⟩ : ChromaticMem 1 nSig).SufficesOn G W) →
    ∀ (V : Type) (G : EpsArena V nSig), G.PositionalSuffices W

def VandenhoveConj912 : Prop :=
  ∀ (nSig k : ℕ) (W : (ℕ → Fin nSig) → Prop) (M : ChromaticMem k nSig), 0 < nSig → IsOmegaRegular W →
    (∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → M.SufficesOn G W) → ∀ nV (G : FinArena nV nSig), M.SufficesOn G W
def CasaresOhlmannQuestion2 : Prop :=
  ∃ (nSig k : ℕ) (W : (ℕ → Fin nSig) → Prop), 0 < nSig ∧ IsOmegaRegular W ∧
    (∃ M : ChromaticMem k nSig, ∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → M.SufficesOn G W) ∧
    ¬ (∃ M : ChromaticMem k nSig, ∀ nV (G : FinArena nV nSig), M.SufficesOn G W)

theorem vandenhoveConj912_of_co24 (hCO24 : CO24PositionalLift) : VandenhoveConj912 := by sorry
theorem not_casaresOhlmannQuestion2_of_co24 (hCO24 : CO24PositionalLift) : ¬ CasaresOhlmannQuestion2 := by sorry

end CasaresOhlmann250205840Q2
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves both CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24 (CO24PositionalLift -> VandenhoveConj912) and CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24 (CO24PositionalLift -> ¬ CasaresOhlmannQuestion2) over finite ε-free arenas on a finite alphabet, taking the published k = 1 positional lift of Casares and Ohlmann (TheoretiCS 2026 / arXiv:2401.15384, Theorem 3.3) as an explicit theorem hypothesis CO24PositionalLift rather than a Lean axiom. Checked using only standard Lean axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** The complete k-state-to-1-state reduction on finite ε-free arenas (vandenhoveConj912_of_co24 and not_casaresOhlmannQuestion2_of_co24) is fully mechanized in Lean 4 (Challenge.lean, Solution.lean) using only standard axioms, with the published k = 1 positional lift CO24PositionalLift taken as an explicit hypothesis. The arbitrary-cardinality ε-arena lift (fixed-M Conjecture 9.1.2(2)), the infinite-alphabet quotient reduction, and Section 3's five-way equivalence corollaries are prose-only in the accompanying note.
- **Statement divergences from source paper:** Formalizes the finite ε-free two-player lift (Vandenhove's Conjecture 9.1.2(1) and the uniform arena-independent reading of Casares-Ohlmann Question 2) relative to the published k = 1 positional lift CO24PositionalLift stated as an explicit hypothesis. The accompanying note additionally establishes the arbitrary-cardinality ε-arena lift (Vandenhove's fixed-M Conjecture 9.1.2(2)), the infinite-alphabet quotient reduction, and the pointed per-game-update discussion in Section 1.

## 3. Proof architecture and module map

Challenge.lean defines deterministic min-parity automata, ω-regular objectives, finite chromatic memory structures, finite ε-free arenas, ε-arenas, CO24PositionalLift, VandenhoveConj912, and CasaresOhlmannQuestion2. Solution.lean proves both target theorems in two parts: Part A adjoins a priority-0 reset colour # to m_0, lifts one-player M-sufficiency to W_#, constructs the finite cycle-profile and terminal-acceptance alphabet Λ_m with Ramsey-free ultimately periodic witnesses, and proves one-player positionality of V_m^{q*} (yielding two-player positionality via CO24PositionalLift); Part B builds the excursion-contraction macro-game on M-typed subarenas and prunes Eve's choices one memory state at a time to obtain a positional winning strategy on G x M.

Total Lean source: **2 modules** (**4,391 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 78 | Asymmetric 1-to-2-Player Lift for Chromatic Memory (`arXiv:2502.05840v4`, Sec. 5, Q2) — `DetParityAut` (L12), `DetParityAut.run` (L16), `DetParityAut.Accepts` (L19), `IsOmegaRegular` (L22), `ChromaticMem` (L25), `ChromaticMem.run` (L28), +12 more |
| [`Solution.lean`](Solution.lean) | 4313 | Asymmetric 1-to-2-Player Lift for Chromatic Memory (`arXiv:2502.05840v4`, Sec. 5, Q2) — `DetParityAut` (L12), `DetParityAut.run` (L16), `DetParityAut.Accepts` (L19), `IsOmegaRegular` (L22), `ChromaticMem` (L25), `ChromaticMem.run` (L28), +185 more |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=2 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_parity_games.py`](scripts/verify_parity_games.py) (requires `pip install python-sat`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms CasaresOhlmann250205840Q2.vandenhoveConj912_of_co24\n#print axioms CasaresOhlmann250205840Q2.not_casaresOhlmannQuestion2_of_co24'
```

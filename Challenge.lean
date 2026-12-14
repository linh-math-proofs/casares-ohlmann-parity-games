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

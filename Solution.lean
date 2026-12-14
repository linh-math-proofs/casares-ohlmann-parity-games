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

/-! ## Shared Glue Interface -/

/-- Multi-step transition of `DetParityAut` along a finite word `u`. -/
def DetParityAut.stepList {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)
    (q : Fin nQ) (u : List (Fin nSig)) : Fin nQ :=
  u.foldl A.step q

/-- Multi-step memory update of `ChromaticMem` along a finite word `u`. -/
def ChromaticMem.updList {k nSig : ℕ} (M : ChromaticMem k nSig)
    (m : Fin k) (u : List (Fin nSig)) : Fin k :=
  u.foldl M.upd m

/-- Acceptance of `w` by `A` starting from state `q` instead of `A.qInit`. -/
def DetParityAut.AcceptsFrom {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)
    (q : Fin nQ) (w : ℕ → Fin nSig) : Prop :=
  ({ A with qInit := q } : DetParityAut nQ nSig d).Accepts w

@[simp]
lemma DetParityAut.acceptsFrom_qInit {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)
    (w : ℕ → Fin nSig) : A.AcceptsFrom A.qInit w ↔ A.Accepts w := Iff.rfl

/-- Prepend a finite word `u` to an infinite stream `w`. -/
def prependList {α : Type*} (u : List α) (w : ℕ → α) : ℕ → α :=
  fun t => if h : t < u.length then u[t] else w (t - u.length)

@[simp]
lemma prependList_nil {α : Type*} (w : ℕ → α) : prependList [] w = w := by
  funext t
  simp [prependList]

lemma prependList_cons {α : Type*} (a : α) (u : List α) (w : ℕ → α) :
    prependList (a :: u) w = fun t => match t with | 0 => a | s + 1 => prependList u w s := by
  funext t
  cases t with
  | zero => simp [prependList]
  | succ s => simp [prependList]

lemma prependList_append {α : Type*} (u v : List α) (w : ℕ → α) :
    prependList (u ++ v) w = prependList u (prependList v w) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.cons_append, prependList_cons, prependList_cons, ih]

lemma DetParityAut.run_cons {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)
    (a : Fin nSig) (w : ℕ → Fin nSig) :
    ∀ t : ℕ, A.run (fun k => match k with | 0 => a | s + 1 => w s) (t + 1) =
      ({ A with qInit := A.step A.qInit a } : DetParityAut nQ nSig d).run w t
  | 0 => rfl
  | t + 1 => by
    let w' : ℕ → Fin nSig := fun k => match k with | 0 => a | s + 1 => w s
    change A.step (A.run w' (t + 1)) (w t) =
      A.step (({ A with qInit := A.step A.qInit a } : DetParityAut nQ nSig d).run w t) (w t)
    rw [A.run_cons a w t]

lemma DetParityAut.acceptsFrom_cons {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)
    (q : Fin nQ) (a : Fin nSig) (w : ℕ → Fin nSig) :
    A.AcceptsFrom q (fun k => match k with | 0 => a | s + 1 => w s) ↔
      A.AcceptsFrom (A.step q a) w := by
  let A₀ : DetParityAut nQ nSig d := { A with qInit := q }
  let A₁ : DetParityAut nQ nSig d := { A with qInit := A.step q a }
  let w' : ℕ → Fin nSig := fun k => match k with | 0 => a | s + 1 => w s
  have hrun : ∀ t, A₀.run w' (t + 1) = A₁.run w t := A₀.run_cons a w
  change A₀.Accepts w' ↔ A₁.Accepts w
  constructor
  · rintro ⟨x, hx, hinf, N₀, hbd⟩
    refine ⟨x, hx, fun N => ?_, N₀, fun t ht => ?_⟩
    · rcases hinf (N + 1) with ⟨t, ht, hp⟩
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
      refine ⟨s, by omega, ?_⟩
      simpa [w', A₀, A₁, hrun s] using hp
    · have hp := hbd (t + 1) (by omega)
      simpa [w', A₀, A₁, hrun t] using hp
  · rintro ⟨x, hx, hinf, N₀, hbd⟩
    refine ⟨x, hx, fun N => ?_, N₀ + 1, fun t ht => ?_⟩
    · rcases hinf N with ⟨s, hs, hp⟩
      refine ⟨s + 1, by omega, ?_⟩
      simpa [w', A₀, A₁, hrun s] using hp
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨s, rfl⟩
      have hp := hbd s (by omega)
      simpa [w', A₀, A₁, hrun s] using hp

lemma DetParityAut.acceptsFrom_prependList {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)
    (q : Fin nQ) (u : List (Fin nSig)) (w : ℕ → Fin nSig) :
    A.AcceptsFrom q (prependList u w) ↔ A.AcceptsFrom (A.stepList q u) w := by
  induction u generalizing q with
  | nil => simp [DetParityAut.stepList]
  | cons a u ih =>
    rw [prependList_cons, A.acceptsFrom_cons q a (prependList u w)]
    exact ih (A.step q a)

/-- `(q, m)` is reachable from `(A.qInit, M.mInit)` in the product `A × M`. -/
def ReachablePair {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig)
    (q : Fin nQ) (m : Fin k) : Prop :=
  ∃ u : List (Fin nSig), A.stepList A.qInit u = q ∧ M.updList M.mInit u = m

/-- Cumulative start offsets of an infinite sequence of finite blocks `γ`. -/
def cumLen {α : Type*} (γ : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | i + 1 => cumLen γ i + (γ i).length

lemma cumLen_strictMono {α : Type*} {γ : ℕ → List α} (hne : ∀ i, γ i ≠ []) :
    StrictMono (cumLen γ) :=
  strictMono_nat_of_lt_succ fun i => by
    have hpos : 0 < (γ i).length := List.length_pos_iff.mpr (hne i)
    simp [cumLen]; omega

lemma id_le_cumLen {α : Type*} {γ : ℕ → List α} (hne : ∀ i, γ i ≠ []) (i : ℕ) :
    i ≤ cumLen γ i :=
  (cumLen_strictMono hne).id_le i

/-- Computable block index `b` satisfying `cumLen γ b ≤ t < cumLen γ (b + 1)`. -/
def findBlock {α : Type*} (γ : ℕ → List α) (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun i => cumLen γ i ≤ t)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ t), by simp [cumLen]⟩⟩

lemma findBlock_bounds {α : Type*} {γ : ℕ → List α} (hne : ∀ i, γ i ≠ []) (t : ℕ) :
    cumLen γ (findBlock γ t) ≤ t ∧ t < cumLen γ (findBlock γ t + 1) := by
  let S := (Finset.range (t + 1)).filter (fun i => cumLen γ i ≤ t)
  have hfb : findBlock γ t = S.max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ t), by simp [cumLen]⟩⟩ := rfl
  have hmem : findBlock γ t ∈ S := by rw [hfb]; exact Finset.max'_mem S _
  refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
  by_contra hge
  have hle : cumLen γ (findBlock γ t + 1) ≤ t := by omega
  have hidx : findBlock γ t + 1 ≤ t := le_trans (id_le_cumLen hne _) hle
  have hin : findBlock γ t + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
  have hmax : findBlock γ t + 1 ≤ findBlock γ t := by
    rw [hfb]
    exact Finset.le_max' S (findBlock γ t + 1) hin
  omega

lemma findBlock_eq_of_bounds {α : Type*} {γ : ℕ → List α} (hne : ∀ i, γ i ≠ [])
    {t i : ℕ} (hlo : cumLen γ i ≤ t) (hhi : t < cumLen γ (i + 1)) :
    findBlock γ t = i := by
  rcases findBlock_bounds hne t with ⟨blo, bhi⟩
  have hmono := cumLen_strictMono hne
  rcases lt_trichotomy (findBlock γ t) i with hlt | rfl | hgt
  · have h1 : cumLen γ (findBlock γ t + 1) ≤ cumLen γ i := hmono.monotone (by omega)
    omega
  · rfl
  · have h1 : cumLen γ (i + 1) ≤ cumLen γ (findBlock γ t) := hmono.monotone (by omega)
    omega

/-- Infinite concatenation `γ 0 ++ γ 1 ++ ...` of nonempty finite words. -/
def concatStream {α : Type*} (γ : ℕ → List α) (hne : ∀ i, γ i ≠ []) (t : ℕ) : α :=
  have hb := findBlock_bounds hne t
  (γ (findBlock γ t))[t - cumLen γ (findBlock γ t)]'(by simp [cumLen] at hb; omega)

lemma concatStream_apply {α : Type*} (γ : ℕ → List α) (hne : ∀ i, γ i ≠ [])
    (i j : ℕ) (hj : j < (γ i).length) :
    concatStream γ hne (cumLen γ i + j) = (γ i)[j] := by
  have hlo : cumLen γ i ≤ cumLen γ i + j := Nat.le_add_right _ _
  have hhi : cumLen γ i + j < cumLen γ (i + 1) := by simp [cumLen]; omega
  have hfb := findBlock_eq_of_bounds hne hlo hhi
  unfold concatStream
  dsimp only
  generalize_proofs hp
  revert hp
  rw [hfb]
  intro hp
  congr 1
  omega

lemma exists_cumLen_decomp {α : Type*} (γ : ℕ → List α) (hne : ∀ i, γ i ≠ []) (t : ℕ) :
    ∃ (i j : ℕ) (_ : j < (γ i).length), t = cumLen γ i + j := by
  rcases findBlock_bounds hne t with ⟨blo, bhi⟩
  refine ⟨findBlock γ t, t - cumLen γ (findBlock γ t), ?_, by omega⟩
  simp [cumLen] at bhi
  omega

/-- Frozen interface packaged by Module A (Steps 1–2 + `[CO24]`) and consumed by Module B (Steps 3–4). -/
structure CycleAlphabetWitness {nQ nSig d k : ℕ}
    (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig) (m : Fin k) : Type where
  nLam : ℕ
  hnLam : 0 < nLam
  Vm : (ℕ → Fin nLam) → Prop
  hPosVm : ∀ (V : Type) (H : EpsArena V nLam), H.PositionalSuffices Vm
  encReset : (q : Fin nQ) → ReachablePair A M q m → Fin nLam
  encCycle : (u : List (Fin nSig)) → u ≠ [] → M.updList m u = m → Fin nLam
  encInf : (ℕ → Fin nSig) → Fin nLam
  botLetter : Fin nLam
  equiv_infCycles :
    ∀ (q : Fin nQ) (hq : ReachablePair A M q m)
      (γ : ℕ → List (Fin nSig)) (hne : ∀ i, γ i ≠ []) (hcyc : ∀ i, M.updList m (γ i) = m)
      (y : ℕ → Fin nLam),
      y 0 = encReset q hq →
      (∀ i, y (i + 1) = encCycle (γ i) (hne i) (hcyc i)) →
      (Vm y ↔ A.AcceptsFrom q (concatStream γ hne))
  equiv_finCyclesInf :
    ∀ (q : Fin nQ) (hq : ReachablePair A M q m)
      (n : ℕ) (γ : Fin n → List (Fin nSig))
      (hne : ∀ i, γ i ≠ []) (hcyc : ∀ i, M.updList m (γ i) = m)
      (w : ℕ → Fin nSig) (y : ℕ → Fin nLam),
      y 0 = encReset q hq →
      (∀ i : Fin n, y (i.val + 1) = encCycle (γ i) (hne i) (hcyc i)) →
      y (n + 1) = encInf w →
      (∀ r, n + 2 ≤ r → y r = botLetter) →
      (Vm y ↔ A.AcceptsFrom q (prependList ((List.ofFn γ).flatten) w))


section ModAScope

/-!
# Part A: Reset-Colour Extension and Single-State Macro-Objective Reduction

Steps 1–2 of the asymmetric chromatic-memory lift (see `NOTE.md` §2), packaged
as `build_cycleAlphabetWitness : Nonempty (CycleAlphabetWitness A M m)`.

* §0–§2: parity acceptance of priority streams, the block-min identity
  `acceptsFrom_concatStream`, and `exists_lasso` (every stream has an ultimately periodic
  stream with the same acceptance from every state; pigeonhole on `Fin nQ → Fin nQ`).
* §3–§6: the reset letter `#` (`resetAut`, `resetMem`), transport of one-player sufficiency to
  graphs on finite types (`suffices_typed`) and **Lemma 2** `resetMem_sufficesOn`.
* §7: `suffices_wordArena`, optimal play on one-player graphs whose edges carry finite words.
* §8–§10: the cycle alphabet `Λ_m = Δ_m ⊔ T` (`CycIdx`, `TermIdx`), the automaton `vmAut` of the
  cycle objective `V_m^{q*}` and **Lemma 3** `vm_positional_1P`.
* §11: the witness; `[CO24]` (`CO24PositionalLift`) is used exactly once, for `hPosVm`.

All auxiliary declarations live in the namespace `ModA`.
-/

namespace ModA

/-! ## 0. Parity acceptance of a priority stream -/

/-- Min-parity acceptance of a stream of priorities. -/
def ParityAcc (p : ℕ → ℕ) : Prop :=
  ∃ x : ℕ, Even x ∧ (∀ N : ℕ, ∃ t ≥ N, p t = x) ∧ (∃ N : ℕ, ∀ t ≥ N, x ≤ p t)

lemma parityAcc_congr {p p' : ℕ → ℕ} (h : ∀ t, p t = p' t) : ParityAcc p ↔ ParityAcc p' := by
  have hpp : p = p' := funext h
  rw [hpp]

lemma parityAcc_shift (p : ℕ → ℕ) (s : ℕ) : ParityAcc p ↔ ParityAcc (fun j => p (s + j)) := by
  constructor
  · rintro ⟨x, hx, hinf, N, hbd⟩
    refine ⟨x, hx, fun K => ?_, N, fun j hj => hbd (s + j) (by omega)⟩
    obtain ⟨t, ht, hpt⟩ := hinf (s + K)
    refine ⟨t - s, by omega, ?_⟩
    show p (s + (t - s)) = x
    rw [show s + (t - s) = t by omega, hpt]
  · rintro ⟨x, hx, hinf, N, hbd⟩
    refine ⟨x, hx, fun K => ?_, s + N, fun t ht => ?_⟩
    · obtain ⟨j, hj, hpj⟩ := hinf K
      exact ⟨s + j, by omega, hpj⟩
    · have h1 : x ≤ p (s + (t - s)) := hbd (t - s) (by omega)
      rwa [show s + (t - s) = t by omega] at h1

lemma parityAcc_add_two (p : ℕ → ℕ) : ParityAcc (fun t => p t + 2) ↔ ParityAcc p := by
  constructor
  · rintro ⟨x, hx, hinf, N, hbd⟩
    obtain ⟨t0, _, ht0⟩ := hinf 0
    have ht0' : p t0 + 2 = x := ht0
    refine ⟨x - 2, ?_, fun K => ?_, N, fun t ht => ?_⟩
    · rcases hx with ⟨y, hy⟩
      exact ⟨y - 1, by omega⟩
    · obtain ⟨t, ht, hpt⟩ := hinf K
      have hpt' : p t + 2 = x := hpt
      exact ⟨t, ht, by omega⟩
    · have h1 : x ≤ p t + 2 := hbd t ht
      omega
  · rintro ⟨x, hx, hinf, N, hbd⟩
    refine ⟨x + 2, hx.add even_two, fun K => ?_, N, fun t ht => ?_⟩
    · obtain ⟨t, ht, hpt⟩ := hinf K
      exact ⟨t, ht, by show p t + 2 = x + 2; omega⟩
    · have h1 : x ≤ p t := hbd t ht
      show x + 2 ≤ p t + 2
      omega

lemma exists_liminf (p : ℕ → ℕ) (B : ℕ) (hB : ∀ t, p t ≤ B) :
    ∃ x, (∀ N, ∃ t ≥ N, p t = x) ∧ (∃ N, ∀ t ≥ N, x ≤ p t) := by
  classical
  let P : ℕ → Prop := fun x => ∀ N, ∃ t ≥ N, p t ≤ x
  have hex : ∃ x, P x := ⟨B, fun N => ⟨N, le_rfl, hB N⟩⟩
  let x := @Nat.find P (Classical.decPred P) hex
  have hx : P x := @Nat.find_spec P (Classical.decPred P) hex
  have hbd : ∃ N, ∀ t ≥ N, x ≤ p t := by
    by_contra hcon
    have hcon' : ∀ N, ∃ t ≥ N, p t < x := by
      intro N
      by_contra hN
      exact hcon ⟨N, fun t ht => not_lt.mp fun hlt => hN ⟨t, ht, hlt⟩⟩
    have hx0 : 0 < x := by
      obtain ⟨t, _, ht⟩ := hcon' 0
      omega
    have hP : P (x - 1) := fun N => by
      obtain ⟨t, ht, hlt⟩ := hcon' N
      exact ⟨t, ht, by omega⟩
    have hmin : x ≤ x - 1 := @Nat.find_min' P (Classical.decPred P) hex (x - 1) hP
    omega
  refine ⟨x, fun N => ?_, hbd⟩
  obtain ⟨N0, hN0⟩ := hbd
  obtain ⟨t, ht, hle⟩ := hx (max N N0)
  exact ⟨t, le_trans (le_max_left _ _) ht,
    le_antisymm hle (hN0 t (le_trans (le_max_right _ _) ht))⟩

lemma parityAcc_iff_even_of_liminf {p : ℕ → ℕ} {x : ℕ} (hinf : ∀ N, ∃ t ≥ N, p t = x)
    (hbd : ∃ N, ∀ t ≥ N, x ≤ p t) : ParityAcc p ↔ Even x := by
  constructor
  · rintro ⟨x', hx', hinf', N', hbd'⟩
    obtain ⟨N, hN⟩ := hbd
    obtain ⟨t, ht, hpt⟩ := hinf (max N N')
    obtain ⟨t', ht', hpt'⟩ := hinf' (max N N')
    have h1 : x' ≤ x := hpt ▸ hbd' t (le_trans (le_max_right _ _) ht)
    have h2 : x ≤ x' := hpt' ▸ hN t' (le_trans (le_max_left _ _) ht')
    have hxx : x' = x := le_antisymm h1 h2
    rwa [← hxx]
  · intro hx
    exact ⟨x, hx, hinf, hbd⟩

/-- Block-min identity: a priority stream cut into nonempty finite blocks is parity-accepting
iff the stream of block minima is. -/
lemma parityAcc_blocks {α : Type*} (γ : ℕ → List α) (hne : ∀ i, γ i ≠ []) (p b : ℕ → ℕ)
    (h1 : ∀ i j, j < (γ i).length → b i ≤ p (cumLen γ i + j))
    (h2 : ∀ i, ∃ j, j < (γ i).length ∧ p (cumLen γ i + j) = b i) :
    ParityAcc p ↔ ParityAcc b := by
  have hmono := cumLen_strictMono hne
  have hblock : ∀ (K t : ℕ), cumLen γ K ≤ t →
      ∃ i j, K ≤ i ∧ j < (γ i).length ∧ t = cumLen γ i + j := by
    intro K t hKt
    obtain ⟨i, j, hj, rfl⟩ := exists_cumLen_decomp γ hne t
    refine ⟨i, j, ?_, hj, rfl⟩
    by_contra hlt
    have h3 : cumLen γ (i + 1) ≤ cumLen γ K := hmono.monotone (by omega)
    have h4 : cumLen γ (i + 1) = cumLen γ i + (γ i).length := rfl
    omega
  constructor
  · rintro ⟨x, hx, hinf, N0, hbd⟩
    have hge : ∀ i, N0 ≤ i → x ≤ b i := by
      intro i hi
      obtain ⟨j, hj, hpj⟩ := h2 i
      rw [← hpj]
      exact hbd _ (le_trans hi (le_trans (id_le_cumLen hne i) (Nat.le_add_right _ _)))
    refine ⟨x, hx, fun I => ?_, N0, hge⟩
    obtain ⟨t, ht, hpt⟩ := hinf (cumLen γ (max I N0))
    obtain ⟨i, j, hi, hj, rfl⟩ := hblock (max I N0) t ht
    refine ⟨i, le_trans (le_max_left _ _) hi,
      le_antisymm ?_ (hge i (le_trans (le_max_right _ _) hi))⟩
    rw [← hpt]
    exact h1 i j hj
  · rintro ⟨x, hx, hinf, I0, hbd⟩
    refine ⟨x, hx, fun N => ?_, cumLen γ I0, fun t ht => ?_⟩
    · obtain ⟨i, hi, hbi⟩ := hinf N
      obtain ⟨j, hj, hpj⟩ := h2 i
      exact ⟨cumLen γ i + j,
        le_trans hi (le_trans (id_le_cumLen hne i) (Nat.le_add_right _ _)), by rw [hpj, hbi]⟩
    · obtain ⟨i, j, hi, hj, rfl⟩ := hblock I0 t ht
      exact le_trans (hbd i hi) (h1 i j hj)

/-! ## 1. Streams built from blocks -/

lemma concatStream_unique {α : Type*} (γ : ℕ → List α) (hne : ∀ i, γ i ≠ []) (s : ℕ → α)
    (h : ∀ i j (hj : j < (γ i).length), s (cumLen γ i + j) = (γ i)[j]) :
    s = concatStream γ hne := by
  funext t
  obtain ⟨i, j, hj, rfl⟩ := exists_cumLen_decomp γ hne t
  rw [h i j hj, concatStream_apply γ hne i j hj]

lemma concatStream_congr {α : Type*} {γ γ' : ℕ → List α} (h : ∀ i, γ i = γ' i)
    (hne : ∀ i, γ i ≠ []) (hne' : ∀ i, γ' i ≠ []) :
    concatStream γ hne = concatStream γ' hne' := by
  obtain rfl : γ = γ' := funext h
  rfl

lemma cumLen_shift {α : Type*} (γ : ℕ → List α) :
    ∀ i, cumLen γ (i + 1) = (γ 0).length + cumLen (fun i => γ (i + 1)) i
  | 0 => by simp [cumLen]
  | i + 1 => by
    show cumLen γ (i + 1) + (γ (i + 1)).length =
      (γ 0).length + (cumLen (fun i => γ (i + 1)) i + (γ (i + 1)).length)
    rw [cumLen_shift γ i]
    omega

lemma concatStream_peel {α : Type*} (γ : ℕ → List α) (hne : ∀ i, γ i ≠ []) :
    concatStream γ hne =
      prependList (γ 0) (concatStream (fun i => γ (i + 1)) (fun i => hne (i + 1))) := by
  symm
  apply concatStream_unique
  intro i j hj
  cases i with
  | zero =>
    simp [cumLen, prependList, hj]
  | succ i =>
    rw [cumLen_shift γ i]
    have hnot : ¬ ((γ 0).length + cumLen (fun i => γ (i + 1)) i + j < (γ 0).length) := by omega
    simp only [prependList, hnot, dite_false]
    have e : (γ 0).length + cumLen (fun i => γ (i + 1)) i + j - (γ 0).length =
        cumLen (fun i => γ (i + 1)) i + j := by omega
    rw [e]
    exact concatStream_apply (fun i => γ (i + 1)) (fun i => hne (i + 1)) i j hj

/-- The two-phase block sequence of a lasso `u v^ω` (first block `u ++ v`, then `v` forever). -/
def lassoBlocks {α : Type*} (u v : List α) : ℕ → List α
  | 0 => u ++ v
  | _ + 1 => v

lemma lassoBlocks_ne {α : Type*} (u v : List α) (hv : v ≠ []) : ∀ i, lassoBlocks u v i ≠ []
  | 0 => by simp [lassoBlocks, hv]
  | _ + 1 => hv

/-- The finite segment `w s, w (s+1), …, w (s+n-1)` of a stream. -/
def seg {α : Type*} (w : ℕ → α) : ℕ → ℕ → List α
  | _, 0 => []
  | s, n + 1 => w s :: seg w (s + 1) n

lemma seg_length {α : Type*} (w : ℕ → α) : ∀ (n s : ℕ), (seg w s n).length = n
  | 0, _ => rfl
  | n + 1, s => by simp [seg, seg_length w n (s + 1)]

lemma seg_getElem {α : Type*} (w : ℕ → α) :
    ∀ (n s j : ℕ) (hj : j < (seg w s n).length), (seg w s n)[j] = w (s + j)
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, s, 0, _ => rfl
  | n + 1, s, j + 1, hj => by
    have hj' : j < (seg w (s + 1) n).length := by
      simp only [seg, List.length_cons] at hj
      omega
    have h := seg_getElem w n (s + 1) j hj'
    simp only [seg, List.getElem_cons_succ]
    rw [h]
    congr 1
    omega

/-! ## 2. Runs from an arbitrary state, block runs and block minima -/

section Aut

variable {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d)

/-- The run of `A` on `w` started in state `q`. -/
def runFrom (q : Fin nQ) (w : ℕ → Fin nSig) : ℕ → Fin nQ :=
  ({ A with qInit := q } : DetParityAut nQ nSig d).run w

lemma runFrom_succ (q : Fin nQ) (w : ℕ → Fin nSig) (t : ℕ) :
    runFrom A q w (t + 1) = A.step (runFrom A q w t) (w t) := rfl

lemma acceptsFrom_iff (q : Fin nQ) (w : ℕ → Fin nSig) :
    A.AcceptsFrom q w ↔ ParityAcc (fun t => (A.prio (runFrom A q w t) (w t)).val) := Iff.rfl

lemma stepList_append (q : Fin nQ) (u v : List (Fin nSig)) :
    A.stepList q (u ++ v) = A.stepList (A.stepList q u) v := by
  simp [DetParityAut.stepList, List.foldl_append]

lemma runFrom_add (q : Fin nQ) (c : ℕ → Fin nSig) (s : ℕ) :
    ∀ j, runFrom A (runFrom A q c s) (fun j => c (s + j)) j = runFrom A q c (s + j)
  | 0 => rfl
  | j + 1 => by
    show A.step (runFrom A (runFrom A q c s) (fun j => c (s + j)) j) (c (s + j)) =
      A.step (runFrom A q c (s + j)) (c (s + j))
    rw [runFrom_add q c s j]

lemma acceptsFrom_shift (q : Fin nQ) (c : ℕ → Fin nSig) (s : ℕ) :
    A.AcceptsFrom q c ↔ A.AcceptsFrom (runFrom A q c s) (fun j => c (s + j)) := by
  rw [acceptsFrom_iff A, acceptsFrom_iff A, parityAcc_shift _ s]
  apply parityAcc_congr
  intro j
  show (A.prio (runFrom A q c (s + j)) (c (s + j))).val =
    (A.prio (runFrom A (runFrom A q c s) (fun j => c (s + j)) j) (c (s + j))).val
  rw [runFrom_add A q c s j]

/-- Minimal priority seen while reading `u` from `q` (capped by `d` for the empty word). -/
def minPrio : Fin nQ → List (Fin nSig) → ℕ
  | _, [] => d
  | q, a :: u => min (A.prio q a).val (minPrio (A.step q a) u)

lemma minPrio_le : ∀ (u : List (Fin nSig)) (q : Fin nQ), minPrio A q u ≤ d
  | [], _ => le_rfl
  | _ :: u, _ => le_trans (min_le_right _ _) (minPrio_le u _)

/-- State reached at the start of block `i` when reading the blocks `γ 0, γ 1, …` from `q`. -/
def blockRun (q : Fin nQ) (γ : ℕ → List (Fin nSig)) : ℕ → Fin nQ
  | 0 => q
  | i + 1 => A.stepList (blockRun q γ i) (γ i)

lemma blockRun_shift (q : Fin nQ) (γ : ℕ → List (Fin nSig)) :
    ∀ n, blockRun A q γ (n + 1) = blockRun A (A.stepList q (γ 0)) (fun i => γ (i + 1)) n
  | 0 => rfl
  | n + 1 => by
    show A.stepList (blockRun A q γ (n + 1)) (γ (n + 1)) =
      A.stepList (blockRun A (A.stepList q (γ 0)) (fun i => γ (i + 1)) n) (γ (n + 1))
    rw [blockRun_shift q γ n]

/-- Reading a finite word `u` that sits at offset `s` of the stream `w`. -/
lemma run_along (r : ℕ → Fin nQ) (w : ℕ → Fin nSig)
    (hr : ∀ t, r (t + 1) = A.step (r t) (w t)) :
    ∀ (u : List (Fin nSig)) (s : ℕ), (∀ j (hj : j < u.length), w (s + j) = u[j]) →
      A.stepList (r s) u = r (s + u.length) ∧
      (∀ j, j < u.length → minPrio A (r s) u ≤ (A.prio (r (s + j)) (w (s + j))).val) ∧
      (u ≠ [] → ∃ j, j < u.length ∧ (A.prio (r (s + j)) (w (s + j))).val = minPrio A (r s) u)
  | [], s, _ => ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j), fun h => absurd rfl h⟩
  | a :: u, s, hw => by
    have ha : w s = a := hw 0 (Nat.succ_pos _)
    have hu : ∀ j (hj : j < u.length), w (s + 1 + j) = u[j] := by
      intro j hj
      have h := hw (j + 1) (Nat.succ_lt_succ hj)
      rw [show s + 1 + j = s + (j + 1) by omega, h]
      rfl
    obtain ⟨h1, h2, h3⟩ := run_along r w hr u (s + 1) hu
    have hstep : A.step (r s) a = r (s + 1) := by rw [hr s, ha]
    have hmin : minPrio A (r s) (a :: u) =
        min (A.prio (r s) (w s)).val (minPrio A (r (s + 1)) u) := by
      show min (A.prio (r s) a).val (minPrio A (A.step (r s) a) u) = _
      rw [hstep, ha]
    refine ⟨?_, ?_, ?_⟩
    · show A.stepList (A.step (r s) a) u = r (s + (u.length + 1))
      rw [hstep, h1]
      congr 1
      omega
    · intro j hj
      rw [hmin]
      cases j with
      | zero => exact min_le_left _ _
      | succ j =>
        have h := h2 j (Nat.lt_of_succ_lt_succ hj)
        rw [show s + 1 + j = s + (j + 1) by omega] at h
        exact le_trans (min_le_right _ _) h
    · intro _
      rw [hmin]
      by_cases hu' : u = []
      · subst hu'
        refine ⟨0, Nat.succ_pos _, ?_⟩
        have hle : (A.prio (r s) (w s)).val ≤ d := (A.prio (r s) (w s)).isLt.le
        show (A.prio (r (s + 0)) (w (s + 0))).val = min (A.prio (r s) (w s)).val d
        rw [min_eq_left hle]
        rfl
      · obtain ⟨j, hj, hpj⟩ := h3 hu'
        rcases le_total (A.prio (r s) (w s)).val (minPrio A (r (s + 1)) u) with hle | hle
        · exact ⟨0, Nat.succ_pos _, by rw [min_eq_left hle]; rfl⟩
        · refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
          rw [min_eq_right hle, ← hpj, show s + (j + 1) = s + 1 + j by omega]

/-- Block-min identity for automata: reading the concatenation of nonempty blocks from `q`
is accepting iff the stream of block minima along the block run is parity-accepting. -/
lemma acceptsFrom_concatStream (q : Fin nQ) (γ : ℕ → List (Fin nSig))
    (hne : ∀ i, γ i ≠ []) :
    A.AcceptsFrom q (concatStream γ hne) ↔
      ParityAcc (fun i => minPrio A (blockRun A q γ i) (γ i)) := by
  have hr : ∀ t, runFrom A q (concatStream γ hne) (t + 1) =
      A.step (runFrom A q (concatStream γ hne) t) (concatStream γ hne t) := fun t => rfl
  have halong := fun i => run_along A (runFrom A q (concatStream γ hne)) (concatStream γ hne) hr
    (γ i) (cumLen γ i) (fun j hj => concatStream_apply γ hne i j hj)
  have hQ : ∀ i, runFrom A q (concatStream γ hne) (cumLen γ i) = blockRun A q γ i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      show runFrom A q (concatStream γ hne) (cumLen γ i + (γ i).length) =
        A.stepList (blockRun A q γ i) (γ i)
      rw [← (halong i).1, ih]
  rw [acceptsFrom_iff A]
  apply parityAcc_blocks γ hne
  · intro i j hj
    rw [← hQ i]
    exact (halong i).2.1 j hj
  · intro i
    rw [← hQ i]
    exact (halong i).2.2 (hne i)

lemma acceptsFrom_concatStream_peel (q : Fin nQ) (γ : ℕ → List (Fin nSig))
    (hne : ∀ i, γ i ≠ []) :
    A.AcceptsFrom q (concatStream γ hne) ↔
      A.AcceptsFrom (A.stepList q (γ 0))
        (concatStream (fun i => γ (i + 1)) (fun i => hne (i + 1))) := by
  rw [concatStream_peel γ hne, A.acceptsFrom_prependList]

lemma acceptsFrom_concatStream_drop (q : Fin nQ) (γ : ℕ → List (Fin nSig))
    (hne : ∀ i, γ i ≠ []) :
    ∀ n : ℕ, A.AcceptsFrom q (concatStream γ hne) ↔
      A.AcceptsFrom (blockRun A q γ n)
        (concatStream (fun j => γ (n + j)) (fun j => hne (n + j)))
  | 0 => by
    rw [concatStream_congr (γ := fun j => γ (0 + j)) (γ' := γ) (fun i => by simp)
      (fun j => hne (0 + j)) hne]
    rfl
  | n + 1 => by
    rw [acceptsFrom_concatStream_drop q γ hne n,
      acceptsFrom_concatStream_peel A (blockRun A q γ n) (fun j => γ (n + j))
        (fun j => hne (n + j))]
    rw [concatStream_congr (γ := fun i => γ (n + (i + 1))) (γ' := fun j => γ (n + 1 + j))
      (fun i => by congr 1; omega) (fun i => hne (n + (i + 1))) (fun j => hne (n + 1 + j))]
    rfl

/-- Every stream has an ultimately periodic stream with the same acceptance from every state. -/
theorem exists_lasso (w : ℕ → Fin nSig) :
    ∃ (u v : List (Fin nSig)) (hv : v ≠ []), ∀ q : Fin nQ,
      A.AcceptsFrom q (concatStream (lassoBlocks u v) (lassoBlocks_ne u v hv)) ↔
        A.AcceptsFrom q w := by
  classical
  let π : Fin nQ → ℕ → ℕ := fun q t => (A.prio (runFrom A q w t) (w t)).val
  have hlim : ∀ q, ∃ x, (∀ N, ∃ t ≥ N, π q t = x) ∧ (∃ N, ∀ t ≥ N, x ≤ π q t) :=
    fun q => exists_liminf (π q) d (fun t => (A.prio _ _).isLt.le)
  choose x hxinf hxbd using hlim
  choose N0 hN0 using hxbd
  let T0 : ℕ := Finset.univ.sup N0
  have hT0 : ∀ q t, T0 ≤ t → x q ≤ π q t := fun q t ht =>
    hN0 q t (le_trans (Finset.le_sup (Finset.mem_univ q)) ht)
  have hnext : ∀ T, ∃ T', T < T' ∧ ∀ q, ∃ t, T ≤ t ∧ t < T' ∧ π q t = x q := by
    intro T
    choose tq htq hπ using fun q => hxinf q T
    refine ⟨max (T + 1) (Finset.univ.sup tq + 1), lt_of_lt_of_le (Nat.lt_succ_self T)
      (le_max_left _ _), fun q => ⟨tq q, htq q, ?_, hπ q⟩⟩
    exact lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ q)))
      (le_max_right _ _)
  choose nextCut hgt hcut using hnext
  let τ : ℕ → ℕ := fun r => nextCut^[r] T0
  have hτ_succ : ∀ r, τ (r + 1) = nextCut (τ r) :=
    fun r => Function.iterate_succ_apply' nextCut r T0
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun r => by
    rw [hτ_succ]
    exact hgt _
  have hτ_ge : ∀ r, T0 ≤ τ r := fun r => hτ_mono.monotone (Nat.zero_le r)
  let F : ℕ → Fin nQ → Fin nQ := fun t q => runFrom A q w t
  have key : ∃ r1 r2, r1 < r2 ∧ F (τ r1) = F (τ r2) := by
    obtain ⟨r1, r2, hne12, hF⟩ := Finite.exists_ne_map_eq_of_infinite (fun r => F (τ r))
    rcases lt_or_gt_of_ne hne12 with h | h
    · exact ⟨r1, r2, h, hF⟩
    · exact ⟨r2, r1, h, hF.symm⟩
  obtain ⟨r1, r2, hlt, hF⟩ := key
  have hab : τ r1 < τ r2 := hτ_mono hlt
  have hcutab : ∀ q, ∃ t, τ r1 ≤ t ∧ t < τ r2 ∧ π q t = x q := by
    intro q
    obtain ⟨t, h1, h2, h3⟩ := hcut (τ r1) q
    refine ⟨t, h1, lt_of_lt_of_le h2 ?_, h3⟩
    rw [← hτ_succ r1]
    exact hτ_mono.monotone hlt
  have hvne : seg w (τ r1) (τ r2 - τ r1) ≠ [] := by
    intro h
    have hlen := seg_length w (τ r2 - τ r1) (τ r1)
    rw [h] at hlen
    simp at hlen
    omega
  refine ⟨seg w 0 (τ r1), seg w (τ r1) (τ r2 - τ r1), hvne, fun q => ?_⟩
  have hr : ∀ t, runFrom A q w (t + 1) = A.step (runFrom A q w t) (w t) := fun t => rfl
  have hu := run_along A (runFrom A q w) w hr (seg w 0 (τ r1)) 0
    (fun j hj => (seg_getElem w (τ r1) 0 j hj).symm)
  have hv := run_along A (runFrom A q w) w hr (seg w (τ r1) (τ r2 - τ r1)) (τ r1)
    (fun j hj => (seg_getElem w (τ r2 - τ r1) (τ r1) j hj).symm)
  rw [seg_length] at hu hv
  have hgu : A.stepList q (seg w 0 (τ r1)) = runFrom A q w (τ r1) := by
    have h := hu.1
    rw [Nat.zero_add] at h
    exact h
  have hgv : A.stepList (runFrom A q w (τ r1)) (seg w (τ r1) (τ r2 - τ r1)) =
      runFrom A q w (τ r1) := by
    rw [hv.1, show τ r1 + (τ r2 - τ r1) = τ r2 by omega]
    exact (congrFun hF q).symm
  have hmin : minPrio A (runFrom A q w (τ r1)) (seg w (τ r1) (τ r2 - τ r1)) = x q := by
    obtain ⟨j, hj, hpj⟩ := hv.2.2 hvne
    obtain ⟨t, hat, htb, hπt⟩ := hcutab q
    apply le_antisymm
    · have h := hv.2.1 (t - τ r1) (by omega)
      rw [show τ r1 + (t - τ r1) = t by omega] at h
      exact le_trans h (le_of_eq hπt)
    · rw [← hpj]
      exact hT0 q (τ r1 + j) (le_trans (hτ_ge r1) (Nat.le_add_right _ _))
  rw [acceptsFrom_concatStream A]
  have hrun : ∀ i, blockRun A q
      (lassoBlocks (seg w 0 (τ r1)) (seg w (τ r1) (τ r2 - τ r1))) (i + 1) =
        runFrom A q w (τ r1) := by
    intro i
    induction i with
    | zero =>
      show A.stepList q (seg w 0 (τ r1) ++ seg w (τ r1) (τ r2 - τ r1)) = _
      rw [stepList_append A, hgu, hgv]
    | succ i ih =>
      show A.stepList (blockRun A q _ (i + 1)) (seg w (τ r1) (τ r2 - τ r1)) = _
      rw [ih, hgv]
  have hval : ∀ i, minPrio A (blockRun A q
      (lassoBlocks (seg w 0 (τ r1)) (seg w (τ r1) (τ r2 - τ r1))) (i + 1))
      (lassoBlocks (seg w 0 (τ r1)) (seg w (τ r1) (τ r2 - τ r1)) (i + 1)) = x q := by
    intro i
    rw [hrun i]
    exact hmin
  have hliminf : ParityAcc (fun i => minPrio A (blockRun A q
      (lassoBlocks (seg w 0 (τ r1)) (seg w (τ r1) (τ r2 - τ r1))) i)
      (lassoBlocks (seg w 0 (τ r1)) (seg w (τ r1) (τ r2 - τ r1)) i)) ↔ Even (x q) := by
    apply parityAcc_iff_even_of_liminf
    · intro N
      exact ⟨N + 1, Nat.le_succ N, hval N⟩
    · refine ⟨1, fun i hi => ?_⟩
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact le_of_eq (hval i').symm
  rw [hliminf, acceptsFrom_iff A]
  exact (parityAcc_iff_even_of_liminf (hxinf q) ⟨N0 q, hN0 q⟩).symm

end Aut

/-! ## 3. Memory runs along blocks -/

section Mem

variable {k nSig : ℕ} (M : ChromaticMem k nSig)

lemma updList_along (w : ℕ → Fin nSig) :
    ∀ (u : List (Fin nSig)) (s : ℕ), (∀ j (hj : j < u.length), w (s + j) = u[j]) →
      M.updList (M.run w s) u = M.run w (s + u.length)
  | [], _, _ => rfl
  | a :: u, s, hw => by
    have ha : w s = a := hw 0 (Nat.succ_pos _)
    have hu : ∀ j (hj : j < u.length), w (s + 1 + j) = u[j] := by
      intro j hj
      have h := hw (j + 1) (Nat.succ_lt_succ hj)
      rw [show s + 1 + j = s + (j + 1) by omega, h]
      rfl
    have h1 := updList_along w u (s + 1) hu
    show M.updList (M.upd (M.run w s) a) u = M.run w (s + (u.length + 1))
    rw [← ha]
    show M.updList (M.run w (s + 1)) u = M.run w (s + (u.length + 1))
    rw [h1]
    congr 1
    omega

/-- Memory state at the start of block `i` when reading the blocks `γ 0, γ 1, …`. -/
def memSeq (γ : ℕ → List (Fin nSig)) : ℕ → Fin k
  | 0 => M.mInit
  | i + 1 => M.updList (memSeq γ i) (γ i)

lemma run_concatStream_cumLen (γ : ℕ → List (Fin nSig)) (hne : ∀ i, γ i ≠ []) :
    ∀ i, M.run (concatStream γ hne) (cumLen γ i) = memSeq M γ i
  | 0 => rfl
  | i + 1 => by
    show M.run (concatStream γ hne) (cumLen γ i + (γ i).length) = M.updList (memSeq M γ i) (γ i)
    rw [← run_concatStream_cumLen γ hne i,
      updList_along M (concatStream γ hne) (γ i) (cumLen γ i)
        (fun j hj => concatStream_apply γ hne i j hj)]

end Mem

/-! ## 4. The reset letter `#` -/

section ResetDefs

variable {nQ nSig d k : ℕ}

/-- `A` extended with a reset letter `# = Fin.last nSig`: priorities shifted by `2`,
`#` jumps to the initial state with priority `0`. -/
def resetAut (A : DetParityAut nQ nSig d) : DetParityAut nQ (nSig + 1) (d + 2) where
  qInit := A.qInit
  step q x := Fin.lastCases (motive := fun _ => Fin nQ) A.qInit (fun c => A.step q c) x
  prio q x := Fin.lastCases (motive := fun _ => Fin (d + 2)) ⟨0, Nat.succ_pos _⟩
    (fun c => ⟨(A.prio q c).val + 2, Nat.add_lt_add_right (A.prio q c).isLt 2⟩) x

/-- `M` extended with the reset letter: `#` resets the memory to its initial state. -/
def resetMem (M : ChromaticMem k nSig) : ChromaticMem k (nSig + 1) where
  mInit := M.mInit
  upd m x := Fin.lastCases (motive := fun _ => Fin k) M.mInit (fun c => M.upd m c) x

variable (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig)

@[simp] lemma resetAut_qInit : (resetAut A).qInit = A.qInit := rfl

@[simp] lemma resetAut_step_castSucc (q : Fin nQ) (c : Fin nSig) :
    (resetAut A).step q c.castSucc = A.step q c := by
  simp [resetAut]

@[simp] lemma resetAut_step_last (q : Fin nQ) :
    (resetAut A).step q (Fin.last nSig) = A.qInit := by
  simp [resetAut]

@[simp] lemma resetAut_prio_castSucc (q : Fin nQ) (c : Fin nSig) :
    ((resetAut A).prio q c.castSucc).val = (A.prio q c).val + 2 := by
  simp [resetAut]

@[simp] lemma resetAut_prio_last (q : Fin nQ) :
    ((resetAut A).prio q (Fin.last nSig)).val = 0 := by
  simp [resetAut]

@[simp] lemma resetMem_mInit : (resetMem M).mInit = M.mInit := rfl

@[simp] lemma resetMem_upd_castSucc (m : Fin k) (c : Fin nSig) :
    (resetMem M).upd m c.castSucc = M.upd m c := by
  simp [resetMem]

@[simp] lemma resetMem_upd_last (m : Fin k) :
    (resetMem M).upd m (Fin.last nSig) = M.mInit := by
  simp [resetMem]

lemma resetAut_stepList_map : ∀ (u : List (Fin nSig)) (q : Fin nQ),
    (resetAut A).stepList q (u.map Fin.castSucc) = A.stepList q u
  | [], _ => rfl
  | a :: u, q => by
    show (resetAut A).stepList ((resetAut A).step q a.castSucc) (u.map Fin.castSucc) =
      A.stepList (A.step q a) u
    rw [resetAut_step_castSucc, resetAut_stepList_map u]

lemma resetMem_updList_map : ∀ (u : List (Fin nSig)) (m : Fin k),
    (resetMem M).updList m (u.map Fin.castSucc) = M.updList m u
  | [], _ => rfl
  | a :: u, m => by
    show (resetMem M).updList ((resetMem M).upd m a.castSucc) (u.map Fin.castSucc) =
      M.updList (M.upd m a) u
    rw [resetMem_upd_castSucc, resetMem_updList_map u]

lemma resetAut_runFrom_lift (q : Fin nQ) (w : ℕ → Fin nSig) :
    ∀ t, runFrom (resetAut A) q (fun t => (w t).castSucc) t = runFrom A q w t
  | 0 => rfl
  | t + 1 => by
    show (resetAut A).step (runFrom (resetAut A) q (fun t => (w t).castSucc) t) (w t).castSucc =
      A.step (runFrom A q w t) (w t)
    rw [resetAut_step_castSucc, resetAut_runFrom_lift q w t]

lemma resetAut_acceptsFrom_lift (q : Fin nQ) (w : ℕ → Fin nSig) :
    (resetAut A).AcceptsFrom q (fun t => (w t).castSucc) ↔ A.AcceptsFrom q w := by
  rw [acceptsFrom_iff, acceptsFrom_iff]
  refine Iff.trans (parityAcc_congr fun t => ?_) (parityAcc_add_two _)
  show ((resetAut A).prio (runFrom (resetAut A) q (fun t => (w t).castSucc) t)
    (w t).castSucc).val = (A.prio (runFrom A q w t) (w t)).val + 2
  rw [resetAut_runFrom_lift A q w t, resetAut_prio_castSucc]

lemma resetAut_accepts_of_inf_last (c : ℕ → Fin (nSig + 1))
    (h : ∀ N, ∃ t ≥ N, c t = Fin.last nSig) : (resetAut A).Accepts c := by
  refine ⟨0, Even.zero, fun N => ?_, 0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨t, ht, hct⟩ := h N
  exact ⟨t, ht, by rw [hct, resetAut_prio_last]⟩

lemma resetAut_accepts_of_suffix (c : ℕ → Fin (nSig + 1)) (s : ℕ) (c' : ℕ → Fin nSig)
    (hs : (resetAut A).run c s = A.qInit) (hc : ∀ j, c (s + j) = (c' j).castSucc) :
    (resetAut A).Accepts c ↔ A.Accepts c' := by
  have h1 := acceptsFrom_shift (resetAut A) (resetAut A).qInit c s
  have hfun : (fun j => c (s + j)) = fun j => (c' j).castSucc := funext hc
  have hrun : runFrom (resetAut A) (resetAut A).qInit c s = A.qInit := hs
  rw [hfun, hrun] at h1
  exact h1.trans (resetAut_acceptsFrom_lift A A.qInit c')

lemma resetMem_run_suffix (c : ℕ → Fin (nSig + 1)) (s : ℕ) (c' : ℕ → Fin nSig)
    (hs : (resetMem M).run c s = M.mInit) (hc : ∀ j, c (s + j) = (c' j).castSucc) :
    ∀ j, (resetMem M).run c (s + j) = M.run c' j
  | 0 => hs
  | j + 1 => by
    show (resetMem M).upd ((resetMem M).run c (s + j)) (c (s + j)) = M.upd (M.run c' j) (c' j)
    rw [resetMem_run_suffix c s c' hs hc j, hc j, resetMem_upd_castSucc]

end ResetDefs

/-! ## 5. One-player arenas: paths, strategies and transport to finite types -/

lemma path_of_eveCanWin {nV nSig : ℕ} (G : FinArena nV nSig) (hEve : ∀ v, G.isEve v = true)
    (W : (ℕ → Fin nSig) → Prop) (v₀ : Fin nV) (h : EveCanWin G W v₀) :
    ∃ (p : ℕ → Fin nV) (a : ℕ → Fin nSig), p 0 = v₀ ∧
      (∀ t, (p t, a t, p (t + 1)) ∈ G.edges) ∧ W a := by
  obtain ⟨strat, hValid, hWin⟩ := h
  let stepFn : List (Fin nV × Fin nSig) × Fin nV → List (Fin nV × Fin nSig) × Fin nV :=
    fun s => (s.1 ++ [(s.2, (strat s.1 s.2).1)], (strat s.1 s.2).2)
  let st : ℕ → List (Fin nV × Fin nSig) × Fin nV := fun t => stepFn^[t] ([], v₀)
  let p : ℕ → Fin nV := fun t => (st t).2
  let a : ℕ → Fin nSig := fun t => (strat (st t).1 (p t)).1
  have hst_succ : ∀ t, st (t + 1) = stepFn (st t) :=
    fun t => Function.iterate_succ_apply' stepFn t ([], v₀)
  have hp_succ : ∀ t, p (t + 1) = (strat (st t).1 (p t)).2 := fun t => by
    show (st (t + 1)).2 = _
    rw [hst_succ t]
  have hhist : ∀ t, (st t).1 = List.ofFn (fun i : Fin t => (p i, a i)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hfst : (st (t + 1)).1 = (st t).1 ++ [(p t, a t)] := by rw [hst_succ t]
      rw [hfst, ih, List.ofFn_succ', List.concat_eq_append]
      rfl
  have hedge : ∀ t, (p t, a t, p (t + 1)) ∈ G.edges := fun t => by
    rw [hp_succ t]
    exact hValid _ _ (hEve _)
  refine ⟨p, a, rfl, hedge, hWin p a rfl hedge fun t _ => ?_⟩
  rw [← hhist t, hp_succ t]

lemma eveCanWin_of_path {nV nSig : ℕ} (G : FinArena nV nSig) (hEve : ∀ v, G.isEve v = true)
    (W : (ℕ → Fin nSig) → Prop) (p : ℕ → Fin nV) (a : ℕ → Fin nSig)
    (hp : ∀ t, (p t, a t, p (t + 1)) ∈ G.edges) (hW : W a) : EveCanWin G W (p 0) := by
  classical
  refine ⟨fun h u => if u = p h.length then (a h.length, p (h.length + 1))
      else ((G.noDeadEnd u).choose, (G.noDeadEnd u).choose_spec.choose), ?_, ?_⟩
  · intro h u _
    dsimp only
    by_cases hu : u = p h.length
    · rw [if_pos hu, hu]
      exact hp _
    · rw [if_neg hu]
      exact (G.noDeadEnd u).choose_spec.choose_spec
  · intro v c hv0 _ hcons
    have hstep : ∀ t, v t = p t → (c t, v (t + 1)) = (a t, p (t + 1)) := by
      intro t ht
      have h := hcons t (hEve _)
      rw [h]
      dsimp only
      rw [List.length_ofFn, if_pos ht]
    have hv : ∀ t, v t = p t := by
      intro t
      induction t with
      | zero => exact hv0
      | succ t ih => exact (Prod.mk.inj (hstep t ih)).2
    have hc : c = a := funext fun t => (Prod.mk.inj (hstep t (hv t))).1
    rw [hc]
    exact hW

/-- A memory structure that suffices on all finite one-player arenas also suffices on
one-player "arenas" whose vertex set is an arbitrary finite type and whose edges are given
by a predicate. -/
theorem suffices_typed {k nS : ℕ} (M' : ChromaticMem k nS) (W' : (ℕ → Fin nS) → Prop)
    (hSuff : ∀ nV (G : FinArena nV nS), (∀ v, G.isEve v = true) → M'.SufficesOn G W')
    {X : Type} [Finite X] (E : X → Fin nS → X → Prop) (hE : ∀ x, ∃ a x', E x a x') :
    ∃ nxt : X → Fin k → Fin nS × X, (∀ x m, E x (nxt x m).1 (nxt x m).2) ∧
      ∀ (p : ℕ → X) (a : ℕ → Fin nS), (∀ t, E (p t) (a t) (p (t + 1))) → W' a →
        ∀ (v : ℕ → X) (c : ℕ → Fin nS), v 0 = p 0 →
          (∀ t, (c t, v (t + 1)) = nxt (v t) (M'.run c t)) → W' c := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  have hmem : ∀ (x : X) (a : Fin nS) (x' : X),
      (e x, a, e x') ∈ (Finset.univ.filter
        (fun t : Fin n × Fin nS × Fin n => E (e.symm t.1) t.2.1 (e.symm t.2.2))) ↔ E x a x' := by
    intro x a x'
    simp
  let G : FinArena n nS :=
    { edges := Finset.univ.filter
        (fun t : Fin n × Fin nS × Fin n => E (e.symm t.1) t.2.1 (e.symm t.2.2))
      noDeadEnd := fun v => by
        obtain ⟨a, x', h⟩ := hE (e.symm v)
        refine ⟨a, e x', ?_⟩
        have h2 := (hmem (e.symm v) a x').mpr h
        rwa [Equiv.apply_symm_apply] at h2
      isEve := fun _ => true }
  obtain ⟨nxtG, hValid, hWin⟩ := hSuff n G (fun _ => rfl)
  have hvalid' : ∀ x m, E x (nxtG (e x) m).1 (e.symm (nxtG (e x) m).2) := by
    intro x m
    have h := hValid (e x) m rfl
    have h2 : (e x, (nxtG (e x) m).1, e (e.symm (nxtG (e x) m).2)) ∈ G.edges := by
      rwa [Equiv.apply_symm_apply]
    exact (hmem _ _ _).mp h2
  refine ⟨fun x m => ((nxtG (e x) m).1, e.symm (nxtG (e x) m).2), hvalid', ?_⟩
  intro p a hp hW v c hv0 hcons
  have hwin0 : EveCanWin G W' (e (p 0)) :=
    eveCanWin_of_path G (fun _ => rfl) W' (fun t => e (p t)) a
      (fun t => (hmem _ _ _).mpr (hp t)) hW
  have hc1 : ∀ t, c t = (nxtG (e (v t)) (M'.run c t)).1 := fun t => (Prod.mk.inj (hcons t)).1
  have hc2 : ∀ t, e (v (t + 1)) = (nxtG (e (v t)) (M'.run c t)).2 := fun t => by
    have h := (Prod.mk.inj (hcons t)).2
    rw [h, Equiv.apply_symm_apply]
  refine hWin (e (p 0)) hwin0 (fun t => e (v t)) c (by rw [hv0]) (fun t => ?_) (fun t _ => ?_)
  · have h := hValid (e (v t)) (M'.run c t) rfl
    rw [← hc1 t, ← hc2 t] at h
    exact h
  · exact Prod.ext (hc1 t) (hc2 t)

/-! ## 6. Lemma 2: the reset letter preserves one-player sufficiency -/

section Reset

variable {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig)
variable {nV : ℕ} (B : FinArena nV (nSig + 1))

/-- `v` has an infinite path whose colour stream is accepted by `resetAut A`. -/
def WinPath (v : Fin nV) : Prop :=
  ∃ (p : ℕ → Fin nV) (a : ℕ → Fin (nSig + 1)), p 0 = v ∧
    (∀ t, (p t, a t, p (t + 1)) ∈ B.edges) ∧ (resetAut A).Accepts a

/-- `r` non-reset steps lead from `v` to the source of a reset edge into the winning region. -/
def AttrN : ℕ → Fin nV → Prop
  | 0, v => ∃ x', (v, Fin.last nSig, x') ∈ B.edges ∧ WinPath A B x'
  | r + 1, v => ∃ (a : Fin nSig) (w : Fin nV), (v, a.castSucc, w) ∈ B.edges ∧ AttrN r w

lemma attrN_zero (v : Fin nV) :
    AttrN A B 0 v ↔ ∃ x', (v, Fin.last nSig, x') ∈ B.edges ∧ WinPath A B x' := Iff.rfl

lemma attrN_succ (r : ℕ) (v : Fin nV) :
    AttrN A B (r + 1) v ↔
      ∃ (a : Fin nSig) (w : Fin nV), (v, a.castSucc, w) ∈ B.edges ∧ AttrN A B r w := Iff.rfl

def Attr (v : Fin nV) : Prop := ∃ r, AttrN A B r v

/-- `v` starts an infinite reset-free path avoiding `Attr`. -/
def Safe (v : Fin nV) : Prop :=
  ∃ (p : ℕ → Fin nV) (a : ℕ → Fin nSig), p 0 = v ∧
    ∀ t, ¬ Attr A B (p t) ∧ (p t, (a t).castSucc, p (t + 1)) ∈ B.edges

lemma Safe.not_attr {v : Fin nV} (h : Safe A B v) : ¬ Attr A B v := by
  obtain ⟨p, a, hp0, hp⟩ := h
  rw [← hp0]
  exact (hp 0).1

lemma safe_of_path (p : ℕ → Fin nV) (a : ℕ → Fin nSig)
    (hp : ∀ t, ¬ Attr A B (p t) ∧ (p t, (a t).castSucc, p (t + 1)) ∈ B.edges) (t : ℕ) :
    Safe A B (p t) :=
  ⟨fun j => p (t + j), fun j => a (t + j), rfl, fun j => hp (t + j)⟩

open Classical in
/-- Least number of non-reset steps needed to reach the source of a good reset edge. -/
noncomputable def attrRank (v : Fin nV) : ℕ := if h : Attr A B v then Nat.find h else 0

lemma attrRank_spec {v : Fin nV} (h : Attr A B v) : AttrN A B (attrRank A B v) v := by
  classical
  unfold attrRank
  rw [dif_pos h]
  exact Nat.find_spec h

lemma attrRank_le {v : Fin nV} {r : ℕ} (h : AttrN A B r v) : attrRank A B v ≤ r := by
  classical
  unfold attrRank
  rw [dif_pos ⟨r, h⟩]
  exact Nat.find_min' _ h

lemma exists_attr_move (v : Fin nV) (h : Attr A B v) :
    ∃ cw : Fin (nSig + 1) × Fin nV, (v, cw.1, cw.2) ∈ B.edges ∧
      ((cw.1 = Fin.last nSig ∧ WinPath A B cw.2) ∨
        (cw.1 ≠ Fin.last nSig ∧ Attr A B cw.2 ∧ attrRank A B cw.2 < attrRank A B v)) := by
  have hspec := attrRank_spec A B h
  cases hr : attrRank A B v with
  | zero =>
    rw [hr] at hspec
    obtain ⟨x', hedge, hW⟩ := (attrN_zero A B v).mp hspec
    exact ⟨(Fin.last nSig, x'), hedge, Or.inl ⟨rfl, hW⟩⟩
  | succ r =>
    rw [hr] at hspec
    obtain ⟨a, w, hedge, hN⟩ := (attrN_succ A B r v).mp hspec
    exact ⟨(a.castSucc, w), hedge, Or.inr ⟨Fin.castSucc_ne_last a, ⟨r, hN⟩,
      Nat.lt_succ_of_le (attrRank_le A B hN)⟩⟩

/-- A winning vertex outside the attractor wins along a reset-free path avoiding the attractor. -/
lemma winPath_not_attr (v : Fin nV) (hZ : WinPath A B v) (hna : ¬ Attr A B v) :
    ∃ (p : ℕ → Fin nV) (a : ℕ → Fin nSig), p 0 = v ∧
      (∀ t, ¬ Attr A B (p t) ∧ (p t, (a t).castSucc, p (t + 1)) ∈ B.edges) ∧ A.Accepts a := by
  obtain ⟨p, a, hp0, hedge, hacc⟩ := hZ
  have hback : ∀ t, (∀ s, s < t → a s ≠ Fin.last nSig) → Attr A B (p t) → Attr A B (p 0) := by
    intro t
    induction t with
    | zero => exact fun _ h => h
    | succ t ih =>
      intro hlt hA
      obtain ⟨r, hr⟩ := hA
      obtain ⟨a', ha'⟩ := Fin.exists_castSucc_eq.mpr (hlt t (Nat.lt_succ_self t))
      refine ih (fun s hs => hlt s (Nat.lt_succ_of_lt hs)) ⟨r + 1, a', p (t + 1), ?_, hr⟩
      rw [ha']
      exact hedge t
  have hreset : ∀ t, a t = Fin.last nSig → Attr A B (p t) := by
    intro t hat
    refine ⟨0, p (t + 1), ?_, fun j => p (t + 1 + j), fun j => a (t + 1 + j), rfl,
      fun j => hedge (t + 1 + j), ?_⟩
    · rw [← hat]
      exact hedge t
    · have h1 := (acceptsFrom_shift (resetAut A) (resetAut A).qInit a (t + 1)).mp hacc
      have hrun : runFrom (resetAut A) (resetAut A).qInit a (t + 1) = A.qInit := by
        show (resetAut A).step _ (a t) = A.qInit
        rw [hat, resetAut_step_last]
      rw [hrun] at h1
      exact h1
  have hkey : ∀ t, a t ≠ Fin.last nSig ∧ ¬ Attr A B (p t) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      have hnA : ¬ Attr A B (p t) := fun hA =>
        hna (hp0 ▸ hback t (fun s hs => (ih s hs).1) hA)
      exact ⟨fun hat => hnA (hreset t hat), hnA⟩
  choose a' ha' using fun t => Fin.exists_castSucc_eq.mpr (hkey t).1
  refine ⟨p, a', hp0, fun t => ⟨(hkey t).2, by rw [ha' t]; exact hedge t⟩, ?_⟩
  have hfun : a = fun t => (a' t).castSucc := funext fun t => (ha' t).symm
  rw [hfun] at hacc
  exact (resetAut_acceptsFrom_lift A A.qInit a').mp hacc

/-- **Lemma 2.** If `M` suffices for `A` on all finite one-player arenas, then `resetMem M`
suffices for `resetAut A` on all finite one-player arenas over the extended alphabet. -/
theorem resetMem_sufficesOn
    (h1P : ∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → M.SufficesOn G A.Accepts)
    (hEve : ∀ v, B.isEve v = true) :
    (resetMem M).SufficesOn B (resetAut A).Accepts := by
  classical
  have hE0 : ∀ x : {v : Fin nV // Safe A B v}, ∃ (a : Fin nSig) (x' : {v : Fin nV // Safe A B v}),
      (x.1, a.castSucc, x'.1) ∈ B.edges := by
    rintro ⟨v, p, a, hp0, hp⟩
    refine ⟨a 0, ⟨p 1, safe_of_path A B p a hp 1⟩, ?_⟩
    show (v, (a 0).castSucc, p 1) ∈ B.edges
    rw [← hp0]
    exact (hp 0).2
  obtain ⟨nxt0, hval0, hwin0⟩ := suffices_typed M A.Accepts h1P
    (fun (x : {v : Fin nV // Safe A B v}) (a : Fin nSig) (x' : {v : Fin nV // Safe A B v}) =>
      (x.1, a.castSucc, x'.1) ∈ B.edges) hE0
  let nxt : Fin nV → Fin k → Fin (nSig + 1) × Fin nV := fun v m' =>
    if hA : Attr A B v then (exists_attr_move A B v hA).choose
    else if hS : Safe A B v then ((nxt0 ⟨v, hS⟩ m').1.castSucc, (nxt0 ⟨v, hS⟩ m').2.1)
    else ((B.noDeadEnd v).choose, (B.noDeadEnd v).choose_spec.choose)
  have hnxt_attr : ∀ v m', Attr A B v → (v, (nxt v m').1, (nxt v m').2) ∈ B.edges ∧
      (((nxt v m').1 = Fin.last nSig ∧ WinPath A B (nxt v m').2) ∨
        ((nxt v m').1 ≠ Fin.last nSig ∧ Attr A B (nxt v m').2 ∧
          attrRank A B (nxt v m').2 < attrRank A B v)) := by
    intro v m' hA
    simp only [nxt, dif_pos hA]
    exact (exists_attr_move A B v hA).choose_spec
  have hnxt_safe : ∀ v m' (hS : Safe A B v),
      nxt v m' = ((nxt0 ⟨v, hS⟩ m').1.castSucc, (nxt0 ⟨v, hS⟩ m').2.1) := by
    intro v m' hS
    simp only [nxt, dif_neg hS.not_attr, dif_pos hS]
  have hvalid : ∀ v m', (v, (nxt v m').1, (nxt v m').2) ∈ B.edges := by
    intro v m'
    by_cases hA : Attr A B v
    · exact (hnxt_attr v m' hA).1
    · by_cases hS : Safe A B v
      · rw [hnxt_safe v m' hS]
        exact hval0 ⟨v, hS⟩ m'
      · simp only [nxt, dif_neg hA, dif_neg hS]
        exact (B.noDeadEnd v).choose_spec.choose_spec
  refine ⟨nxt, fun u m' _ => hvalid u m', ?_⟩
  intro v₀ hwin v c hv0 _ hcons
  have hcA : ∀ t, (nxt (v t) ((resetMem M).run c t)).1 = c t :=
    fun t => (congrArg Prod.fst (hcons t (hEve _))).symm
  have hvA : ∀ t, (nxt (v t) ((resetMem M).run c t)).2 = v (t + 1) :=
    fun t => (congrArg Prod.snd (hcons t (hEve _))).symm
  have hZ0 : WinPath A B v₀ := path_of_eveCanWin B hEve _ v₀ hwin
  have hK : ∀ x, WinPath A B x → Attr A B x ∨ Safe A B x := by
    intro x hx
    by_cases hA : Attr A B x
    · exact Or.inl hA
    · obtain ⟨p, a, hp0, hp, _⟩ := winPath_not_attr A B x hx hA
      exact Or.inr (hp0 ▸ safe_of_path A B p a hp 0)
  have hInv : ∀ t, Attr A B (v t) ∨ Safe A B (v t) := by
    intro t
    induction t with
    | zero =>
      rw [hv0]
      exact hK v₀ hZ0
    | succ t ih =>
      rcases ih with hA | hS
      · have hor := (hnxt_attr (v t) ((resetMem M).run c t) hA).2
        rw [hcA t, hvA t] at hor
        rcases hor with ⟨_, hW⟩ | ⟨_, hA', _⟩
        · exact hK _ hW
        · exact Or.inl hA'
      · have h := hvA t
        rw [hnxt_safe (v t) _ hS] at h
        rw [← h]
        exact Or.inr (nxt0 ⟨v t, hS⟩ _).2.2
  have hlast : ∀ t, c t = Fin.last nSig → WinPath A B (v (t + 1)) := by
    intro t hct
    rcases hInv t with hA | hS
    · have hor := (hnxt_attr (v t) ((resetMem M).run c t) hA).2
      rw [hcA t, hvA t] at hor
      rcases hor with ⟨_, hW⟩ | ⟨hne, _⟩
      · exact hW
      · exact absurd hct hne
    · have h := hcA t
      rw [hnxt_safe (v t) _ hS] at h
      rw [← h] at hct
      exact absurd hct (Fin.castSucc_ne_last _)
  have hfut : ∀ n t, Attr A B (v t) → attrRank A B (v t) = n →
      ∃ t' ≥ t, c t' = Fin.last nSig := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro t hA hr
      have hor := (hnxt_attr (v t) ((resetMem M).run c t) hA).2
      rw [hcA t, hvA t] at hor
      rcases hor with ⟨hc, _⟩ | ⟨_, hA', hlt⟩
      · exact ⟨t, le_rfl, hc⟩
      · obtain ⟨t', ht', hct'⟩ := ih _ (hr ▸ hlt) (t + 1) hA' rfl
        exact ⟨t', Nat.le_of_succ_le ht', hct'⟩
  by_cases hinf : ∀ N, ∃ t ≥ N, c t = Fin.last nSig
  · exact resetAut_accepts_of_inf_last A c hinf
  · have hfin : ∃ N, ∀ t ≥ N, c t ≠ Fin.last nSig := by
      by_contra hcon
      apply hinf
      intro N
      by_contra hN
      exact hcon ⟨N, fun t ht hct => hN ⟨t, ht, hct⟩⟩
    let P : ℕ → Prop := fun N => ∀ t ≥ N, c t ≠ Fin.last nSig
    have hs : ∀ t ≥ @Nat.find P (Classical.decPred P) hfin, c t ≠ Fin.last nSig :=
      @Nat.find_spec P (Classical.decPred P) hfin
    have hfresh : WinPath A B (v (@Nat.find P (Classical.decPred P) hfin)) ∧
        (resetMem M).run c (@Nat.find P (Classical.decPred P) hfin) = M.mInit ∧
        (resetAut A).run c (@Nat.find P (Classical.decPred P) hfin) = A.qInit := by
      rcases Nat.eq_zero_or_pos (@Nat.find P (Classical.decPred P) hfin) with h0 | hpos
      · rw [h0, hv0]
        exact ⟨hZ0, rfl, rfl⟩
      · obtain ⟨s', hs'⟩ : ∃ s', @Nat.find P (Classical.decPred P) hfin = s' + 1 :=
          ⟨@Nat.find P (Classical.decPred P) hfin - 1, by omega⟩
        have hnot : ¬ P s' := @Nat.find_min P (Classical.decPred P) hfin s' (by omega)
        have hcs' : c s' = Fin.last nSig := by
          by_contra hne
          apply hnot
          intro t ht
          rcases Nat.eq_or_lt_of_le ht with rfl | hlt
          · exact hne
          · exact hs t (by omega)
        rw [hs']
        refine ⟨hlast s' hcs', ?_, ?_⟩
        · show (resetMem M).upd _ (c s') = M.mInit
          rw [hcs', resetMem_upd_last]
        · show (resetAut A).step _ (c s') = A.qInit
          rw [hcs', resetAut_step_last]
    generalize @Nat.find P (Classical.decPred P) hfin = s at hs hfresh
    obtain ⟨hZs, hmem_s, hq_s⟩ := hfresh
    have hnoA : ∀ t ≥ s, ¬ Attr A B (v t) := by
      intro t ht hA
      obtain ⟨t', ht', hct'⟩ := hfut _ t hA rfl
      exact hs t' (le_trans ht ht') hct'
    have hsafe : ∀ j, Safe A B (v (s + j)) :=
      fun j => (hInv (s + j)).resolve_left (hnoA _ (Nat.le_add_right s j))
    have hstep : ∀ j, c (s + j) =
          (nxt0 ⟨v (s + j), hsafe j⟩ ((resetMem M).run c (s + j))).1.castSucc ∧
        v (s + j + 1) = (nxt0 ⟨v (s + j), hsafe j⟩ ((resetMem M).run c (s + j))).2.1 := by
      intro j
      have h1 := hcA (s + j)
      have h2 := hvA (s + j)
      rw [hnxt_safe (v (s + j)) _ (hsafe j)] at h1 h2
      exact ⟨h1.symm, h2.symm⟩
    have hmem : ∀ j, (resetMem M).run c (s + j) =
        M.run (fun j => (nxt0 ⟨v (s + j), hsafe j⟩ ((resetMem M).run c (s + j))).1) j :=
      resetMem_run_suffix M c s _ hmem_s (fun j => (hstep j).1)
    obtain ⟨p, a, hp0, hp, hacc⟩ := winPath_not_attr A B (v s) hZs (hnoA s le_rfl)
    have hwinc' : A.Accepts
        (fun j => (nxt0 ⟨v (s + j), hsafe j⟩ ((resetMem M).run c (s + j))).1) := by
      refine hwin0 (fun t => ⟨p t, safe_of_path A B p a hp t⟩) a (fun t => (hp t).2) hacc
        (fun j => ⟨v (s + j), hsafe j⟩) _ (Subtype.ext hp0.symm) (fun j => ?_)
      apply Prod.ext
      · show (nxt0 ⟨v (s + j), hsafe j⟩ ((resetMem M).run c (s + j))).1 = _
        rw [← hmem j]
      · apply Subtype.ext
        show v (s + (j + 1)) = _
        rw [← hmem j]
        exact (hstep j).2
    exact (resetAut_accepts_of_suffix A c s _ hq_s (fun j => (hstep j).1)).mpr hwinc'

end Reset

/-! ## 7. Word-labelled one-player arenas and their subdivision -/

section WordArena

variable {nS : ℕ} {Y ι : Type} (src tgt : ι → Y) (word : ι → List (Fin nS))

/-- The subdivision vertex reached after reading `j` letters of the word-edge `e`:
the source for `j = 0`, the target for `j = |word e|`, a fresh interior vertex in between. -/
def subPos (e : ι) (j : ℕ) : Y ⊕ (Σ e : ι, Fin ((word e).length - 1)) :=
  if _h0 : j = 0 then Sum.inl (src e)
  else if h : j < (word e).length then Sum.inr ⟨e, ⟨j - 1, by omega⟩⟩
  else Sum.inl (tgt e)

lemma subPos_zero (e : ι) : subPos src tgt word e 0 = Sum.inl (src e) := by
  simp [subPos]

lemma subPos_length (e : ι) (h : word e ≠ []) :
    subPos src tgt word e (word e).length = Sum.inl (tgt e) := by
  have hpos : (word e).length ≠ 0 := fun h0 => h (List.length_eq_zero_iff.mp h0)
  simp [subPos, hpos]

lemma subPos_inner (e : ι) (j : ℕ) (h0 : j ≠ 0) (h : j < (word e).length) :
    subPos src tgt word e j = Sum.inr ⟨e, ⟨j - 1, by omega⟩⟩ := by
  simp [subPos, h0, h]

/-- Letter-edges of the subdivision. -/
def SubE (x : Y ⊕ (Σ e : ι, Fin ((word e).length - 1))) (a : Fin nS)
    (x' : Y ⊕ (Σ e : ι, Fin ((word e).length - 1))) : Prop :=
  ∃ (e : ι) (j : ℕ), (word e)[j]? = some a ∧ x = subPos src tgt word e j ∧
    x' = subPos src tgt word e (j + 1)

lemma subE_main (y : Y) (a : Fin nS) (x' : Y ⊕ (Σ e : ι, Fin ((word e).length - 1)))
    (h : SubE src tgt word (Sum.inl y) a x') :
    ∃ e, src e = y ∧ (word e)[0]? = some a ∧ x' = subPos src tgt word e 1 := by
  obtain ⟨e, j, ha, hx, hx'⟩ := h
  have hj : j < (word e).length := (List.getElem?_eq_some_iff.mp ha).1
  by_cases h0 : j = 0
  · subst h0
    rw [subPos_zero] at hx
    exact ⟨e, (Sum.inl.inj hx).symm, ha, hx'⟩
  · rw [subPos_inner src tgt word e j h0 hj] at hx
    exact absurd hx Sum.inl_ne_inr

lemma subE_inner (e : ι) (j : ℕ) (h0 : j ≠ 0) (hj : j < (word e).length) (a : Fin nS)
    (x' : Y ⊕ (Σ e : ι, Fin ((word e).length - 1)))
    (h : SubE src tgt word (subPos src tgt word e j) a x') :
    (word e)[j]? = some a ∧ x' = subPos src tgt word e (j + 1) := by
  obtain ⟨e', j', ha, hx, hx'⟩ := h
  have hj' : j' < (word e').length := (List.getElem?_eq_some_iff.mp ha).1
  rw [subPos_inner src tgt word e j h0 hj] at hx
  by_cases h0' : j' = 0
  · subst h0'
    rw [subPos_zero] at hx
    exact absurd hx Sum.inr_ne_inl
  · rw [subPos_inner src tgt word e' j' h0' hj'] at hx
    have h2 : (e, j - 1) = (e', j' - 1) :=
      congrArg (fun s : (Σ e : ι, Fin ((word e).length - 1)) => (s.1, s.2.val)) (Sum.inr.inj hx)
    obtain ⟨he, hjj⟩ := Prod.mk.inj h2
    have he' : e' = e := he.symm
    have hjj' : j' = j := by omega
    subst he'
    subst hjj'
    exact ⟨ha, hx'⟩

lemma subE_noDeadEnd (hword : ∀ e, word e ≠ []) (hout : ∀ y, ∃ e, src e = y) :
    ∀ x : Y ⊕ (Σ e : ι, Fin ((word e).length - 1)), ∃ a x', SubE src tgt word x a x' := by
  rintro (y | ⟨e, i⟩)
  · obtain ⟨e, rfl⟩ := hout y
    have hpos : 0 < (word e).length := List.length_pos_iff.mpr (hword e)
    exact ⟨(word e)[0], _, e, 0, List.getElem?_eq_getElem hpos,
      (subPos_zero src tgt word e).symm, rfl⟩
  · have hi : i.val + 1 < (word e).length := by
      have := i.isLt
      omega
    refine ⟨(word e)[i.val + 1], _, e, i.val + 1, List.getElem?_eq_getElem hi, ?_, rfl⟩
    rw [subPos_inner src tgt word e (i.val + 1) (Nat.succ_ne_zero _) hi]
    rfl

/-- The subdivision of an infinite word-path. -/
def subPath (e : ℕ → ι) (t : ℕ) : Y ⊕ (Σ e : ι, Fin ((word e).length - 1)) :=
  subPos src tgt word (e (findBlock (fun i => word (e i)) t))
    (t - cumLen (fun i => word (e i)) (findBlock (fun i => word (e i)) t))

lemma subPath_apply (hword : ∀ e, word e ≠ []) (e : ℕ → ι)
    (hchain : ∀ i, tgt (e i) = src (e (i + 1))) (i j : ℕ) (hj : j ≤ (word (e i)).length) :
    subPath src tgt word e (cumLen (fun i => word (e i)) i + j) =
      subPos src tgt word (e i) j := by
  have hne : ∀ i, (fun i => word (e i)) i ≠ [] := fun i => hword (e i)
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · have hfb : findBlock (fun i => word (e i)) (cumLen (fun i => word (e i)) i + j) = i :=
      findBlock_eq_of_bounds hne (Nat.le_add_right _ _) (by
        show _ < cumLen (fun i => word (e i)) i + (word (e i)).length
        omega)
    unfold subPath
    rw [hfb, Nat.add_sub_cancel_left]
  · have hpos : 0 < (word (e (i + 1))).length := List.length_pos_iff.mpr (hword (e (i + 1)))
    have hfb : findBlock (fun i => word (e i)) (cumLen (fun i => word (e i)) i + j) = i + 1 := by
      apply findBlock_eq_of_bounds hne
      · show cumLen (fun i => word (e i)) i + (word (e i)).length ≤ _
        omega
      · show _ < cumLen (fun i => word (e i)) i + (word (e i)).length +
          (word (e (i + 1))).length
        omega
    have hz : cumLen (fun i => word (e i)) i + j - cumLen (fun i => word (e i)) (i + 1) = 0 := by
      show cumLen (fun i => word (e i)) i + j -
        (cumLen (fun i => word (e i)) i + (word (e i)).length) = 0
      omega
    unfold subPath
    rw [hfb, hz, subPos_zero, heq, subPos_length src tgt word (e i) (hword (e i)), hchain i]

lemma subPath_edge (hword : ∀ e, word e ≠ []) (e : ℕ → ι)
    (hchain : ∀ i, tgt (e i) = src (e (i + 1))) (t : ℕ) :
    SubE src tgt word (subPath src tgt word e t)
      (concatStream (fun i => word (e i)) (fun i => hword (e i)) t)
      (subPath src tgt word e (t + 1)) := by
  obtain ⟨i, j, hj, rfl⟩ :=
    exists_cumLen_decomp (fun i => word (e i)) (fun i => hword (e i)) t
  refine ⟨e i, j, ?_, subPath_apply src tgt word hword e hchain i j (le_of_lt hj), ?_⟩
  · rw [concatStream_apply (fun i => word (e i)) (fun i => hword (e i)) i j hj]
    exact List.getElem?_eq_getElem hj
  · rw [Nat.add_assoc]
    exact subPath_apply src tgt word hword e hchain i (j + 1) hj

/-- **Word-arena lemma.** A memory structure that suffices on all finite one-player arenas
also plays optimally on finite one-player graphs whose edges carry nonempty finite words. -/
theorem suffices_wordArena {k : ℕ} (M' : ChromaticMem k nS) (W' : (ℕ → Fin nS) → Prop)
    (hSuff : ∀ nV (G : FinArena nV nS), (∀ v, G.isEve v = true) → M'.SufficesOn G W')
    [Finite Y] [Finite ι] (hword : ∀ e, word e ≠ []) (hout : ∀ y, ∃ e, src e = y) :
    ∃ choice : Y → Fin k → ι, (∀ y m, src (choice y m) = y) ∧
      ∀ (e : ℕ → ι), (∀ i, tgt (e i) = src (e (i + 1))) →
        W' (concatStream (fun i => word (e i)) (fun i => hword (e i))) →
        ∀ (e' : ℕ → ι), src (e' 0) = src (e 0) → (∀ i, tgt (e' i) = src (e' (i + 1))) →
          (∀ i, e' i = choice (src (e' i)) (memSeq M' (fun i => word (e' i)) i)) →
          W' (concatStream (fun i => word (e' i)) (fun i => hword (e' i))) := by
  classical
  obtain ⟨nxt, hval, hwin⟩ := suffices_typed M' W' hSuff (SubE src tgt word)
    (subE_noDeadEnd src tgt word hword hout)
  have hmain : ∀ (y : Y) (m : Fin k), ∃ e, src e = y ∧
      (word e)[0]? = some (nxt (Sum.inl y) m).1 ∧
      (nxt (Sum.inl y) m).2 = subPos src tgt word e 1 :=
    fun y m => subE_main src tgt word y _ _ (hval (Sum.inl y) m)
  choose choice hsrc hletter htarget using hmain
  refine ⟨choice, hsrc, ?_⟩
  intro e hchain hW e' hstart hchain' hcons
  have hne' : ∀ i, (fun i => word (e' i)) i ≠ [] := fun i => hword (e' i)
  have h1 : subPath src tgt word e 0 = Sum.inl (src (e 0)) :=
    (subPath_apply src tgt word hword e hchain 0 0 (Nat.zero_le _)).trans
      (subPos_zero src tgt word (e 0))
  have h2 : subPath src tgt word e' 0 = Sum.inl (src (e' 0)) :=
    (subPath_apply src tgt word hword e' hchain' 0 0 (Nat.zero_le _)).trans
      (subPos_zero src tgt word (e' 0))
  refine hwin (subPath src tgt word e) _ (subPath_edge src tgt word hword e hchain) hW
    (subPath src tgt word e') _ (by rw [h1, h2, hstart]) ?_
  intro t
  obtain ⟨i, j, hj, rfl⟩ := exists_cumLen_decomp (fun i => word (e' i)) hne' t
  have hv := subPath_apply src tgt word hword e' hchain' i j (le_of_lt hj)
  have hv1 : subPath src tgt word e' (cumLen (fun i => word (e' i)) i + j + 1) =
      subPos src tgt word (e' i) (j + 1) := by
    rw [Nat.add_assoc]
    exact subPath_apply src tgt word hword e' hchain' i (j + 1) hj
  have hc := concatStream_apply (fun i => word (e' i)) hne' i j hj
  rw [hv, hv1, hc]
  by_cases h0 : j = 0
  · subst h0
    rw [subPos_zero]
    have hm : M'.run (concatStream (fun i => word (e' i)) hne')
        (cumLen (fun i => word (e' i)) i + 0) = memSeq M' (fun i => word (e' i)) i :=
      run_concatStream_cumLen M' _ hne' i
    rw [hm]
    have hl := hletter (src (e' i)) (memSeq M' (fun i => word (e' i)) i)
    have ht := htarget (src (e' i)) (memSeq M' (fun i => word (e' i)) i)
    rw [← hcons i] at hl ht
    rw [List.getElem?_eq_getElem hj] at hl
    exact Prod.ext (Option.some.inj hl) ht.symm
  · have hE := hval (subPos src tgt word (e' i) j)
      (M'.run (concatStream (fun i => word (e' i)) hne') (cumLen (fun i => word (e' i)) i + j))
    obtain ⟨hl, ht⟩ := subE_inner src tgt word (e' i) j h0 hj _ _ hE
    rw [List.getElem?_eq_getElem hj] at hl
    exact Prod.ext (Option.some.inj hl) ht.symm

end WordArena

/-! ## 8. Small stream lemmas -/

lemma acceptsFrom_succ {nQ nSig d : ℕ} (A : DetParityAut nQ nSig d) (q : Fin nQ)
    (c : ℕ → Fin nSig) :
    A.AcceptsFrom q c ↔ A.AcceptsFrom (A.step q (c 0)) (fun t => c (t + 1)) := by
  have hc : prependList [c 0] (fun t => c (t + 1)) = c := by
    funext k
    cases k with
    | zero => simp [prependList]
    | succ s => simp [prependList]
  have h := A.acceptsFrom_prependList q [c 0] (fun t => c (t + 1))
  rw [hc] at h
  exact h

lemma cumLen_map {α β : Type*} (f : α → β) (γ : ℕ → List α) :
    ∀ i, cumLen (fun i => (γ i).map f) i = cumLen γ i
  | 0 => rfl
  | i + 1 => by
    show cumLen (fun i => (γ i).map f) i + ((γ i).map f).length = cumLen γ i + (γ i).length
    rw [cumLen_map f γ i, List.length_map]

lemma concatStream_map {α β : Type*} (f : α → β) (γ : ℕ → List α) (hne : ∀ i, γ i ≠ [])
    (hne' : ∀ i, (γ i).map f ≠ []) :
    concatStream (fun i => (γ i).map f) hne' = fun t => f (concatStream γ hne t) := by
  symm
  apply concatStream_unique
  intro i j hj
  have hj' : j < (γ i).length := by simpa using hj
  show f (concatStream γ hne (cumLen (fun i => (γ i).map f) i + j)) = ((γ i).map f)[j]
  rw [cumLen_map f γ i, concatStream_apply γ hne i j hj', List.getElem_map]

/-! ## 9. The cycle alphabet of one memory state -/

section Alphabet

variable {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig) (m : Fin k)

/-- Profile of a word over the reset alphabet: end state and minimal priority from every state. -/
def profile (u : List (Fin (nSig + 1))) : Fin nQ → Fin nQ × Fin (d + 3) :=
  fun q => ((resetAut A).stepList q u,
    ⟨minPrio (resetAut A) q u, Nat.lt_succ_of_le (minPrio_le (resetAut A) u q)⟩)

/-- Profiles of nonempty words that are cycles on the memory state `m`. -/
abbrev CycIdx : Type :=
  {p : Fin nQ → Fin nQ × Fin (d + 3) //
    ∃ u : List (Fin (nSig + 1)), u ≠ [] ∧ (resetMem M).updList m u = m ∧ profile A u = p}

/-- Acceptance sets of ultimately periodic words over the reset alphabet. -/
abbrev TermIdx : Type :=
  {S : Fin nQ → Bool // ∃ (u v : List (Fin (nSig + 1))) (hv : v ≠ []), ∀ q, S q = true ↔
    (resetAut A).AcceptsFrom q (concatStream (lassoBlocks u v) (lassoBlocks_ne u v hv))}

/-- A representative cycle of a cycle profile. -/
noncomputable def cycRep (p : CycIdx A M m) : List (Fin (nSig + 1)) := p.2.choose

lemma cycRep_ne (p : CycIdx A M m) : cycRep A M m p ≠ [] := p.2.choose_spec.1

lemma cycRep_cyc (p : CycIdx A M m) : (resetMem M).updList m (cycRep A M m p) = m :=
  p.2.choose_spec.2.1

lemma cycRep_profile (p : CycIdx A M m) : profile A (cycRep A M m p) = p.1 :=
  p.2.choose_spec.2.2

/-- Stem of the representative lasso of a terminal letter. -/
noncomputable def lasU (S : TermIdx A) : List (Fin (nSig + 1)) := S.2.choose

/-- Period of the representative lasso of a terminal letter. -/
noncomputable def lasV (S : TermIdx A) : List (Fin (nSig + 1)) := S.2.choose_spec.choose

lemma lasV_ne (S : TermIdx A) : lasV A S ≠ [] := S.2.choose_spec.choose_spec.choose

lemma las_spec (S : TermIdx A) (q : Fin nQ) : S.1 q = true ↔
    (resetAut A).AcceptsFrom q (concatStream (lassoBlocks (lasU A S) (lasV A S))
      (lassoBlocks_ne (lasU A S) (lasV A S) (lasV_ne A S))) :=
  S.2.choose_spec.choose_spec.choose_spec q

/-- The word spelled by a letter: its cycle representative, or the stem of its lasso. -/
noncomputable def lamWord (x : CycIdx A M m ⊕ TermIdx A) : List (Fin (nSig + 1)) :=
  Sum.elim (fun p => cycRep A M m p) (fun S => lasU A S ++ lasV A S) x

lemma lamWord_ne (x : CycIdx A M m ⊕ TermIdx A) : lamWord A M m x ≠ [] := by
  rcases x with p | S
  · exact cycRep_ne A M m p
  · exact List.append_ne_nil_of_right_ne_nil _ (lasV_ne A S)

variable {nL : ℕ} (dec : Fin nL → CycIdx A M m ⊕ TermIdx A)

/-- The automaton of the cycle objective `V_m^{q*}`: states of `A`, plus an accepting sink
`Fin.natAdd nQ 0` and a rejecting sink `Fin.natAdd nQ 1`. -/
def vmAut (qStar : Fin nQ) : DetParityAut (nQ + 2) nL (d + 3) where
  qInit := Fin.castAdd 2 qStar
  step s ℓ := Fin.addCases (motive := fun _ => Fin (nQ + 2))
    (fun q => Sum.elim (fun p : CycIdx A M m => Fin.castAdd 2 (p.1 q).1)
      (fun S : TermIdx A => Fin.natAdd nQ (if S.1 q = true then 0 else 1)) (dec ℓ))
    (fun b => Fin.natAdd nQ b) s
  prio s ℓ := Fin.addCases (motive := fun _ => Fin (d + 3))
    (fun q => Sum.elim (fun p : CycIdx A M m => (p.1 q).2)
      (fun _ : TermIdx A => ⟨0, Nat.succ_pos _⟩) (dec ℓ))
    (fun b => ⟨b.val, Nat.lt_of_lt_of_le b.isLt (Nat.le_add_left 2 (d + 1))⟩) s

lemma vmAut_step_cyc (qStar q : Fin nQ) (ℓ : Fin nL) (p : CycIdx A M m)
    (h : dec ℓ = Sum.inl p) :
    (vmAut A M m dec qStar).step (Fin.castAdd 2 q) ℓ = Fin.castAdd 2 (p.1 q).1 := by
  simp [vmAut, h]

lemma vmAut_step_term (qStar q : Fin nQ) (ℓ : Fin nL) (S : TermIdx A)
    (h : dec ℓ = Sum.inr S) :
    (vmAut A M m dec qStar).step (Fin.castAdd 2 q) ℓ =
      Fin.natAdd nQ (if S.1 q = true then 0 else 1) := by
  simp [vmAut, h]

lemma vmAut_step_sink (qStar : Fin nQ) (b : Fin 2) (ℓ : Fin nL) :
    (vmAut A M m dec qStar).step (Fin.natAdd nQ b) ℓ = Fin.natAdd nQ b := by
  simp [vmAut]

lemma vmAut_prio_cyc (qStar q : Fin nQ) (ℓ : Fin nL) (p : CycIdx A M m)
    (h : dec ℓ = Sum.inl p) :
    (vmAut A M m dec qStar).prio (Fin.castAdd 2 q) ℓ = (p.1 q).2 := by
  simp [vmAut, h]

lemma vmAut_prio_sink (qStar : Fin nQ) (b : Fin 2) (ℓ : Fin nL) :
    ((vmAut A M m dec qStar).prio (Fin.natAdd nQ b) ℓ).val = b.val := by
  simp [vmAut]

lemma vmAut_acceptsFrom_sink (qStar : Fin nQ) (b : Fin 2) (y : ℕ → Fin nL) :
    (vmAut A M m dec qStar).AcceptsFrom (Fin.natAdd nQ b) y ↔ b = 0 := by
  have hrun : ∀ t, runFrom (vmAut A M m dec qStar) (Fin.natAdd nQ b) y t = Fin.natAdd nQ b := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [runFrom_succ, ih, vmAut_step_sink]
  have hstream : ∀ t, ((vmAut A M m dec qStar).prio
      (runFrom (vmAut A M m dec qStar) (Fin.natAdd nQ b) y t) (y t)).val = b.val := by
    intro t
    rw [hrun t, vmAut_prio_sink]
  rw [acceptsFrom_iff, parityAcc_iff_even_of_liminf (x := b.val)
    (fun N => ⟨N, le_rfl, hstream N⟩) ⟨0, fun t _ => le_of_eq (hstream t).symm⟩]
  fin_cases b <;> simp

/-- An infinite sequence of cycle letters simulates the concatenation of words with the
same profiles. -/
lemma vmAut_sim_cyc (qStar q : Fin nQ) (y : ℕ → Fin nL) (Γ : ℕ → List (Fin (nSig + 1)))
    (hne : ∀ i, Γ i ≠ [])
    (h : ∀ i, ∃ p : CycIdx A M m, dec (y i) = Sum.inl p ∧ p.1 = profile A (Γ i)) :
    (vmAut A M m dec qStar).AcceptsFrom (Fin.castAdd 2 q) y ↔
      (resetAut A).AcceptsFrom q (concatStream Γ hne) := by
  have hrun : ∀ i, runFrom (vmAut A M m dec qStar) (Fin.castAdd 2 q) y i =
      Fin.castAdd 2 (blockRun (resetAut A) q Γ i) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨p, hp, hpf⟩ := h i
      rw [runFrom_succ, ih, vmAut_step_cyc A M m dec qStar _ _ p hp, hpf]
      rfl
  rw [acceptsFrom_iff, acceptsFrom_concatStream (resetAut A)]
  apply parityAcc_congr
  intro i
  obtain ⟨p, hp, hpf⟩ := h i
  show ((vmAut A M m dec qStar).prio
    (runFrom (vmAut A M m dec qStar) (Fin.castAdd 2 q) y i) (y i)).val = _
  rw [hrun i, vmAut_prio_cyc A M m dec qStar _ _ p hp, hpf]
  rfl

/-- Finitely many cycle letters followed by a terminal letter. -/
lemma vmAut_sim_term (qStar : Fin nQ) (S : TermIdx A) :
    ∀ (n : ℕ) (q : Fin nQ) (y : ℕ → Fin nL) (Γ : ℕ → List (Fin (nSig + 1))),
      (∀ i, i < n → ∃ p : CycIdx A M m, dec (y i) = Sum.inl p ∧ p.1 = profile A (Γ i)) →
      dec (y n) = Sum.inr S →
      ((vmAut A M m dec qStar).AcceptsFrom (Fin.castAdd 2 q) y ↔
        S.1 (blockRun (resetAut A) q Γ n) = true)
  | 0, q, y, Γ, _, hS => by
    rw [acceptsFrom_succ, vmAut_step_term A M m dec qStar q (y 0) S hS,
      vmAut_acceptsFrom_sink]
    show (if S.1 q = true then (0 : Fin 2) else 1) = 0 ↔ S.1 q = true
    by_cases hq : S.1 q = true <;> simp [hq]
  | n + 1, q, y, Γ, h, hS => by
    obtain ⟨p, hp, hpf⟩ := h 0 (Nat.succ_pos n)
    rw [acceptsFrom_succ, vmAut_step_cyc A M m dec qStar q (y 0) p hp, hpf,
      blockRun_shift]
    exact vmAut_sim_term qStar S n _ (fun t => y (t + 1)) (fun i => Γ (i + 1))
      (fun i hi => h (i + 1) (Nat.succ_lt_succ hi)) hS

/-- Finitely many cycles of the original alphabet followed by a terminal letter. -/
lemma vmAut_finCycles (qStar : Fin nQ) (S : TermIdx A) (w : ℕ → Fin nSig)
    (hS : ∀ q, S.1 q = true ↔ A.AcceptsFrom q w) :
    ∀ (n : ℕ) (q : Fin nQ) (γ : Fin n → List (Fin nSig)) (y : ℕ → Fin nL),
      (∀ i : Fin n, ∃ p : CycIdx A M m, dec (y i) = Sum.inl p ∧
        p.1 = profile A ((γ i).map Fin.castSucc)) →
      dec (y n) = Sum.inr S →
      ((vmAut A M m dec qStar).AcceptsFrom (Fin.castAdd 2 q) y ↔
        A.AcceptsFrom q (prependList (List.ofFn γ).flatten w))
  | 0, q, γ, y, _, hyS => by
    rw [acceptsFrom_succ, vmAut_step_term A M m dec qStar q (y 0) S hyS,
      vmAut_acceptsFrom_sink]
    have hnil : (List.ofFn γ).flatten = [] := by simp
    rw [hnil, prependList_nil, ← hS q]
    by_cases hq : S.1 q = true <;> simp [hq]
  | n + 1, q, γ, y, h, hyS => by
    obtain ⟨p, hp, hpf⟩ := h 0
    have hstep : (p.1 q).1 = A.stepList q (γ 0) := by
      rw [hpf]
      exact resetAut_stepList_map A (γ 0) q
    rw [acceptsFrom_succ, vmAut_step_cyc A M m dec qStar q (y 0) p hp, hstep,
      List.ofFn_succ, List.flatten_cons, prependList_append, A.acceptsFrom_prependList]
    exact vmAut_finCycles qStar S w hS n _ (fun i => γ i.succ) (fun t => y (t + 1))
      (fun i => h i.succ) hyS

end Alphabet

/-! ## 10. Lemma 3: the cycle objective is positional on finite one-player arenas -/

section Expansion

variable {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig) (m : Fin k)
variable {nL : ℕ} (dec : Fin nL → CycIdx A M m ⊕ TermIdx A)
variable {nV : ℕ} (B : FinArena nV nL) (uStar : List (Fin nSig))

/-- Main vertices of the word-arena: vertices of `B`, start vertices, lasso vertices. -/
abbrev ExpV (A : DetParityAut nQ nSig d) (nV : ℕ) : Type := Fin nV ⊕ (Fin nV ⊕ TermIdx A)

/-- Word-edges of the word-arena: edges of `B`, start edges, lasso loops. -/
abbrev ExpI : Type :=
  {t : Fin nV × Fin nL × Fin nV // t ∈ B.edges} ⊕ (Fin nV ⊕ TermIdx A)

def expSrc : ExpI A B → ExpV A nV
  | Sum.inl t => Sum.inl t.1.1
  | Sum.inr x => Sum.inr x

def expTgt : ExpI A B → ExpV A nV
  | Sum.inl t => Sum.elim (fun _ : CycIdx A M m => Sum.inl t.1.2.2)
      (fun S : TermIdx A => Sum.inr (Sum.inr S)) (dec t.1.2.1)
  | Sum.inr (Sum.inl b) => Sum.inl b
  | Sum.inr (Sum.inr S) => Sum.inr (Sum.inr S)

noncomputable def expWord : ExpI A B → List (Fin (nSig + 1))
  | Sum.inl t => lamWord A M m (dec t.1.2.1)
  | Sum.inr (Sum.inl _) => Fin.last nSig :: uStar.map Fin.castSucc
  | Sum.inr (Sum.inr S) => lasV A S

lemma expWord_ne (e : ExpI A B) : expWord A M m dec B uStar e ≠ [] := by
  rcases e with t | b | S
  · exact lamWord_ne A M m _
  · exact List.cons_ne_nil _ _
  · exact lasV_ne A S

/-- `some S` once a terminal letter (the first one being `S`) has been read. -/
def expState (c : ℕ → Fin nL) : ℕ → Option (TermIdx A)
  | 0 => none
  | i + 1 => match expState c i with
    | some S => some S
    | none => Sum.elim (fun _ : CycIdx A M m => none) (fun S : TermIdx A => some S) (dec (c i))

lemma expState_succ_cyc (c : ℕ → Fin nL) (i : ℕ) (h : expState A M m dec c i = none)
    (p : CycIdx A M m) (hp : dec (c i) = Sum.inl p) : expState A M m dec c (i + 1) = none := by
  simp [expState, h, hp]

lemma expState_succ_term (c : ℕ → Fin nL) (i : ℕ) (h : expState A M m dec c i = none)
    (S : TermIdx A) (hS : dec (c i) = Sum.inr S) : expState A M m dec c (i + 1) = some S := by
  simp [expState, h, hS]

lemma expState_succ_some (c : ℕ → Fin nL) (i : ℕ) (S : TermIdx A)
    (h : expState A M m dec c i = some S) : expState A M m dec c (i + 1) = some S := by
  simp [expState, h]

lemma expState_all_none (c : ℕ → Fin nL) (h : ∀ i, ∃ p : CycIdx A M m, dec (c i) = Sum.inl p) :
    ∀ i, expState A M m dec c i = none
  | 0 => rfl
  | i + 1 => by
    obtain ⟨p, hp⟩ := h i
    exact expState_succ_cyc A M m dec c i (expState_all_none c h i) p hp

lemma expState_first_term (c : ℕ → Fin nL) (n : ℕ) (S : TermIdx A)
    (h : ∀ i, i < n → ∃ p : CycIdx A M m, dec (c i) = Sum.inl p) (hS : dec (c n) = Sum.inr S) :
    (∀ i, i ≤ n → expState A M m dec c i = none) ∧
      (∀ i, n < i → expState A M m dec c i = some S) := by
  have h1 : ∀ i, i ≤ n → expState A M m dec c i = none := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      obtain ⟨p, hp⟩ := h i (Nat.lt_of_succ_le hi)
      exact expState_succ_cyc A M m dec c i (ih (Nat.le_of_succ_le hi)) p hp
  refine ⟨h1, ?_⟩
  intro i hi
  induction i with
  | zero => exact absurd hi (Nat.not_lt_zero n)
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact expState_succ_some A M m dec c i S (ih hlt)
    · subst heq
      exact expState_succ_term A M m dec c n (h1 n le_rfl) S hS

lemma cyc_or_first_term (c : ℕ → Fin nL) :
    (∀ i, ∃ p : CycIdx A M m, dec (c i) = Sum.inl p) ∨
      ∃ (n : ℕ) (S : TermIdx A), (∀ i, i < n → ∃ p : CycIdx A M m, dec (c i) = Sum.inl p) ∧
        dec (c n) = Sum.inr S := by
  classical
  by_cases hex : ∃ n, ∃ S : TermIdx A, dec (c n) = Sum.inr S
  · right
    let P : ℕ → Prop := fun n => ∃ S : TermIdx A, dec (c n) = Sum.inr S
    obtain ⟨S, hS⟩ := @Nat.find_spec P (Classical.decPred P) hex
    refine ⟨@Nat.find P (Classical.decPred P) hex, S, fun i hi => ?_, hS⟩
    have hnot : ¬ P i := @Nat.find_min P (Classical.decPred P) hex i hi
    rcases hd : dec (c i) with p | S'
    · exact ⟨p, rfl⟩
    · exact absurd ⟨S', hd⟩ hnot
  · left
    intro i
    rcases hd : dec (c i) with p | S'
    · exact ⟨p, rfl⟩
    · exact absurd ⟨i, S', hd⟩ hex

/-- The word-path of the word-arena that expands a path of `B`. -/
def expPath (v : ℕ → Fin nV) (c : ℕ → Fin nL)
    (hedge : ∀ t, (v t, c t, v (t + 1)) ∈ B.edges) : ℕ → ExpI A B
  | 0 => Sum.inr (Sum.inl (v 0))
  | i + 1 => match expState A M m dec c i with
    | none => Sum.inl ⟨(v i, c i, v (i + 1)), hedge i⟩
    | some S => Sum.inr (Sum.inr S)

lemma expPath_succ_none (v : ℕ → Fin nV) (c : ℕ → Fin nL)
    (hedge : ∀ t, (v t, c t, v (t + 1)) ∈ B.edges) (i : ℕ)
    (h : expState A M m dec c i = none) :
    expPath A M m dec B v c hedge (i + 1) = Sum.inl ⟨(v i, c i, v (i + 1)), hedge i⟩ := by
  simp [expPath, h]

lemma expPath_succ_some (v : ℕ → Fin nV) (c : ℕ → Fin nL)
    (hedge : ∀ t, (v t, c t, v (t + 1)) ∈ B.edges) (i : ℕ) (S : TermIdx A)
    (h : expState A M m dec c i = some S) :
    expPath A M m dec B v c hedge (i + 1) = Sum.inr (Sum.inr S) := by
  simp [expPath, h]

lemma expPath_chain (v : ℕ → Fin nV) (c : ℕ → Fin nL)
    (hedge : ∀ t, (v t, c t, v (t + 1)) ∈ B.edges) (i : ℕ) :
    expTgt A M m dec B (expPath A M m dec B v c hedge i) =
      expSrc A B (expPath A M m dec B v c hedge (i + 1)) := by
  cases i with
  | zero =>
    rw [expPath_succ_none A M m dec B v c hedge 0 rfl]
    rfl
  | succ j =>
    rcases hst : expState A M m dec c j with _ | S
    · rw [expPath_succ_none A M m dec B v c hedge j hst]
      rcases hd : dec (c j) with p | S
      · rw [expPath_succ_none A M m dec B v c hedge (j + 1)
          (expState_succ_cyc A M m dec c j hst p hd)]
        simp [expTgt, expSrc, hd]
      · rw [expPath_succ_some A M m dec B v c hedge (j + 1) S
          (expState_succ_term A M m dec c j hst S hd)]
        simp [expTgt, expSrc, hd]
    · rw [expPath_succ_some A M m dec B v c hedge j S hst,
        expPath_succ_some A M m dec B v c hedge (j + 1) S
          (expState_succ_some A M m dec c j S hst)]
      rfl

/-- While no terminal letter has been read, the memory is `m` at every vertex of `B`. -/
lemma expPath_memSeq (hum : M.updList M.mInit uStar = m) (v : ℕ → Fin nV) (c : ℕ → Fin nL)
    (hedge : ∀ t, (v t, c t, v (t + 1)) ∈ B.edges) :
    ∀ i, expState A M m dec c i = none →
      memSeq (resetMem M)
        (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge i)) (i + 1) = m
  | 0, _ => by
    show (resetMem M).updList ((resetMem M).upd (resetMem M).mInit (Fin.last nSig))
      (uStar.map Fin.castSucc) = m
    rw [resetMem_upd_last, resetMem_updList_map]
    exact hum
  | i + 1, hst => by
    have hprev : expState A M m dec c i = none ∧ ∃ p : CycIdx A M m, dec (c i) = Sum.inl p := by
      rcases hi : expState A M m dec c i with _ | S
      · rcases hd : dec (c i) with p | S
        · exact ⟨rfl, p, rfl⟩
        · rw [expState_succ_term A M m dec c i hi S hd] at hst
          exact absurd hst (Option.some_ne_none S)
      · rw [expState_succ_some A M m dec c i S hi] at hst
        exact absurd hst (Option.some_ne_none S)
    obtain ⟨hi, p, hp⟩ := hprev
    show (resetMem M).updList (memSeq (resetMem M)
      (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge i)) (i + 1))
      (expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1))) = m
    rw [expPath_memSeq hum v c hedge i hi, expPath_succ_none A M m dec B v c hedge i hi]
    show (resetMem M).updList m (lamWord A M m (dec (c i))) = m
    rw [hp]
    exact cycRep_cyc A M m p

/-- The expansion of a path of `B` is accepted by `resetAut A` iff the path satisfies the
cycle objective. -/
lemma expPath_accepts_iff (qStar : Fin nQ) (huq : A.stepList A.qInit uStar = qStar)
    (v : ℕ → Fin nV) (c : ℕ → Fin nL) (hedge : ∀ t, (v t, c t, v (t + 1)) ∈ B.edges) :
    (resetAut A).Accepts
        (concatStream (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge i))
          (fun _ => expWord_ne A M m dec B uStar _)) ↔
      (vmAut A M m dec qStar).Accepts c := by
  have hq : (resetAut A).stepList (resetAut A).qInit
      (expWord A M m dec B uStar (expPath A M m dec B v c hedge 0)) = qStar := by
    show (resetAut A).stepList ((resetAut A).step A.qInit (Fin.last nSig))
      (uStar.map Fin.castSucc) = qStar
    rw [resetAut_step_last, resetAut_stepList_map]
    exact huq
  have hpeel := acceptsFrom_concatStream_peel (resetAut A) (resetAut A).qInit
    (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge i))
    (fun _ => expWord_ne A M m dec B uStar _)
  rw [hq] at hpeel
  refine Iff.trans hpeel ?_
  show _ ↔ (vmAut A M m dec qStar).AcceptsFrom (Fin.castAdd 2 qStar) c
  rcases cyc_or_first_term A M m dec c with hall | ⟨n, S, hlt, hS⟩
  · have hst := expState_all_none A M m dec c hall
    symm
    apply vmAut_sim_cyc A M m dec qStar qStar c
    intro i
    obtain ⟨p, hp⟩ := hall i
    refine ⟨p, hp, ?_⟩
    show p.1 = profile A (expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1)))
    rw [expPath_succ_none A M m dec B v c hedge i (hst i)]
    show p.1 = profile A (lamWord A M m (dec (c i)))
    rw [hp]
    exact (cycRep_profile A M m p).symm
  · obtain ⟨hnone, hsome⟩ := expState_first_term A M m dec c n S hlt hS
    have h1 := vmAut_sim_term A M m dec qStar S n qStar c
      (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1)))
      (fun i hi => by
        obtain ⟨p, hp⟩ := hlt i hi
        refine ⟨p, hp, ?_⟩
        show p.1 = profile A (expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1)))
        rw [expPath_succ_none A M m dec B v c hedge i (hnone i (le_of_lt hi))]
        show p.1 = profile A (lamWord A M m (dec (c i)))
        rw [hp]
        exact (cycRep_profile A M m p).symm) hS
    have h2 := acceptsFrom_concatStream_drop (resetAut A) qStar
      (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1)))
      (fun _ => expWord_ne A M m dec B uStar _) n
    have h3 : concatStream
        (fun j => expWord A M m dec B uStar (expPath A M m dec B v c hedge (n + j + 1)))
        (fun _ => expWord_ne A M m dec B uStar _) =
        concatStream (lassoBlocks (lasU A S) (lasV A S))
          (lassoBlocks_ne (lasU A S) (lasV A S) (lasV_ne A S)) := by
      apply concatStream_congr
      intro j
      cases j with
      | zero =>
        show expWord A M m dec B uStar (expPath A M m dec B v c hedge (n + 1)) = _
        rw [expPath_succ_none A M m dec B v c hedge n (hnone n le_rfl)]
        show lamWord A M m (dec (c n)) = lasU A S ++ lasV A S
        rw [hS]
        rfl
      | succ j =>
        show expWord A M m dec B uStar (expPath A M m dec B v c hedge (n + (j + 1) + 1)) = _
        rw [expPath_succ_some A M m dec B v c hedge (n + (j + 1)) S
          (hsome (n + (j + 1)) (by omega))]
        rfl
    have h2' : (resetAut A).AcceptsFrom qStar (concatStream
        (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1)))
        (fun _ => expWord_ne A M m dec B uStar _)) ↔
        (resetAut A).AcceptsFrom (blockRun (resetAut A) qStar
          (fun i => expWord A M m dec B uStar (expPath A M m dec B v c hedge (i + 1))) n)
          (concatStream (lassoBlocks (lasU A S) (lasV A S))
            (lassoBlocks_ne (lasU A S) (lasV A S) (lasV_ne A S))) := by
      rw [← h3]
      exact h2
    exact (h2'.trans (las_spec A S _).symm).trans h1.symm

/-- **Lemma 3.** The cycle objective is positional over finite one-player arenas. -/
theorem vm_positional_1P
    (h1P : ∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → M.SufficesOn G A.Accepts)
    (qStar : Fin nQ) (huq : A.stepList A.qInit uStar = qStar)
    (hum : M.updList M.mInit uStar = m) (hEve : ∀ v, B.isEve v = true) :
    (⟨0, fun _ _ => 0⟩ : ChromaticMem 1 nL).SufficesOn B (vmAut A M m dec qStar).Accepts := by
  classical
  have hSuff : ∀ nV' (G : FinArena nV' (nSig + 1)), (∀ v, G.isEve v = true) →
      (resetMem M).SufficesOn G (resetAut A).Accepts :=
    fun nV' G hG => resetMem_sufficesOn A M G h1P hG
  have hout : ∀ y : ExpV A nV, ∃ e : ExpI A B, expSrc A B e = y := by
    rintro (b | x)
    · obtain ⟨c, v', h⟩ := B.noDeadEnd b
      exact ⟨Sum.inl ⟨(b, c, v'), h⟩, rfl⟩
    · exact ⟨Sum.inr x, rfl⟩
  obtain ⟨choice, hsrc, hwinW⟩ := suffices_wordArena (expSrc A B) (expTgt A M m dec B)
    (expWord A M m dec B uStar) (resetMem M) (resetAut A).Accepts hSuff
    (expWord_ne A M m dec B uStar) hout
  have hF1 : ∀ b : Fin nV, ∃ (c : Fin nL) (v' : Fin nV) (h : (b, c, v') ∈ B.edges),
      choice (Sum.inl b) m = Sum.inl ⟨(b, c, v'), h⟩ := by
    intro b
    have hs := hsrc (Sum.inl b) m
    rcases hch : choice (Sum.inl b) m with ⟨⟨b0, c, v'⟩, h⟩ | x
    · rw [hch] at hs
      have hb : b0 = b := Sum.inl.inj hs
      subst hb
      exact ⟨c, v', h, rfl⟩
    · rw [hch] at hs
      exact absurd hs Sum.inr_ne_inl
  have hF3 : ∀ (x : Fin nV ⊕ TermIdx A) (mm : Fin k), choice (Sum.inr x) mm = Sum.inr x := by
    intro x mm
    have hs := hsrc (Sum.inr x) mm
    rcases hch : choice (Sum.inr x) mm with t | x'
    · rw [hch] at hs
      exact absurd hs Sum.inl_ne_inr
    · rw [hch] at hs
      exact congrArg Sum.inr (Sum.inr.inj hs)
  choose cB vB hB hchB using hF1
  refine ⟨fun b _ => (cB b, vB b), fun b _ _ => hB b, ?_⟩
  intro v₀ hwin v c hv0 hedge hcons
  obtain ⟨p, a, hp0, hpedge, hpW⟩ := path_of_eveCanWin B hEve _ v₀ hwin
  have hcv : ∀ t, (c t, v (t + 1)) = (cB (v t), vB (v t)) := fun t => hcons t (hEve _)
  have hW1 := (expPath_accepts_iff A M m dec B uStar qStar huq p a hpedge).mpr hpW
  apply (expPath_accepts_iff A M m dec B uStar qStar huq v c hedge).mp
  refine hwinW (expPath A M m dec B p a hpedge) (expPath_chain A M m dec B p a hpedge) hW1
    (expPath A M m dec B v c hedge) ?_ (expPath_chain A M m dec B v c hedge) ?_
  · show (Sum.inr (Sum.inl (v 0)) : ExpV A nV) = Sum.inr (Sum.inl (p 0))
    rw [hv0, hp0]
  · intro i
    cases i with
    | zero => exact (hF3 (Sum.inl (v 0)) _).symm
    | succ i =>
      rcases hst : expState A M m dec c i with _ | S
      · rw [expPath_memSeq A M m dec B uStar hum v c hedge i hst,
          expPath_succ_none A M m dec B v c hedge i hst]
        show _ = choice (Sum.inl (v i)) m
        rw [hchB (v i)]
        have h1 : c i = cB (v i) := (Prod.mk.inj (hcv i)).1
        have h2 : v (i + 1) = vB (v i) := (Prod.mk.inj (hcv i)).2
        congr 1
        apply Subtype.ext
        show (v i, c i, v (i + 1)) = (v i, cB (v i), vB (v i))
        rw [h1, h2]
      · rw [expPath_succ_some A M m dec B v c hedge i S hst]
        exact (hF3 (Sum.inr S) _).symm

end Expansion

/-! ## 11. Packaging the cycle-alphabet witness -/

section Witness

variable {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig) (m : Fin k)

/-- Size of the cycle alphabet `Λ_m = Δ_m ⊔ T`. -/
noncomputable def lamCard : ℕ := Nat.card (CycIdx A M m ⊕ TermIdx A)

/-- Enumeration of the cycle alphabet. -/
noncomputable def lamEquiv : (CycIdx A M m ⊕ TermIdx A) ≃ Fin (lamCard A M m) :=
  Finite.equivFin (CycIdx A M m ⊕ TermIdx A)

/-- The letter of a nonempty cycle on `m` over the reset alphabet. -/
noncomputable def cycLetter (u : List (Fin (nSig + 1))) (hne : u ≠ [])
    (hcyc : (resetMem M).updList m u = m) : Fin (lamCard A M m) :=
  lamEquiv A M m (Sum.inl ⟨profile A u, u, hne, hcyc, rfl⟩)

lemma dec_cycLetter (u : List (Fin (nSig + 1))) (hne : u ≠ [])
    (hcyc : (resetMem M).updList m u = m) :
    (lamEquiv A M m).symm (cycLetter A M m u hne hcyc) =
      Sum.inl ⟨profile A u, u, hne, hcyc, rfl⟩ :=
  Equiv.symm_apply_apply _ _

/-- The acceptance set of a stream over the original alphabet, as a terminal index. -/
noncomputable def infIdx (w : ℕ → Fin nSig) : TermIdx A :=
  ⟨fun q => @decide ((resetAut A).AcceptsFrom q (fun t => (w t).castSucc))
      (Classical.propDecidable _), by
    obtain ⟨u, v, hv, h⟩ := exists_lasso (resetAut A) (fun t => (w t).castSucc)
    exact ⟨u, v, hv, fun q => by
      rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
      exact (h q).symm⟩⟩

lemma infIdx_spec (w : ℕ → Fin nSig) (q : Fin nQ) :
    (infIdx A w).1 q = true ↔ A.AcceptsFrom q w := by
  show @decide ((resetAut A).AcceptsFrom q (fun t => (w t).castSucc))
    (Classical.propDecidable _) = true ↔ _
  rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
  exact resetAut_acceptsFrom_lift A q w

/-- The terminal letter of a stream over the original alphabet. -/
noncomputable def infLetter (w : ℕ → Fin nSig) : Fin (lamCard A M m) :=
  lamEquiv A M m (Sum.inr (infIdx A w))

/-- The letter of a nonempty cycle on `m` over the original alphabet. -/
noncomputable def encCycleL (u : List (Fin nSig)) (hne : u ≠ []) (hcyc : M.updList m u = m) :
    Fin (lamCard A M m) :=
  cycLetter A M m (u.map Fin.castSucc) (fun h => hne (List.map_eq_nil_iff.mp h))
    ((resetMem_updList_map M u m).trans hcyc)

lemma reset_cycle (q : Fin nQ) (hq : ReachablePair A M q m) :
    (resetMem M).updList m (Fin.last nSig :: hq.choose.map Fin.castSucc) = m := by
  show (resetMem M).updList ((resetMem M).upd m (Fin.last nSig))
    (hq.choose.map Fin.castSucc) = m
  rw [resetMem_upd_last, resetMem_updList_map]
  exact hq.choose_spec.2

/-- The reset letter `r_q = pf(# u_{q,m})`. -/
noncomputable def encResetL (q : Fin nQ) (hq : ReachablePair A M q m) : Fin (lamCard A M m) :=
  cycLetter A M m (Fin.last nSig :: hq.choose.map Fin.castSucc) (List.cons_ne_nil _ _)
    (reset_cycle A M m q hq)

/-- Reading the reset letter `r_q` moves every state of `A` to `q`. -/
lemma vmAut_step_reset (qStar q' q : Fin nQ) (hq : ReachablePair A M q m) :
    (vmAut A M m (lamEquiv A M m).symm qStar).step (Fin.castAdd 2 q') (encResetL A M m q hq) =
      Fin.castAdd 2 q := by
  have h := vmAut_step_cyc A M m (lamEquiv A M m).symm qStar q' (encResetL A M m q hq) _
    (dec_cycLetter A M m _ _ _)
  rw [h]
  show Fin.castAdd 2 ((resetAut A).stepList ((resetAut A).step q' (Fin.last nSig))
    (hq.choose.map Fin.castSucc)) = Fin.castAdd 2 q
  rw [resetAut_step_last, resetAut_stepList_map, hq.choose_spec.1]

lemma witness_infCycles (qStar q : Fin nQ) (hq : ReachablePair A M q m)
    (γ : ℕ → List (Fin nSig)) (hne : ∀ i, γ i ≠ []) (hcyc : ∀ i, M.updList m (γ i) = m)
    (y : ℕ → Fin (lamCard A M m)) (h0 : y 0 = encResetL A M m q hq)
    (hy : ∀ i, y (i + 1) = encCycleL A M m (γ i) (hne i) (hcyc i)) :
    (vmAut A M m (lamEquiv A M m).symm qStar).Accepts y ↔
      A.AcceptsFrom q (concatStream γ hne) := by
  have hne' : ∀ i, (γ i).map Fin.castSucc ≠ [] :=
    fun i h => hne i (List.map_eq_nil_iff.mp h)
  show (vmAut A M m (lamEquiv A M m).symm qStar).AcceptsFrom (Fin.castAdd 2 qStar) y ↔ _
  rw [acceptsFrom_succ, h0, vmAut_step_reset,
    vmAut_sim_cyc A M m (lamEquiv A M m).symm qStar q (fun t => y (t + 1))
      (fun i => (γ i).map Fin.castSucc) hne' (fun i => ⟨_, by
        show (lamEquiv A M m).symm (y (i + 1)) = _
        rw [hy i]
        exact dec_cycLetter A M m _ _ _, rfl⟩),
    concatStream_map Fin.castSucc γ hne hne']
  exact resetAut_acceptsFrom_lift A q (concatStream γ hne)

lemma witness_finCycles (qStar q : Fin nQ) (hq : ReachablePair A M q m) (n : ℕ)
    (γ : Fin n → List (Fin nSig)) (hne : ∀ i, γ i ≠ []) (hcyc : ∀ i, M.updList m (γ i) = m)
    (w : ℕ → Fin nSig) (y : ℕ → Fin (lamCard A M m)) (h0 : y 0 = encResetL A M m q hq)
    (hy : ∀ i : Fin n, y (i.val + 1) = encCycleL A M m (γ i) (hne i) (hcyc i))
    (hinf : y (n + 1) = infLetter A M m w) :
    (vmAut A M m (lamEquiv A M m).symm qStar).Accepts y ↔
      A.AcceptsFrom q (prependList ((List.ofFn γ).flatten) w) := by
  show (vmAut A M m (lamEquiv A M m).symm qStar).AcceptsFrom (Fin.castAdd 2 qStar) y ↔ _
  rw [acceptsFrom_succ, h0, vmAut_step_reset]
  exact vmAut_finCycles A M m (lamEquiv A M m).symm qStar (infIdx A w) w (infIdx_spec A w)
    n q γ (fun t => y (t + 1)) (fun i => ⟨_, by
      show (lamEquiv A M m).symm (y (i.val + 1)) = _
      rw [hy i]
      exact dec_cycLetter A M m _ _ _, rfl⟩) (by
      show (lamEquiv A M m).symm (y (n + 1)) = _
      rw [hinf]
      exact Equiv.symm_apply_apply _ _)

end Witness

end ModA

/-- **Module A.** Steps 1–2 of the lift: the reset letter, the cycle alphabet `Λ_m` of the
memory state `m`, positionality of the cycle objective `V_m^{q*}` on finite one-player arenas,
its lift to all games by `[CO24]`, and the two equivalences relating `V_m^{q*}` to `A`. -/
theorem build_cycleAlphabetWitness
    {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig)
    (hd : 0 < d) (hnSig : 0 < nSig)
    (hCO24 : CO24PositionalLift)
    (h1P : ∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → M.SufficesOn G A.Accepts)
    (qStar : Fin nQ) (m : Fin k) (hReachStar : ReachablePair A M qStar m) :
    Nonempty (CycleAlphabetWitness A M m) := by
  obtain ⟨uStar, huq, hum⟩ := hReachStar
  have hReg : IsOmegaRegular (ModA.vmAut A M m (ModA.lamEquiv A M m).symm qStar).Accepts :=
    ⟨nQ + 2, d + 3, ModA.vmAut A M m (ModA.lamEquiv A M m).symm qStar,
      Nat.lt_of_lt_of_le hd (Nat.le_add_right d 3), fun _ => Iff.rfl⟩
  have hpos : 0 < ModA.lamCard A M m := (ModA.infLetter A M m (fun _ => ⟨0, hnSig⟩)).pos
  exact ⟨{
    nLam := ModA.lamCard A M m
    hnLam := hpos
    Vm := (ModA.vmAut A M m (ModA.lamEquiv A M m).symm qStar).Accepts
    hPosVm := hCO24 _ _ hpos hReg fun _ G hG =>
      ModA.vm_positional_1P A M m (ModA.lamEquiv A M m).symm G uStar h1P qStar huq hum hG
    encReset := ModA.encResetL A M m
    encCycle := ModA.encCycleL A M m
    encInf := ModA.infLetter A M m
    botLetter := ModA.infLetter A M m (fun _ => ⟨0, hnSig⟩)
    equiv_infCycles := fun q hq γ hne hcyc y h0 hy =>
      ModA.witness_infCycles A M m qStar q hq γ hne hcyc y h0 hy
    equiv_finCyclesInf := fun q hq n γ hne hcyc w y h0 hy hinf _ =>
      ModA.witness_finCycles A M m qStar q hq n γ hne hcyc w y h0 hy hinf }⟩

end ModAScope

section ModBScope

/-!
# Part B: Excursion Macro-Game and Inductive State-by-State Pruning
Formalizes Steps 3–4 of the asymmetric chromatic memory lift:
- Typed subarenas of `G × M` (`Fin nV × Fin k : Type`).
- Excursion-contraction macro-game `𝔐` with the 3-cycle `⊥`-sink and universal `3 * r` projection.
- Memory-state-by-memory-state pruning (`j = 0 .. k`), proving `vandenhove_of_cycleWitnessBuilder`
  and `not_question2_of_vandenhove`.
-/

section StreamListHelpers

private lemma ofFn_add_append {α : Type*} (a b : ℕ) (f : ℕ → α) :
    List.ofFn (fun i : Fin (a + b) => f i.val) =
      List.ofFn (fun i : Fin a => f i.val) ++ List.ofFn (fun j : Fin b => f (a + j.val)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases hi : i < a
    · rw [List.getElem_append_left (by simp [hi])]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn]
      congr 1
      omega

private lemma prependList_ofFn_self {α : Type*} (N : ℕ) (f : ℕ → α) :
    prependList (List.ofFn (fun i : Fin N => f i.val)) (fun s => f (N + s)) = f := by
  funext t
  simp only [prependList, List.length_ofFn]
  split_ifs with ht
  · simp
  · congr 1
    omega

private lemma ofFn_prependList_add {α : Type*} (u : List α) (w : ℕ → α) (j : ℕ) :
    List.ofFn (fun i : Fin (u.length + j) => prependList u w i.val) =
      u ++ List.ofFn (fun i : Fin j => w i.val) := by
  rw [ofFn_add_append u.length j (prependList u w)]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i hi _
      simp [prependList]
  · apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_ofFn, prependList]
      have hnot : ¬ (u.length + i < u.length) := by omega
      rw [dif_neg hnot]
      congr 1
      omega

private lemma flatten_ofFn_blocks {α : Type*} (f : ℕ → α) (tau : ℕ → ℕ)
    (htau0 : tau 0 = 0) :
    ∀ n : ℕ, (∀ i < n, tau i ≤ tau (i + 1)) →
      (List.ofFn (fun i : Fin n =>
        List.ofFn (fun j : Fin (tau (i.val + 1) - tau i.val) => f (tau i.val + j.val)))).flatten =
        List.ofFn (fun t : Fin (tau n) => f t.val)
  | 0, _ => by simp [htau0]
  | n + 1, hmono => by
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [flatten_ofFn_blocks f tau htau0 n (fun i hi => hmono i (by omega))]
    have hle : tau n ≤ tau (n + 1) := hmono n (by omega)
    have heq : tau n + (tau (n + 1) - tau n) = tau (n + 1) := by omega
    have happ := ofFn_add_append (tau n) (tau (n + 1) - tau n) f
    apply List.ext_getElem
    · simp [heq]
    · intro k hk1 hk2
      have hk_app : k < (List.ofFn (fun i : Fin (tau n + (tau (n + 1) - tau n)) => f i.val)).length := by
        simp only [List.length_ofFn] at hk2 ⊢
        omega
      have hlhs := congrArg (fun l => l[k]?) happ
      simp only [List.getElem?_eq_getElem hk_app, List.getElem?_eq_getElem hk1, Option.some.injEq] at hlhs
      simp only [List.getElem_ofFn] at hlhs ⊢
      exact hlhs.symm

private lemma cumLen_map {α β : Type*} (Γ : ℕ → List α) (f : α → β) :
    ∀ r : ℕ, cumLen (fun i => (Γ i).map f) r = cumLen Γ r
  | 0 => rfl
  | r + 1 => by simp [cumLen, cumLen_map Γ f r]

private lemma concatStream_map {α β : Type*} (Γ : ℕ → List α) (hne : ∀ i, Γ i ≠ [])
    (f : α → β) (hneMap : ∀ i, (Γ i).map f ≠ []) (t : ℕ) :
    concatStream (fun i => (Γ i).map f) hneMap t = f (concatStream Γ hne t) := by
  rcases exists_cumLen_decomp Γ hne t with ⟨r, j, hj, rfl⟩
  rw [concatStream_apply Γ hne r j hj]
  have hcum : cumLen Γ r = cumLen (fun i => (Γ i).map f) r := (cumLen_map Γ f r).symm
  rw [hcum, concatStream_apply (fun i => (Γ i).map f) hneMap r j (by simp [hj])]
  simp

private lemma ofFn_concatStream_cumLen {α : Type*} (Γ : ℕ → List α) (hne : ∀ i, Γ i ≠ []) :
    ∀ r : ℕ, List.ofFn (fun t : Fin (cumLen Γ r) => concatStream Γ hne t.val) =
      (List.ofFn (fun k : Fin r => Γ k.val)).flatten
  | 0 => by simp [cumLen]
  | r + 1 => by
    simp only [cumLen]
    rw [ofFn_add_append (cumLen Γ r) (Γ r).length (concatStream Γ hne)]
    rw [ofFn_concatStream_cumLen Γ hne r]
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp only [List.getElem_ofFn]
      exact concatStream_apply Γ hne r j (by simpa using hj)

private lemma ofFn_concatStream_cumLen_add {α : Type*} (Γ : ℕ → List α) (hne : ∀ i, Γ i ≠ [])
    (r j : ℕ) (hj : j ≤ (Γ r).length) :
    List.ofFn (fun t : Fin (cumLen Γ r + j) => concatStream Γ hne t.val) =
      (List.ofFn (fun k : Fin r => Γ k.val)).flatten ++
        List.ofFn (fun i : Fin j => (Γ r)[i.val]'(by omega)) := by
  rw [ofFn_add_append (cumLen Γ r) j (concatStream Γ hne), ofFn_concatStream_cumLen Γ hne r]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn]
    exact concatStream_apply Γ hne r i (by omega)

private lemma prependList_map {α β : Type*} (u : List α) (w : ℕ → α) (f : α → β) (t : ℕ) :
    f (prependList u w t) = prependList (u.map f) (fun s => f (w s)) t := by
  simp only [prependList, List.length_map]
  split_ifs with ht
  · simp
  · rfl

private lemma isEpsProj_idx_eq {nSig : ℕ} {c : ℕ → Option (Fin nSig)} {w₁ w₂ : ℕ → Fin nSig}
    {idx₁ idx₂ : ℕ → ℕ}
    (hm₁ : StrictMono idx₁) (hs₁ : ∀ k, c (idx₁ k) = some (w₁ k))
    (hn₁ : ∀ t, (∀ k, t ≠ idx₁ k) → c t = none)
    (hm₂ : StrictMono idx₂) (hs₂ : ∀ k, c (idx₂ k) = some (w₂ k))
    (hn₂ : ∀ t, (∀ k, t ≠ idx₂ k) → c t = none) :
    ∀ k, idx₁ k = idx₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnone : c (idx₁ k) = none := hn₂ (idx₁ k) fun m hm => by
        rcases lt_trichotomy m k with hmk | rfl | hkm
        · have heq := ih m hmk; have hlt' := hm₁ hmk; omega
        · omega
        · have hlt' := hm₂ hkm; omega
      rw [hs₁ k] at hnone; nomatch hnone
    · have hnone : c (idx₂ k) = none := hn₁ (idx₂ k) fun m hm => by
        rcases lt_trichotomy m k with hmk | rfl | hkm
        · have heq := ih m hmk; have hlt' := hm₂ hmk; omega
        · omega
        · have hlt' := hm₁ hkm; omega
      rw [hs₂ k] at hnone; nomatch hnone

private lemma isEpsProj_unique {nSig : ℕ} {c : ℕ → Option (Fin nSig)} {w₁ w₂ : ℕ → Fin nSig}
    (h₁ : IsEpsProj c w₁) (h₂ : IsEpsProj c w₂) : w₁ = w₂ := by
  rcases h₁ with ⟨idx₁, hm₁, hs₁, hn₁⟩
  rcases h₂ with ⟨idx₂, hm₂, hs₂, hn₂⟩
  funext k
  have hidx := isEpsProj_idx_eq hm₁ hs₁ hn₁ hm₂ hs₂ hn₂ k
  have hsome : some (w₁ k) = some (w₂ k) := by rw [← hs₁ k, hidx, hs₂ k]
  exact Option.some.inj hsome

private lemma isEpsProj_of_mul3 {nSig : ℕ} {c : ℕ → Option (Fin nSig)} {y : ℕ → Fin nSig}
    (hsome : ∀ r, c (3 * r) = some (y r))
    (hnone : ∀ t, t % 3 ≠ 0 → c t = none) :
    IsEpsProj c y := by
  refine ⟨fun r => 3 * r, ?_, hsome, ?_⟩
  · intro a b hab
    dsimp only
    omega
  · intro t ht
    apply hnone t
    intro hmod
    exact ht (t / 3) (by dsimp only; omega)

end StreamListHelpers

/-! ### Section 2: Typed Subarenas of `G × M` -/

section TypedSubarena

structure TypedSubarena {nV nSig k : ℕ} (G : FinArena nV nSig) (M : ChromaticMem k nSig) where
  E : (Fin nV × Fin k) → Fin nSig → (Fin nV × Fin k) → Prop
  sub_G : ∀ x c y, E x c y → (x.1, c, y.1) ∈ G.edges ∧ y.2 = M.upd x.2 c
  noDeadEnd : ∀ x, ∃ c y, E x c y
  adamFull : ∀ x c y, G.isEve x.1 = false → (x.1, c, y.1) ∈ G.edges → y.2 = M.upd x.2 c → E x c y

def ValidStrat {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) : Type :=
  { s : List ((Fin nV × Fin k) × Fin nSig) → (Fin nV × Fin k) → Fin nSig × (Fin nV × Fin k) //
    ∀ h u, G.isEve u.1 = true → 𝔸.E u (s h u).1 (s h u).2 }

def ValidStrat.shift {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} (ρ : ValidStrat 𝔸)
    (h₀ : List ((Fin nV × Fin k) × Fin nSig)) : ValidStrat 𝔸 :=
  ⟨fun h u => ρ.val (h₀ ++ h) u, fun h u hu => ρ.property (h₀ ++ h) u hu⟩

noncomputable def TypedSubarena.defaultStrat {nV nSig k : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} (𝔸 : TypedSubarena G M) : ValidStrat 𝔸 :=
  ⟨fun _ u => ((𝔸.noDeadEnd u).choose, (𝔸.noDeadEnd u).choose_spec.choose),
    fun _ u _ => (𝔸.noDeadEnd u).choose_spec.choose_spec⟩

def TypedSubarena.CanWin {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (W : (ℕ → Fin nSig) → Prop) (x₀ : Fin nV × Fin k) : Prop :=
  ∃ ρ : ValidStrat 𝔸,
    ∀ (v : ℕ → Fin nV × Fin k) (c : ℕ → Fin nSig),
      v 0 = x₀ →
      (∀ t, 𝔸.E (v t) (c t) (v (t + 1))) →
      (∀ t, G.isEve (v t).1 = true →
        (c t, v (t + 1)) = ρ.val (List.ofFn fun i : Fin t => (v i.val, c i.val)) (v t)) →
      W c

lemma TypedSubarena.exists_play {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (s : ValidStrat 𝔸) (x₀ : Fin nV × Fin k) :
    ∃ (v : ℕ → Fin nV × Fin k) (c : ℕ → Fin nSig),
      v 0 = x₀ ∧
      (∀ t, 𝔸.E (v t) (c t) (v (t + 1))) ∧
      (∀ t, G.isEve (v t).1 = true →
        (c t, v (t + 1)) = s.val (List.ofFn fun i : Fin t => (v i.val, c i.val)) (v t)) := by
  classical
  let adamPick : Fin nV × Fin k → Fin nSig × (Fin nV × Fin k) := fun u =>
    ((𝔸.noDeadEnd u).choose, (𝔸.noDeadEnd u).choose_spec.choose)
  let stepFn : List ((Fin nV × Fin k) × Fin nSig) × (Fin nV × Fin k) →
      List ((Fin nV × Fin k) × Fin nSig) × (Fin nV × Fin k) := fun p =>
    let cv := if G.isEve p.2.1 = true then s.val p.1 p.2 else adamPick p.2
    (p.1 ++ [(p.2, cv.1)], cv.2)
  let st : ℕ → List ((Fin nV × Fin k) × Fin nSig) × (Fin nV × Fin k) := fun t => stepFn^[t] ([], x₀)
  let v : ℕ → Fin nV × Fin k := fun t => (st t).2
  let c : ℕ → Fin nSig := fun t =>
    if G.isEve (v t).1 = true then (s.val (st t).1 (v t)).1 else (adamPick (v t)).1
  have hst_succ : ∀ t, st (t + 1) = stepFn (st t) := fun t =>
    Function.iterate_succ_apply' stepFn t ([], x₀)
  have hhist : ∀ t, (st t).1 = List.ofFn (fun i : Fin t => (v i.val, c i.val)) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hfst : (st (t + 1)).1 = (st t).1 ++ [(v t, c t)] := by
        rw [hst_succ t]
        by_cases he : G.isEve (v t).1 = true <;> simp [stepFn, v, c, he]
      rw [hfst, ih, List.ofFn_succ', List.concat_eq_append]
      rfl
  refine ⟨v, c, rfl, ?_, ?_⟩
  · intro t
    by_cases he : G.isEve (v t).1 = true
    · have hvnext : v (t + 1) = (s.val (st t).1 (v t)).2 := by
        change (st (t + 1)).2 = _; rw [hst_succ t]; simp [stepFn, v, he]
      have hc : c t = (s.val (st t).1 (v t)).1 := by simp [c, he]
      rw [hc, hvnext]
      exact s.property (st t).1 (v t) he
    · have hvnext : v (t + 1) = (adamPick (v t)).2 := by
        change (st (t + 1)).2 = _; rw [hst_succ t]; simp [stepFn, v, he]
      have hc : c t = (adamPick (v t)).1 := by simp [c, he]
      rw [hc, hvnext]
      exact (𝔸.noDeadEnd (v t)).choose_spec.choose_spec
  · intro t he
    rw [← hhist t]
    have hvnext : v (t + 1) = (s.val (st t).1 (v t)).2 := by
      change (st (t + 1)).2 = _; rw [hst_succ t]; simp [stepFn, v, he]
    have hc : c t = (s.val (st t).1 (v t)).1 := by simp [c, he]
    exact Prod.ext hc hvnext

lemma TypedSubarena.updList_ofFn_eq {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) {v : ℕ → Fin nV × Fin k} {c : ℕ → Fin nSig} :
    ∀ n : ℕ, (∀ i < n, 𝔸.E (v i) (c i) (v (i + 1))) →
      M.updList (v 0).2 (List.ofFn fun i : Fin n => c i.val) = (v n).2
  | 0, _ => rfl
  | n + 1, hedge => by
    simp only [ChromaticMem.updList] at *
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := 𝔸.updList_ofFn_eq n (fun i hi => hedge i (by omega))
    simp only [ChromaticMem.updList] at ih
    rw [ih]
    exact ((𝔸.sub_G (v n) (c n) (v (n + 1)) (hedge n (by omega))).2).symm

end TypedSubarena

/-! ### Section 3: Excursions and Macro-Game `𝔐` -/

section MacroGame

structure FinExc {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (m : Fin k) (x : Fin nV × Fin k) (s : ValidStrat 𝔸) : Type where
  len : ℕ
  hlen : 0 < len
  v : ℕ → Fin nV × Fin k
  c : ℕ → Fin nSig
  hv0 : v 0 = x
  hvend : (v len).2 = m
  hmid : ∀ i, 0 < i → i < len → (v i).2 ≠ m
  hedge : ∀ i, i < len → 𝔸.E (v i) (c i) (v (i + 1))
  hcons : ∀ i, i < len → G.isEve (v i).1 = true →
    (c i, v (i + 1)) = s.val (List.ofFn fun j : Fin i => (v j.val, c j.val)) (v i)

def FinExc.word {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {x : Fin nV × Fin k} {s : ValidStrat 𝔸}
    (p : FinExc 𝔸 m x s) : List (Fin nSig) :=
  List.ofFn fun i : Fin p.len => p.c i.val

def FinExc.steps {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {x : Fin nV × Fin k} {s : ValidStrat 𝔸}
    (p : FinExc 𝔸 m x s) : List ((Fin nV × Fin k) × Fin nSig) :=
  List.ofFn fun i : Fin p.len => (p.v i.val, p.c i.val)

lemma FinExc.word_ne_nil {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {x : Fin nV × Fin k} {s : ValidStrat 𝔸}
    (p : FinExc 𝔸 m x s) : p.word ≠ [] :=
  List.ne_nil_of_length_pos (by simp [FinExc.word, p.hlen])

lemma FinExc.steps_ne_nil {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {x : Fin nV × Fin k} {s : ValidStrat 𝔸}
    (p : FinExc 𝔸 m x s) : p.steps ≠ [] :=
  List.ne_nil_of_length_pos (by simp [FinExc.steps, p.hlen])

lemma FinExc.steps_map_snd {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {x : Fin nV × Fin k} {s : ValidStrat 𝔸}
    (p : FinExc 𝔸 m x s) : p.steps.map Prod.snd = p.word := by
  simp [FinExc.steps, FinExc.word, List.map_ofFn, Function.comp_def]

lemma FinExc.word_updList {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {x : Fin nV × Fin k} {s : ValidStrat 𝔸}
    (p : FinExc 𝔸 m x s) (hx : x.2 = m) : M.updList m p.word = m := by
  have h1 := 𝔸.updList_ofFn_eq p.len p.hedge
  rw [p.hv0, hx, p.hvend] at h1
  exact h1

structure InfExc {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (m : Fin k) (x : Fin nV × Fin k) (s : ValidStrat 𝔸) : Type where
  v : ℕ → Fin nV × Fin k
  c : ℕ → Fin nSig
  hv0 : v 0 = x
  havoid : ∀ i, 0 < i → (v i).2 ≠ m
  hedge : ∀ i, 𝔸.E (v i) (c i) (v (i + 1))
  hcons : ∀ i, G.isEve (v i).1 = true →
    (c i, v (i + 1)) = s.val (List.ofFn fun j : Fin i => (v j.val, c j.val)) (v i)

inductive MaxExc {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (m : Fin k) (x : Fin nV × Fin k) (s : ValidStrat 𝔸) : Type
  | fin (p : FinExc 𝔸 m x s)
  | inf (p : InfExc 𝔸 m x s)

private lemma exists_maxExc {nV nSig k : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (m : Fin k) (x : Fin nV × Fin k) (s : ValidStrat 𝔸) :
    Nonempty (MaxExc 𝔸 m x s) := by
  rcases 𝔸.exists_play s x with ⟨v, c, hv0, hedge, hcons⟩
  let P : ℕ → Prop := fun t => 0 < t ∧ (v t).2 = m
  by_cases hex : ∃ t, P t
  · let L := @Nat.find P (Classical.decPred P) hex
    have hL : 0 < L ∧ (v L).2 = m := @Nat.find_spec P (Classical.decPred P) hex
    refine ⟨.fin ⟨L, hL.1, v, c, hv0, hL.2, ?_, fun i _ => hedge i, fun i _ => hcons i⟩⟩
    intro i hipos hilt hm
    exact @Nat.find_min P (Classical.decPred P) hex i hilt ⟨hipos, hm⟩
  · refine ⟨.inf ⟨v, c, hv0, ?_, hedge, hcons⟩⟩
    intro i hipos hm
    exact hex ⟨i, hipos, hm⟩

inductive MacroV {nV nSig k nQ : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    (𝔸 : TypedSubarena G M) (m : Fin k) (J : Set ((Fin nV × Fin k) × Fin nQ)) : Type
  | start (x : Fin nV × Fin k) (q : Fin nQ) (hxq : (x, q) ∈ J)
  | hub (x : Fin nV × Fin k) (hx : x.2 = m)
  | planNode (x : Fin nV × Fin k) (hx : x.2 = m) (s : ValidStrat 𝔸)
  | excNode (x : Fin nV × Fin k) (hx : x.2 = m) (s : ValidStrat 𝔸) (π : MaxExc 𝔸 m x s)
  | bot0
  | bot1
  | bot2

private lemma hub_ext {nV nSig k nQ : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {J : Set ((Fin nV × Fin k) × Fin nQ)}
    {x₁ x₂ : Fin nV × Fin k} {h₁ : x₁.2 = m} {h₂ : x₂.2 = m} (h : x₁ = x₂) :
    (MacroV.hub x₁ h₁ : MacroV 𝔸 m J) = .hub x₂ h₂ := by
  subst h
  rfl

private def hubVertex {nV nSig k nQ : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {J : Set ((Fin nV × Fin k) × Fin nQ)}
    (dflt : Fin nV × Fin k) : MacroV 𝔸 m J → Fin nV × Fin k
  | .hub x _ => x
  | _ => dflt

private def macroVertexSteps {nV nSig k nQ : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {J : Set ((Fin nV × Fin k) × Fin nQ)} :
    MacroV 𝔸 m J → List ((Fin nV × Fin k) × Fin nSig)
  | .excNode _ _ _ (.fin p) => p.steps
  | _ => []

private def macroHistToSteps {nV nSig k nQ nLam : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {𝔸 : TypedSubarena G M} {m : Fin k}
    {J : Set ((Fin nV × Fin k) × Fin nQ)}
    (hM : List (MacroV 𝔸 m J × Option (Fin nLam))) : List ((Fin nV × Fin k) × Fin nSig) :=
  (hM.map fun vc => macroVertexSteps vc.1).flatten

private lemma macroHistToSteps_append {nV nSig k nQ nLam : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {𝔸 : TypedSubarena G M} {m : Fin k}
    {J : Set ((Fin nV × Fin k) × Fin nQ)}
    (l₁ l₂ : List (MacroV 𝔸 m J × Option (Fin nLam))) :
    macroHistToSteps (l₁ ++ l₂) = macroHistToSteps l₁ ++ macroHistToSteps l₂ := by
  simp [macroHistToSteps]

private def MacroEdge {nV nSig k nQ d : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {A : DetParityAut nQ nSig d} (𝔸 : TypedSubarena G M) (m : Fin k)
    (W_wit : CycleAlphabetWitness A M m)
    (J : Set ((Fin nV × Fin k) × Fin nQ))
    (hJ_mem : ∀ xq ∈ J, xq.1.2 = m)
    (hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m)
    (u : MacroV 𝔸 m J) (lbl : Option (Fin W_wit.nLam)) (w : MacroV 𝔸 m J) : Prop :=
  match u with
  | .start x q hxq =>
      lbl = some (W_wit.encReset q (hJ_reach (x, q) hxq)) ∧ w = .hub x (hJ_mem (x, q) hxq)
  | .hub x hx =>
      lbl = none ∧ ∃ s : ValidStrat 𝔸, w = .planNode x hx s
  | .planNode x hx s =>
      lbl = none ∧ ∃ π : MaxExc 𝔸 m x s, w = .excNode x hx s π
  | .excNode _ hx _ (.fin p) =>
      lbl = some (W_wit.encCycle p.word p.word_ne_nil (p.word_updList hx)) ∧
        w = .hub (p.v p.len) p.hvend
  | .excNode _ _ _ (.inf p) =>
      lbl = some (W_wit.encInf p.c) ∧ w = .bot0
  | .bot0 => lbl = none ∧ w = .bot1
  | .bot1 => lbl = none ∧ w = .bot2
  | .bot2 => lbl = some W_wit.botLetter ∧ w = .bot0

private def epsRank {nV nSig k nQ : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {J : Set ((Fin nV × Fin k) × Fin nQ)} :
    MacroV 𝔸 m J → ℕ
  | .hub _ _ => 2
  | .bot0 => 2
  | .planNode _ _ _ => 1
  | .bot1 => 1
  | .start _ _ _ => 0
  | .excNode _ _ _ _ => 0
  | .bot2 => 0

private def macroPhase {nV nSig k nQ : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {𝔸 : TypedSubarena G M} {m : Fin k} {J : Set ((Fin nV × Fin k) × Fin nQ)} :
    MacroV 𝔸 m J → ℕ
  | .start _ _ _ => 0
  | .excNode _ _ _ _ => 0
  | .bot2 => 0
  | .hub _ _ => 1
  | .bot0 => 1
  | .planNode _ _ _ => 2
  | .bot1 => 2

private lemma macroEdge_none_rank_lt {nV nSig k nQ d : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {A : DetParityAut nQ nSig d} {𝔸 : TypedSubarena G M} {m : Fin k}
    {W_wit : CycleAlphabetWitness A M m} {J : Set ((Fin nV × Fin k) × Fin nQ)}
    {hJ_mem : ∀ xq ∈ J, xq.1.2 = m} {hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m}
    {u w : MacroV 𝔸 m J} (he : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach u none w) :
    epsRank w < epsRank u := by
  cases u with
  | start _ _ _ => nomatch he.1
  | hub _ _ => rcases he with ⟨_, _, rfl⟩; simp [epsRank]
  | planNode _ _ _ => rcases he with ⟨_, _, rfl⟩; simp [epsRank]
  | excNode _ _ _ π =>
    cases π with
    | fin _ => nomatch he.1
    | inf _ => nomatch he.1
  | bot0 => rcases he with ⟨_, rfl⟩; simp [epsRank]
  | bot1 => rcases he with ⟨_, rfl⟩; simp [epsRank]
  | bot2 => nomatch he.1

private lemma macroEdge_phase {nV nSig k nQ d : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {A : DetParityAut nQ nSig d} {𝔸 : TypedSubarena G M} {m : Fin k}
    {W_wit : CycleAlphabetWitness A M m} {J : Set ((Fin nV × Fin k) × Fin nQ)}
    {hJ_mem : ∀ xq ∈ J, xq.1.2 = m} {hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m}
    {u w : MacroV 𝔸 m J} {lbl : Option (Fin W_wit.nLam)}
    (he : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach u lbl w) :
    macroPhase w = (macroPhase u + 1) % 3 ∧
      (macroPhase u = 0 → ∃ a, lbl = some a) ∧
      (macroPhase u ≠ 0 → lbl = none) := by
  cases u with
  | start _ _ _ =>
    rcases he with ⟨rfl, rfl⟩
    exact ⟨by simp [macroPhase], fun _ => ⟨_, rfl⟩, fun h => absurd rfl h⟩
  | hub _ _ =>
    rcases he with ⟨rfl, _, rfl⟩
    exact ⟨by simp [macroPhase], fun h => by simp [macroPhase] at h, fun _ => rfl⟩
  | planNode _ _ _ =>
    rcases he with ⟨rfl, _, rfl⟩
    exact ⟨by simp [macroPhase], fun h => by simp [macroPhase] at h, fun _ => rfl⟩
  | excNode _ _ _ π =>
    cases π with
    | fin _ =>
      rcases he with ⟨rfl, rfl⟩
      exact ⟨by simp [macroPhase], fun _ => ⟨_, rfl⟩, fun h => absurd rfl h⟩
    | inf _ =>
      rcases he with ⟨rfl, rfl⟩
      exact ⟨by simp [macroPhase], fun _ => ⟨_, rfl⟩, fun h => absurd rfl h⟩
  | bot0 =>
    rcases he with ⟨rfl, rfl⟩
    exact ⟨by simp [macroPhase], fun h => by simp [macroPhase] at h, fun _ => rfl⟩
  | bot1 =>
    rcases he with ⟨rfl, rfl⟩
    exact ⟨by simp [macroPhase], fun h => by simp [macroPhase] at h, fun _ => rfl⟩
  | bot2 =>
    rcases he with ⟨rfl, rfl⟩
    exact ⟨by simp [macroPhase], fun _ => ⟨_, rfl⟩, fun h => absurd rfl h⟩

private def macroArena {nV nSig k nQ d : ℕ} {G : FinArena nV nSig} {M : ChromaticMem k nSig}
    {A : DetParityAut nQ nSig d} (𝔸 : TypedSubarena G M) (m : Fin k)
    (W_wit : CycleAlphabetWitness A M m)
    (J : Set ((Fin nV × Fin k) × Fin nQ))
    (hJ_mem : ∀ xq ∈ J, xq.1.2 = m)
    (hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m) :
    EpsArena (MacroV 𝔸 m J) W_wit.nLam where
  edges := { e | MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach e.1 e.2.1 e.2.2 }
  noDeadEnd u := by
    cases u with
    | start x q hxq =>
      exact ⟨some (W_wit.encReset q (hJ_reach (x, q) hxq)), .hub x (hJ_mem (x, q) hxq), rfl, rfl⟩
    | hub x hx =>
      exact ⟨none, .planNode x hx 𝔸.defaultStrat, rfl, 𝔸.defaultStrat, rfl⟩
    | planNode x hx s =>
      rcases exists_maxExc 𝔸 m x s with ⟨π⟩
      exact ⟨none, .excNode x hx s π, rfl, π, rfl⟩
    | excNode x hx s π =>
      cases π with
      | fin p =>
        exact ⟨some (W_wit.encCycle p.word p.word_ne_nil (p.word_updList hx)),
          .hub (p.v p.len) p.hvend, rfl, rfl⟩
      | inf p =>
        exact ⟨some (W_wit.encInf p.c), .bot0, rfl, rfl⟩
    | bot0 => exact ⟨none, .bot1, rfl, rfl⟩
    | bot1 => exact ⟨none, .bot2, rfl, rfl⟩
    | bot2 => exact ⟨some W_wit.botLetter, .bot0, rfl, rfl⟩
  noInfEps v hall := by
    have he0 : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (v 0) none (v 1) := hall 0
    have he1 : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (v 1) none (v 2) := hall 1
    have he2 : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (v 2) none (v 3) := hall 2
    have h0 := macroEdge_none_rank_lt he0
    have h1 := macroEdge_none_rank_lt he1
    have h2 := macroEdge_none_rank_lt he2
    have hb : epsRank (v 0) ≤ 2 := by cases v 0 <;> simp [epsRank]
    omega
  isEve u := match u with | .hub _ _ => true | _ => false

private lemma macroArena_play_phase {nV nSig k nQ d : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {A : DetParityAut nQ nSig d} {𝔸 : TypedSubarena G M} {m : Fin k}
    {W_wit : CycleAlphabetWitness A M m} {J : Set ((Fin nV × Fin k) × Fin nQ)}
    {hJ_mem : ∀ xq ∈ J, xq.1.2 = m} {hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m}
    {vM : ℕ → MacroV 𝔸 m J} {cM : ℕ → Option (Fin W_wit.nLam)}
    (hv0 : macroPhase (vM 0) = 0)
    (hedge : ∀ t, (vM t, cM t, vM (t + 1)) ∈ (macroArena 𝔸 m W_wit J hJ_mem hJ_reach).edges) :
    (∀ t, macroPhase (vM t) = t % 3) ∧
      (∀ r, ∃ a, cM (3 * r) = some a) ∧
      (∀ t, t % 3 ≠ 0 → cM t = none) := by
  have he : ∀ t, MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (vM t) (cM t) (vM (t + 1)) := hedge
  have hph : ∀ t, macroPhase (vM t) = t % 3 := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih =>
      rw [(macroEdge_phase (he t)).1, ih]
      omega
  refine ⟨hph, ?_, ?_⟩
  · intro r
    exact (macroEdge_phase (he (3 * r))).2.1 (by rw [hph (3 * r)]; omega)
  · intro t ht
    exact (macroEdge_phase (he t)).2.2 (by rw [hph t]; exact ht)

end MacroGame

/-! ### Section 4: Lemma 5 — Fixing Eve's Outgoing Edge at One Memory State `m` -/

section Lemma5

private structure LastVisitRes (nV nSig k : ℕ) (m : Fin k) : Type where
  x : Fin nV × Fin k
  hx : x.2 = m
  hist : List ((Fin nV × Fin k) × Fin nSig)

private def lastVisit {nV nSig k : ℕ} (m : Fin k) :
    List ((Fin nV × Fin k) × Fin nSig) → Option (LastVisitRes nV nSig k m)
  | [] => none
  | vc :: tl =>
    match lastVisit m tl with
    | some res => some res
    | none => if hx : vc.1.2 = m then some ⟨vc.1, hx, vc :: tl⟩ else none

private lemma lastVisit_eq_none {nV nSig k : ℕ} (m : Fin k) :
    ∀ l : List ((Fin nV × Fin k) × Fin nSig),
      (∀ vc ∈ l, vc.1.2 ≠ m) → lastVisit m l = none
  | [], _ => rfl
  | vc :: tl, hall => by
    have htl : lastVisit m tl = none :=
      lastVisit_eq_none m tl (fun w hw => hall w (List.mem_cons_of_mem vc hw))
    have hvc : vc.1.2 ≠ m := hall vc List.mem_cons_self
    simp [lastVisit, htl, hvc]

private lemma lastVisit_cons_of_none {nV nSig k : ℕ} (m : Fin k)
    (vc : (Fin nV × Fin k) × Fin nSig) (hx : vc.1.2 = m)
    (tl : List ((Fin nV × Fin k) × Fin nSig)) (htl : ∀ w ∈ tl, w.1.2 ≠ m) :
    lastVisit m (vc :: tl) = some ⟨vc.1, hx, vc :: tl⟩ := by
  have hnone := lastVisit_eq_none m tl htl
  simp [lastVisit, hnone, hx]

private lemma lastVisit_append_of_some {nV nSig k : ℕ} (m : Fin k)
    (l₁ l₂ : List ((Fin nV × Fin k) × Fin nSig))
    {res : LastVisitRes nV nSig k m}
    (h₂ : lastVisit m l₂ = some res) :
    lastVisit m (l₁ ++ l₂) = some res := by
  induction l₁ with
  | nil => exact h₂
  | cons a l₁ ih => simp [lastVisit, ih]

private lemma exists_fin_visits {nV k : ℕ} (v : ℕ → Fin nV × Fin k) (m : Fin k)
    (N : ℕ) (hNoAfter : ∀ t, N < t → (v t).2 ≠ m) :
    ∀ (fuel cur : ℕ), N - cur ≤ fuel → (v cur).2 = m →
      ∃ (n : ℕ) (tau : ℕ → ℕ),
        tau 0 = cur ∧
        (∀ i < n, tau i < tau (i + 1)) ∧
        (∀ i ≤ n, (v (tau i)).2 = m) ∧
        (∀ i < n, ∀ s, tau i < s → s < tau (i + 1) → (v s).2 ≠ m) ∧
        (∀ s, tau n < s → (v s).2 ≠ m)
  | fuel, cur, hfuel, hcur => by
    let P : ℕ → Prop := fun s => cur < s ∧ (v s).2 = m
    by_cases hex : ∃ s, P s
    · let nxt := @Nat.find P (Classical.decPred P) hex
      have hspec : cur < nxt ∧ (v nxt).2 = m := @Nat.find_spec P (Classical.decPred P) hex
      have hnxt_le : nxt ≤ N := by
        by_contra hgt
        exact hNoAfter nxt (by omega) hspec.2
      cases fuel with
      | zero => omega
      | succ fuel' =>
        rcases exists_fin_visits v m N hNoAfter fuel' nxt (by omega) hspec.2 with
          ⟨n', tau', htau'0, hlt', hm', hmid', hend'⟩
        refine ⟨n' + 1, fun j => match j with | 0 => cur | k + 1 => tau' k, rfl, ?_, ?_, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => show cur < tau' 0; rw [htau'0]; exact hspec.1
          | succ i' => exact hlt' i' (by omega)
        · intro i hi
          cases i with
          | zero => exact hcur
          | succ i' => exact hm' i' (by omega)
        · intro i hi s hs1 hs2
          cases i with
          | zero =>
            change s < tau' 0 at hs2
            rw [htau'0] at hs2
            intro hsm
            exact @Nat.find_min P (Classical.decPred P) hex s hs2 ⟨hs1, hsm⟩
          | succ i' => exact hmid' i' (by omega) s hs1 hs2
        · exact hend'
    · refine ⟨0, fun _ => cur, rfl, by intro i hi; omega, ?_, by intro i hi; omega, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0; exact hcur
      · intro s hs hsm
        exact hex ⟨s, hs, hsm⟩

private lemma macroArena_eveCanWin_start {nV nSig k nQ d : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {A : DetParityAut nQ nSig d} (𝔸 : TypedSubarena G M) (m : Fin k)
    (W_wit : CycleAlphabetWitness A M m)
    (J : Set ((Fin nV × Fin k) × Fin nQ))
    (hJ_mem : ∀ xq ∈ J, xq.1.2 = m)
    (hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m)
    (hJ_win : ∀ xq ∈ J, 𝔸.CanWin (A.AcceptsFrom xq.2) xq.1)
    (x₀ : Fin nV × Fin k) (q₀ : Fin nQ) (hxq₀ : (x₀, q₀) ∈ J) :
    (macroArena 𝔸 m W_wit J hJ_mem hJ_reach).EveCanWin W_wit.Vm (.start x₀ q₀ hxq₀) := by
  rcases hJ_win (x₀, q₀) hxq₀ with ⟨ρ, hρWin⟩
  let 𝔐 := macroArena 𝔸 m W_wit J hJ_mem hJ_reach
  let stratM : List (MacroV 𝔸 m J × Option (Fin W_wit.nLam)) → MacroV 𝔸 m J →
      Option (Fin W_wit.nLam) × MacroV 𝔸 m J := fun hM u =>
    match u with
    | .hub x hx => (none, .planNode x hx (ρ.shift (macroHistToSteps hM)))
    | _ => (none, .bot0)
  refine ⟨stratM, ?_, ?_⟩
  · intro hM u huEve
    cases u with
    | hub x hx => exact ⟨rfl, ρ.shift (macroHistToSteps hM), rfl⟩
    | start _ _ _ | planNode _ _ _ | excNode _ _ _ _ | bot0 | bot1 | bot2 =>
      simp [macroArena] at huEve
  · intro vM cM w hvM0 hedgeM hconsM hproj
    have hPhaseAll := macroArena_play_phase (by rw [hvM0]; rfl) hedgeM
    let y : ℕ → Fin W_wit.nLam := fun r => (hPhaseAll.2.1 r).choose
    have hy_some : ∀ r, cM (3 * r) = some (y r) := fun r => (hPhaseAll.2.1 r).choose_spec
    have hw_eq_y : w = y := isEpsProj_unique hproj (isEpsProj_of_mul3 hy_some hPhaseAll.2.2)
    subst hw_eq_y
    have hE1 : ∀ r u, vM (3 * r + 1) = u →
        MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach u (cM (3 * r + 1)) (vM (3 * r + 2)) := by
      intro r u hu
      have h : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach
          (vM (3 * r + 1)) (cM (3 * r + 1)) (vM (3 * r + 2)) := hedgeM (3 * r + 1)
      rwa [hu] at h
    have hE2 : ∀ r u, vM (3 * r + 2) = u →
        MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach u (cM (3 * r + 2)) (vM (3 * r + 3)) := by
      intro r u hu
      have h : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach
          (vM (3 * r + 2)) (cM (3 * r + 2)) (vM (3 * r + 3)) := hedgeM (3 * r + 2)
      rwa [hu] at h
    have hE3 : ∀ r u, vM (3 * r + 3) = u →
        MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach u (cM (3 * r + 3)) (vM (3 * (r + 1) + 1)) := by
      intro r u hu
      have h : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach
          (vM (3 * r + 3)) (cM (3 * r + 3)) (vM (3 * r + 3 + 1)) := hedgeM (3 * r + 3)
      have h4 : 3 * r + 3 + 1 = 3 * (r + 1) + 1 := by omega
      rw [hu, h4] at h
      exact h
    have hcM0_hvM1 : cM 0 = some (W_wit.encReset q₀ (hJ_reach (x₀, q₀) hxq₀)) ∧
        vM 1 = .hub x₀ (hJ_mem (x₀, q₀) hxq₀) := by
      have he0 : MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (vM 0) (cM 0) (vM 1) := hedgeM 0
      rw [hvM0] at he0
      exact he0
    have hy0 : y 0 = W_wit.encReset q₀ (hJ_reach (x₀, q₀) hxq₀) := by
      have h0 := hy_some 0
      simp only [Nat.mul_zero] at h0
      rw [hcM0_hvM1.1] at h0
      exact Option.some.inj h0.symm
    have hBotLoop : ∀ r₀, vM (3 * r₀ + 1) = .bot0 →
        ∀ d, vM (3 * (r₀ + d) + 1) = .bot0 ∧
          cM (3 * (r₀ + d + 1)) = some W_wit.botLetter := by
      intro r₀ hbot0 d
      induction d with
      | zero =>
        simp only [Nat.add_zero]
        have he1 := hE1 r₀ .bot0 hbot0
        have he2 := hE2 r₀ .bot1 he1.2
        have he3 := hE3 r₀ .bot2 he2.2
        have hmul : 3 * (r₀ + 1) = 3 * r₀ + 3 := by omega
        rw [hmul]
        exact ⟨hbot0, he3.1⟩
      | succ d ih =>
        have he1 := hE1 (r₀ + d) .bot0 ih.1
        have he2 := hE2 (r₀ + d) .bot1 he1.2
        have he3 := hE3 (r₀ + d) .bot2 he2.2
        have h1 : 3 * (r₀ + (d + 1)) + 1 = 3 * (r₀ + d + 1) + 1 := by omega
        have hbot_next : vM (3 * (r₀ + (d + 1)) + 1) = .bot0 := by rw [h1]; exact he3.2
        have he4 := hE1 (r₀ + (d + 1)) .bot0 hbot_next
        have he5 := hE2 (r₀ + (d + 1)) .bot1 he4.2
        have he6 := hE3 (r₀ + (d + 1)) .bot2 he5.2
        have hmul : 3 * (r₀ + (d + 1) + 1) = 3 * (r₀ + (d + 1)) + 3 := by omega
        rw [hmul]
        exact ⟨hbot_next, he6.1⟩
    let Pbot : ℕ → Prop := fun r => vM (3 * r + 1) = .bot0
    by_cases hHitBot : ∃ r, Pbot r
    · -- Finite number of complete excursions followed by 1 infinite excursion
      let rBot := @Nat.find Pbot (Classical.decPred Pbot) hHitBot
      have hrBot_spec : vM (3 * rBot + 1) = .bot0 := @Nat.find_spec Pbot (Classical.decPred Pbot) hHitBot
      have hrBot_pos : 0 < rBot := by
        by_contra h0
        have hr0 : rBot = 0 := by omega
        rw [hr0] at hrBot_spec
        simp only [Nat.mul_zero, Nat.zero_add] at hrBot_spec
        rw [hcM0_hvM1.2] at hrBot_spec
        nomatch hrBot_spec
      let n : ℕ := rBot - 1
      have hrBot_eq : rBot = n + 1 := by omega
      have hHubLe : ∀ r ≤ n, ∃ x hx, vM (3 * r + 1) = .hub x hx := by
        intro r hr
        induction r with
        | zero => exact ⟨x₀, hJ_mem (x₀, q₀) hxq₀, hcM0_hvM1.2⟩
        | succ r ih =>
          rcases ih (by omega) with ⟨x, hx, hv1⟩
          have hc1 := hconsM (3 * r + 1) (by rw [hv1]; rfl)
          rw [hv1] at hc1
          have hv2 : vM (3 * r + 2) = .planNode x hx _ := (Prod.mk.inj hc1).2
          rcases hE2 r _ hv2 with ⟨_, π, hv3⟩
          have he3 := hE3 r _ hv3
          cases π with
          | fin p => exact ⟨p.v p.len, p.hvend, he3.2⟩
          | inf p =>
            exfalso
            exact @Nat.find_min Pbot (Classical.decPred Pbot) hHitBot (r + 1) (by omega) he3.2
      let xSeq : ℕ → Fin nV × Fin k := fun r =>
        if hr : r ≤ n then (hHubLe r hr).choose else x₀
      have hxSeq : ∀ r (hr : r ≤ n), (xSeq r).2 = m := fun r hr => by
        simp only [xSeq, dif_pos hr]
        exact (hHubLe r hr).choose_spec.choose
      have hv1_eq : ∀ r (hr : r ≤ n), vM (3 * r + 1) = .hub (xSeq r) (hxSeq r hr) := fun r hr => by
        have hspec := (hHubLe r hr).choose_spec.choose_spec
        simp only [xSeq, dif_pos hr]
        exact hspec
      have hxSeq0 : xSeq 0 = x₀ := by
        have h := congrArg (hubVertex x₀) (hv1_eq 0 (Nat.zero_le n))
        rw [hcM0_hvM1.2] at h
        exact h.symm
      let sSeq : ℕ → ValidStrat 𝔸 := fun r =>
        ρ.shift (macroHistToSteps (List.ofFn fun i : Fin (3 * r + 1) => (vM i.val, cM i.val)))
      have hv2_eq : ∀ r (hr : r ≤ n),
          vM (3 * r + 2) = .planNode (xSeq r) (hxSeq r hr) (sSeq r) := by
        intro r hr
        have hc1 := hconsM (3 * r + 1) (by rw [hv1_eq r hr]; rfl)
        rw [hv1_eq r hr] at hc1
        exact (Prod.mk.inj hc1).2
      have hFinStep : ∀ i : Fin n, ∃ p : FinExc 𝔸 m (xSeq i.val) (sSeq i.val),
          vM (3 * i.val + 3) = .excNode (xSeq i.val) (hxSeq i.val (by omega)) (sSeq i.val) (.fin p) ∧
          y (i.val + 1) = W_wit.encCycle p.word p.word_ne_nil (p.word_updList (hxSeq i.val (by omega))) ∧
          xSeq (i.val + 1) = p.v p.len := by
        intro i
        have hr : i.val ≤ n := by omega
        rcases hE2 i.val _ (hv2_eq i.val hr) with ⟨_, π, hv3⟩
        have he3 := hE3 i.val _ hv3
        cases π with
        | inf p =>
          exfalso
          exact @Nat.find_min Pbot (Classical.decPred Pbot) hHitBot (i.val + 1) (by omega) he3.2
        | fin p =>
          refine ⟨p, hv3, ?_, ?_⟩
          · have hy_i := hy_some (i.val + 1)
            have h3 : 3 * (i.val + 1) = 3 * i.val + 3 := by omega
            rw [h3, he3.1] at hy_i
            exact Option.some.inj hy_i.symm
          · have hhub := hv1_eq (i.val + 1) (by omega)
            rw [he3.2] at hhub
            exact (congrArg (hubVertex x₀) hhub).symm
      let pSeq : (i : Fin n) → FinExc 𝔸 m (xSeq i.val) (sSeq i.val) :=
        fun i => (hFinStep i).choose
      have hp_spec : ∀ i : Fin n,
          vM (3 * i.val + 3) = .excNode (xSeq i.val) (hxSeq i.val (by omega)) (sSeq i.val) (.fin (pSeq i)) ∧
          y (i.val + 1) = W_wit.encCycle (pSeq i).word (pSeq i).word_ne_nil
            ((pSeq i).word_updList (hxSeq i.val (by omega))) ∧
          xSeq (i.val + 1) = (pSeq i).v (pSeq i).len :=
        fun i => (hFinStep i).choose_spec
      have hInfStep : ∃ pInf : InfExc 𝔸 m (xSeq n) (sSeq n),
          vM (3 * n + 3) = .excNode (xSeq n) (hxSeq n le_rfl) (sSeq n) (.inf pInf) ∧
          y (n + 1) = W_wit.encInf pInf.c := by
        rcases hE2 n _ (hv2_eq n le_rfl) with ⟨_, π, hv3⟩
        have he3 := hE3 n _ hv3
        have hrBot_3 : 3 * (n + 1) + 1 = 3 * rBot + 1 := by omega
        cases π with
        | fin p =>
          rw [hrBot_3, hrBot_spec] at he3
          nomatch he3.2
        | inf pInf =>
          refine ⟨pInf, hv3, ?_⟩
          have hy_n := hy_some (n + 1)
          have h3 : 3 * (n + 1) = 3 * n + 3 := by omega
          rw [h3, he3.1] at hy_n
          exact Option.some.inj hy_n.symm
      rcases hInfStep with ⟨pInf, _, hy_inf⟩
      have hy_bot : ∀ r, n + 2 ≤ r → y r = W_wit.botLetter := by
        intro r hr
        have hbot := (hBotLoop rBot hrBot_spec (r - (n + 2))).2
        have hmul : rBot + (r - (n + 2)) + 1 = r := by omega
        rw [hmul] at hbot
        have hyr := hy_some r
        rw [hbot] at hyr
        exact Option.some.inj hyr.symm
      have hMacroHist : ∀ r (hr : r ≤ n),
          macroHistToSteps (List.ofFn fun i : Fin (3 * r + 1) => (vM i.val, cM i.val)) =
            (List.ofFn fun k : Fin r => (pSeq ⟨k.val, by omega⟩).steps).flatten := by
        intro r hr
        induction r with
        | zero =>
          simp [macroHistToSteps, hvM0, macroVertexSteps]
        | succ r ih =>
          have hsplit : 3 * (r + 1) + 1 = (3 * r + 1) + 3 := by omega
          have hrhs : (List.ofFn fun k : Fin (r + 1) => (pSeq ⟨k.val, by omega⟩).steps).flatten =
              (List.ofFn fun k : Fin r => (pSeq ⟨k.val, by omega⟩).steps).flatten ++
                (pSeq ⟨r, by omega⟩).steps := by
            rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
          rw [hsplit, ofFn_add_append (3 * r + 1) 3 (fun t => (vM t, cM t)),
            macroHistToSteps_append, ih (by omega), hrhs]
          congr 1
          have hv_1 := hv1_eq r (by omega)
          have hv_2 := hv2_eq r (by omega)
          have hv_3 := (hp_spec ⟨r, by omega⟩).1
          change ([macroVertexSteps (vM (3 * r + 1 + 0)), macroVertexSteps (vM (3 * r + 1 + 1)),
            macroVertexSteps (vM (3 * r + 1 + 2))]).flatten = (pSeq ⟨r, by omega⟩).steps
          have hidx1 : 3 * r + 1 + 0 = 3 * r + 1 := by omega
          have hidx2 : 3 * r + 1 + 1 = 3 * r + 2 := by omega
          have hidx3 : 3 * r + 1 + 2 = 3 * r + 3 := by omega
          rw [hidx1, hidx2, hidx3, hv_1, hv_2, hv_3]
          simp [macroVertexSteps]
      -- Pad `pSeq` to `ℕ → List` so `concatStream` handles all finite-prefix indexing uniformly
      let Γpad : ℕ → List ((Fin nV × Fin k) × Fin nSig) := fun r =>
        if hr : r < n then (pSeq ⟨r, hr⟩).steps else [(x₀, pInf.c 0)]
      have hneΓpad : ∀ r, Γpad r ≠ [] := by
        intro r
        by_cases hr : r < n
        · simp [Γpad, hr, (pSeq ⟨r, hr⟩).steps_ne_nil]
        · simp [Γpad, hr]
      let Usteps : List ((Fin nV × Fin k) × Fin nSig) :=
        (List.ofFn fun i : Fin n => (pSeq i).steps).flatten
      have hUsteps_eq_ofFn : List.ofFn (fun t : Fin (cumLen Γpad n) => concatStream Γpad hneΓpad t.val) =
          Usteps := by
        rw [ofFn_concatStream_cumLen Γpad hneΓpad n]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i _ _
          simp [Γpad]
      have hUsteps_len : Usteps.length = cumLen Γpad n := by
        rw [← hUsteps_eq_ofFn, List.length_ofFn]
      let playPair : ℕ → (Fin nV × Fin k) × Fin nSig :=
        prependList Usteps (fun s => (pInf.v s, pInf.c s))
      let vA : ℕ → Fin nV × Fin k := fun t => (playPair t).1
      let cA : ℕ → Fin nSig := fun t => (playPair t).2
      have hplay_lt : ∀ t, t < cumLen Γpad n → playPair t = concatStream Γpad hneΓpad t := by
        intro t ht
        have htU : t < Usteps.length := by omega
        have htL : t < (List.ofFn (fun k : Fin (cumLen Γpad n) =>
            concatStream Γpad hneΓpad k.val)).length := by simp [ht]
        simp only [playPair, prependList, dif_pos htU]
        have hget := congrArg (fun l => l[t]?) hUsteps_eq_ofFn.symm
        simp only [List.getElem?_eq_getElem htU, List.getElem?_eq_getElem htL,
          List.getElem_ofFn, Option.some.injEq] at hget
        exact hget
      have hvA_at_fin : ∀ (i : Fin n) (j : ℕ) (hj : j < (pSeq i).len),
          playPair (cumLen Γpad i.val + j) = ((pSeq i).v j, (pSeq i).c j) := by
        intro i j hj
        have hjlen : j < (Γpad i.val).length := by simp [Γpad, i.isLt, FinExc.steps, hj]
        have ht_lt : cumLen Γpad i.val + j < cumLen Γpad n := by
          have h1 : cumLen Γpad i.val + j < cumLen Γpad (i.val + 1) := by simp [cumLen]; omega
          have h2 : cumLen Γpad (i.val + 1) ≤ cumLen Γpad n :=
            (cumLen_strictMono hneΓpad).monotone (by omega)
          omega
        rw [hplay_lt _ ht_lt, concatStream_apply Γpad hneΓpad i.val j hjlen]
        simp [Γpad, i.isLt, FinExc.steps]
      have hvA_at_inf : ∀ s : ℕ, playPair (cumLen Γpad n + s) = (pInf.v s, pInf.c s) := by
        intro s
        simp only [playPair, prependList, hUsteps_len]
        have hnot : ¬ (cumLen Γpad n + s < cumLen Γpad n) := by omega
        have hsub : cumLen Γpad n + s - cumLen Γpad n = s := by omega
        rw [dif_neg hnot, hsub]
      have hvA_cum : ∀ r (hr : r ≤ n), vA (cumLen Γpad r) = xSeq r := by
        intro r hr
        by_cases hrn : r < n
        · have h := congrArg Prod.fst (hvA_at_fin ⟨r, hrn⟩ 0 (pSeq ⟨r, hrn⟩).hlen)
          simpa [(pSeq ⟨r, hrn⟩).hv0] using h
        · have hr_eq : r = n := by omega
          subst hr_eq
          have h := congrArg Prod.fst (hvA_at_inf 0)
          simpa [pInf.hv0] using h
      have hvA0 : vA 0 = x₀ := by
        have h := hvA_cum 0 (Nat.zero_le n)
        simp only [cumLen] at h
        rwa [hxSeq0] at h
      have hedgeA : ∀ t, 𝔸.E (vA t) (cA t) (vA (t + 1)) := by
        intro t
        by_cases ht : t < cumLen Γpad n
        · rcases exists_cumLen_decomp Γpad hneΓpad t with ⟨r, j, hjΓ, rfl⟩
          have hr_lt : r < n := by
            by_contra hge
            have hle : cumLen Γpad n ≤ cumLen Γpad r :=
              (cumLen_strictMono hneΓpad).monotone (by omega)
            omega
          have hj : j < (pSeq ⟨r, hr_lt⟩).len := by simpa [Γpad, hr_lt, FinExc.steps] using hjΓ
          have hcur := hvA_at_fin ⟨r, hr_lt⟩ j hj
          have hv_cur : vA (cumLen Γpad r + j) = (pSeq ⟨r, hr_lt⟩).v j := congrArg Prod.fst hcur
          have hc_cur : cA (cumLen Γpad r + j) = (pSeq ⟨r, hr_lt⟩).c j := congrArg Prod.snd hcur
          rw [hv_cur, hc_cur]
          by_cases hj1 : j + 1 < (pSeq ⟨r, hr_lt⟩).len
          · have hnxt : vA (cumLen Γpad r + (j + 1)) = (pSeq ⟨r, hr_lt⟩).v (j + 1) :=
              congrArg Prod.fst (hvA_at_fin ⟨r, hr_lt⟩ (j + 1) hj1)
            have hadd : cumLen Γpad r + j + 1 = cumLen Γpad r + (j + 1) := by omega
            rw [hadd, hnxt]
            exact (pSeq ⟨r, hr_lt⟩).hedge j hj
          · have hj_end : j + 1 = (pSeq ⟨r, hr_lt⟩).len := by omega
            have hcum_next : cumLen Γpad r + j + 1 = cumLen Γpad (r + 1) := by
              simp [cumLen, Γpad, hr_lt, FinExc.steps]; omega
            rw [hcum_next, hvA_cum (r + 1) (by omega), (hp_spec ⟨r, hr_lt⟩).2.2, ← hj_end]
            exact (pSeq ⟨r, hr_lt⟩).hedge j hj
        · let s := t - cumLen Γpad n
          have hts : t = cumLen Γpad n + s := by omega
          have hts1 : t + 1 = cumLen Γpad n + (s + 1) := by omega
          have hv_cur : vA t = pInf.v s := by rw [hts]; exact congrArg Prod.fst (hvA_at_inf s)
          have hc_cur : cA t = pInf.c s := by rw [hts]; exact congrArg Prod.snd (hvA_at_inf s)
          have hv_nxt : vA (t + 1) = pInf.v (s + 1) := by
            rw [hts1]; exact congrArg Prod.fst (hvA_at_inf (s + 1))
          rw [hv_cur, hc_cur, hv_nxt]
          exact pInf.hedge s
      have hconsA : ∀ t, G.isEve (vA t).1 = true →
          (cA t, vA (t + 1)) = ρ.val (List.ofFn fun k : Fin t => (vA k.val, cA k.val)) (vA t) := by
        intro t heve
        by_cases ht : t < cumLen Γpad n
        · rcases exists_cumLen_decomp Γpad hneΓpad t with ⟨r, j, hjΓ, rfl⟩
          have hr_lt : r < n := by
            by_contra hge
            have hle : cumLen Γpad n ≤ cumLen Γpad r :=
              (cumLen_strictMono hneΓpad).monotone (by omega)
            omega
          have hj : j < (pSeq ⟨r, hr_lt⟩).len := by simpa [Γpad, hr_lt, FinExc.steps] using hjΓ
          have hcur := hvA_at_fin ⟨r, hr_lt⟩ j hj
          have hv_cur : vA (cumLen Γpad r + j) = (pSeq ⟨r, hr_lt⟩).v j := congrArg Prod.fst hcur
          have hc_cur : cA (cumLen Γpad r + j) = (pSeq ⟨r, hr_lt⟩).c j := congrArg Prod.snd hcur
          have hv_nxt : vA (cumLen Γpad r + j + 1) = (pSeq ⟨r, hr_lt⟩).v (j + 1) := by
            by_cases hj1 : j + 1 < (pSeq ⟨r, hr_lt⟩).len
            · have hnxt : vA (cumLen Γpad r + (j + 1)) = (pSeq ⟨r, hr_lt⟩).v (j + 1) :=
                congrArg Prod.fst (hvA_at_fin ⟨r, hr_lt⟩ (j + 1) hj1)
              have hadd : cumLen Γpad r + j + 1 = cumLen Γpad r + (j + 1) := by omega
              rwa [hadd]
            · have hj_end : j + 1 = (pSeq ⟨r, hr_lt⟩).len := by omega
              have hcum_next : cumLen Γpad r + j + 1 = cumLen Γpad (r + 1) := by
                simp [cumLen, Γpad, hr_lt, FinExc.steps]; omega
              rw [hcum_next, hvA_cum (r + 1) (by omega), (hp_spec ⟨r, hr_lt⟩).2.2, ← hj_end]
          have hhist_split : List.ofFn (fun k : Fin (cumLen Γpad r + j) => (vA k.val, cA k.val)) =
              macroHistToSteps (List.ofFn fun idx : Fin (3 * r + 1) => (vM idx.val, cM idx.val)) ++
                List.ofFn (fun k : Fin j => ((pSeq ⟨r, hr_lt⟩).v k.val, (pSeq ⟨r, hr_lt⟩).c k.val)) := by
            have h1 : List.ofFn (fun k : Fin (cumLen Γpad r + j) => (vA k.val, cA k.val)) =
                List.ofFn (fun k : Fin (cumLen Γpad r + j) => concatStream Γpad hneΓpad k.val) := by
              apply List.ext_getElem
              · simp
              · intro k hk _
                simp only [List.length_ofFn] at hk
                simp only [List.getElem_ofFn]
                exact hplay_lt k (by omega)
            rw [h1, ofFn_concatStream_cumLen_add Γpad hneΓpad r j (by omega), hMacroHist r (by omega)]
            congr 1
            · congr 1
              apply List.ext_getElem
              · simp
              · intro k hk _
                simp only [List.length_ofFn] at hk
                simp [Γpad, show k < n by omega]
            · apply List.ext_getElem
              · simp
              · intro k hk _
                simp only [List.length_ofFn] at hk
                simp [Γpad, hr_lt, FinExc.steps]
          rw [hv_cur] at heve
          have hp_cons := (pSeq ⟨r, hr_lt⟩).hcons j hj heve
          rw [hc_cur, hv_nxt, hv_cur, hhist_split]
          exact hp_cons
        · let s := t - cumLen Γpad n
          have hts : t = cumLen Γpad n + s := by omega
          have hts1 : t + 1 = cumLen Γpad n + (s + 1) := by omega
          have hv_cur : vA t = pInf.v s := by rw [hts]; exact congrArg Prod.fst (hvA_at_inf s)
          have hc_cur : cA t = pInf.c s := by rw [hts]; exact congrArg Prod.snd (hvA_at_inf s)
          have hv_nxt : vA (t + 1) = pInf.v (s + 1) := by
            rw [hts1]; exact congrArg Prod.fst (hvA_at_inf (s + 1))
          have hhist_split : List.ofFn (fun k : Fin t => (vA k.val, cA k.val)) =
              macroHistToSteps (List.ofFn fun idx : Fin (3 * n + 1) => (vM idx.val, cM idx.val)) ++
                List.ofFn (fun k : Fin s => (pInf.v k.val, pInf.c k.val)) := by
            rw [hts]
            change List.ofFn (fun k : Fin (cumLen Γpad n + s) => playPair k.val) = _
            rw [← hUsteps_len, ofFn_prependList_add Usteps (fun k => (pInf.v k, pInf.c k)) s]
            rw [hMacroHist n le_rfl]
          rw [hv_cur] at heve
          have hp_cons := pInf.hcons s heve
          rw [hc_cur, hv_nxt, hv_cur, hhist_split]
          exact hp_cons
      have hWinA : A.AcceptsFrom q₀ cA := hρWin vA cA hvA0 hedgeA hconsA
      have hcA_eq : cA = prependList ((List.ofFn fun i : Fin n => (pSeq i).word).flatten) pInf.c := by
        funext t
        change Prod.snd (prependList Usteps (fun s => (pInf.v s, pInf.c s)) t) = _
        rw [prependList_map Usteps (fun s => (pInf.v s, pInf.c s)) Prod.snd t]
        have hmap : Usteps.map Prod.snd = (List.ofFn fun i : Fin n => (pSeq i).word).flatten := by
          simp [Usteps, List.map_flatten, List.map_ofFn, Function.comp_def, FinExc.steps_map_snd]
        rw [hmap]
      rw [hcA_eq] at hWinA
      exact (W_wit.equiv_finCyclesInf q₀ (hJ_reach (x₀, q₀) hxq₀) n
        (fun i => (pSeq i).word)
        (fun i => (pSeq i).word_ne_nil)
        (fun i => (pSeq i).word_updList (hxSeq i.val (by omega)))
        pInf.c y hy0 (fun i => (hp_spec i).2.1) hy_inf hy_bot).mpr hWinA
    · -- Infinitely many complete excursions (never visits `.bot0`)
      have hNoBot : ∀ r, vM (3 * r + 1) ≠ .bot0 := fun r hr => hHitBot ⟨r, hr⟩
      have hHubAll : ∀ r, ∃ x hx, vM (3 * r + 1) = .hub x hx := by
        intro r
        induction r with
        | zero => exact ⟨x₀, hJ_mem (x₀, q₀) hxq₀, hcM0_hvM1.2⟩
        | succ r ih =>
          rcases ih with ⟨x, hx, hv1⟩
          have hc1 := hconsM (3 * r + 1) (by rw [hv1]; rfl)
          rw [hv1] at hc1
          have hv2 : vM (3 * r + 2) = .planNode x hx _ := (Prod.mk.inj hc1).2
          rcases hE2 r _ hv2 with ⟨_, π, hv3⟩
          have he3 := hE3 r _ hv3
          cases π with
          | fin p => exact ⟨p.v p.len, p.hvend, he3.2⟩
          | inf p => exact absurd he3.2 (hNoBot (r + 1))
      let xSeq : ℕ → Fin nV × Fin k := fun r => (hHubAll r).choose
      have hxSeq : ∀ r, (xSeq r).2 = m := fun r => (hHubAll r).choose_spec.choose
      have hv1_eq : ∀ r, vM (3 * r + 1) = .hub (xSeq r) (hxSeq r) :=
        fun r => (hHubAll r).choose_spec.choose_spec
      have hxSeq0 : xSeq 0 = x₀ := by
        have h := congrArg (hubVertex x₀) (hv1_eq 0)
        rw [hcM0_hvM1.2] at h
        exact h.symm
      let sSeq : ℕ → ValidStrat 𝔸 := fun r =>
        ρ.shift (macroHistToSteps (List.ofFn fun i : Fin (3 * r + 1) => (vM i.val, cM i.val)))
      have hv2_eq : ∀ r, vM (3 * r + 2) = .planNode (xSeq r) (hxSeq r) (sSeq r) := by
        intro r
        have hc1 := hconsM (3 * r + 1) (by rw [hv1_eq r]; rfl)
        rw [hv1_eq r] at hc1
        exact (Prod.mk.inj hc1).2
      have hFinAll : ∀ r, ∃ p : FinExc 𝔸 m (xSeq r) (sSeq r),
          vM (3 * r + 3) = .excNode (xSeq r) (hxSeq r) (sSeq r) (.fin p) ∧
          y (r + 1) = W_wit.encCycle p.word p.word_ne_nil (p.word_updList (hxSeq r)) ∧
          xSeq (r + 1) = p.v p.len := by
        intro r
        rcases hE2 r _ (hv2_eq r) with ⟨_, π, hv3⟩
        have he3 := hE3 r _ hv3
        cases π with
        | inf p => exact absurd he3.2 (hNoBot (r + 1))
        | fin p =>
          refine ⟨p, hv3, ?_, ?_⟩
          · have hy_r := hy_some (r + 1)
            have h3 : 3 * (r + 1) = 3 * r + 3 := by omega
            rw [h3, he3.1] at hy_r
            exact Option.some.inj hy_r.symm
          · have hhub := hv1_eq (r + 1)
            rw [he3.2] at hhub
            exact (congrArg (hubVertex x₀) hhub).symm
      let pSeq : (r : ℕ) → FinExc 𝔸 m (xSeq r) (sSeq r) := fun r => (hFinAll r).choose
      have hp_spec : ∀ r,
          vM (3 * r + 3) = .excNode (xSeq r) (hxSeq r) (sSeq r) (.fin (pSeq r)) ∧
          y (r + 1) = W_wit.encCycle (pSeq r).word (pSeq r).word_ne_nil
            ((pSeq r).word_updList (hxSeq r)) ∧
          xSeq (r + 1) = (pSeq r).v (pSeq r).len :=
        fun r => (hFinAll r).choose_spec
      have hMacroHist : ∀ r,
          macroHistToSteps (List.ofFn fun i : Fin (3 * r + 1) => (vM i.val, cM i.val)) =
            (List.ofFn fun k : Fin r => (pSeq k.val).steps).flatten := by
        intro r
        induction r with
        | zero => simp [macroHistToSteps, hvM0, macroVertexSteps]
        | succ r ih =>
          have hsplit : 3 * (r + 1) + 1 = (3 * r + 1) + 3 := by omega
          have hrhs : (List.ofFn fun k : Fin (r + 1) => (pSeq k.val).steps).flatten =
              (List.ofFn fun k : Fin r => (pSeq k.val).steps).flatten ++ (pSeq r).steps := by
            rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
          rw [hsplit, ofFn_add_append (3 * r + 1) 3 (fun t => (vM t, cM t)),
            macroHistToSteps_append, ih, hrhs]
          congr 1
          change ([macroVertexSteps (vM (3 * r + 1 + 0)), macroVertexSteps (vM (3 * r + 1 + 1)),
            macroVertexSteps (vM (3 * r + 1 + 2))]).flatten = (pSeq r).steps
          have hidx1 : 3 * r + 1 + 0 = 3 * r + 1 := by omega
          have hidx2 : 3 * r + 1 + 1 = 3 * r + 2 := by omega
          have hidx3 : 3 * r + 1 + 2 = 3 * r + 3 := by omega
          rw [hidx1, hidx2, hidx3, hv1_eq r, hv2_eq r, (hp_spec r).1]
          simp [macroVertexSteps]
      let Γ : ℕ → List ((Fin nV × Fin k) × Fin nSig) := fun r => (pSeq r).steps
      have hneΓ : ∀ r, Γ r ≠ [] := fun r => (pSeq r).steps_ne_nil
      let vA : ℕ → Fin nV × Fin k := fun t => (concatStream Γ hneΓ t).1
      let cA : ℕ → Fin nSig := fun t => (concatStream Γ hneΓ t).2
      have hvA_at : ∀ r j (hj : j < (pSeq r).len),
          concatStream Γ hneΓ (cumLen Γ r + j) = ((pSeq r).v j, (pSeq r).c j) := by
        intro r j hj
        have hlen : j < (Γ r).length := by simp [Γ, FinExc.steps, hj]
        rw [concatStream_apply Γ hneΓ r j hlen]
        simp [Γ, FinExc.steps]
      have hvA_cum : ∀ r, vA (cumLen Γ r) = xSeq r := by
        intro r
        have h := congrArg Prod.fst (hvA_at r 0 (pSeq r).hlen)
        simpa [(pSeq r).hv0] using h
      have hvA0 : vA 0 = x₀ := by
        have h := hvA_cum 0
        simp only [cumLen] at h
        rwa [hxSeq0] at h
      have hedgeA : ∀ t, 𝔸.E (vA t) (cA t) (vA (t + 1)) := by
        intro t
        rcases exists_cumLen_decomp Γ hneΓ t with ⟨r, j, hjΓ, rfl⟩
        have hj : j < (pSeq r).len := by simpa [Γ, FinExc.steps] using hjΓ
        have hcur := hvA_at r j hj
        rw [show vA (cumLen Γ r + j) = (pSeq r).v j from congrArg Prod.fst hcur,
            show cA (cumLen Γ r + j) = (pSeq r).c j from congrArg Prod.snd hcur]
        by_cases hj1 : j + 1 < (pSeq r).len
        · have hnxt : vA (cumLen Γ r + (j + 1)) = (pSeq r).v (j + 1) :=
            congrArg Prod.fst (hvA_at r (j + 1) hj1)
          have hadd : cumLen Γ r + j + 1 = cumLen Γ r + (j + 1) := by omega
          rw [hadd, hnxt]
          exact (pSeq r).hedge j hj
        · have hj_end : j + 1 = (pSeq r).len := by omega
          have hcum_next : cumLen Γ r + j + 1 = cumLen Γ (r + 1) := by
            simp [cumLen, Γ, FinExc.steps]; omega
          rw [hcum_next, hvA_cum (r + 1), (hp_spec r).2.2, ← hj_end]
          exact (pSeq r).hedge j hj
      have hconsA : ∀ t, G.isEve (vA t).1 = true →
          (cA t, vA (t + 1)) = ρ.val (List.ofFn fun k : Fin t => (vA k.val, cA k.val)) (vA t) := by
        intro t heve
        rcases exists_cumLen_decomp Γ hneΓ t with ⟨r, j, hjΓ, rfl⟩
        have hj : j < (pSeq r).len := by simpa [Γ, FinExc.steps] using hjΓ
        have hcur := hvA_at r j hj
        have hv_cur : vA (cumLen Γ r + j) = (pSeq r).v j := congrArg Prod.fst hcur
        have hc_cur : cA (cumLen Γ r + j) = (pSeq r).c j := congrArg Prod.snd hcur
        have hv_nxt : vA (cumLen Γ r + j + 1) = (pSeq r).v (j + 1) := by
          by_cases hj1 : j + 1 < (pSeq r).len
          · have hnxt : vA (cumLen Γ r + (j + 1)) = (pSeq r).v (j + 1) :=
              congrArg Prod.fst (hvA_at r (j + 1) hj1)
            have hadd : cumLen Γ r + j + 1 = cumLen Γ r + (j + 1) := by omega
            rwa [hadd]
          · have hj_end : j + 1 = (pSeq r).len := by omega
            have hcum_next : cumLen Γ r + j + 1 = cumLen Γ (r + 1) := by
              simp [cumLen, Γ, FinExc.steps]; omega
            rw [hcum_next, hvA_cum (r + 1), (hp_spec r).2.2, ← hj_end]
        have hhist_split : List.ofFn (fun k : Fin (cumLen Γ r + j) => (vA k.val, cA k.val)) =
            macroHistToSteps (List.ofFn fun idx : Fin (3 * r + 1) => (vM idx.val, cM idx.val)) ++
              List.ofFn (fun k : Fin j => ((pSeq r).v k.val, (pSeq r).c k.val)) := by
          change List.ofFn (fun k : Fin (cumLen Γ r + j) => concatStream Γ hneΓ k.val) = _
          rw [ofFn_concatStream_cumLen_add Γ hneΓ r j (by simp [Γ, FinExc.steps]; omega), hMacroHist r]
          congr 1
          apply List.ext_getElem
          · simp
          · intro k hk _
            simp only [List.length_ofFn] at hk
            simp [Γ, FinExc.steps]
        rw [hv_cur] at heve
        have hp_cons := (pSeq r).hcons j hj heve
        rw [hc_cur, hv_nxt, hv_cur, hhist_split]
        exact hp_cons
      have hWinA : A.AcceptsFrom q₀ cA := hρWin vA cA hvA0 hedgeA hconsA
      have hcA_eq : cA = concatStream (fun r => (pSeq r).word) (fun r => (pSeq r).word_ne_nil) := by
        funext t
        have hmap_eq : (fun r => (Γ r).map Prod.snd) = (fun r => (pSeq r).word) := by
          funext r; exact (pSeq r).steps_map_snd
        have hne_map : ∀ r, (Γ r).map Prod.snd ≠ [] := by
          intro r; rw [(pSeq r).steps_map_snd]; exact (pSeq r).word_ne_nil
        have hcs := concatStream_map Γ hneΓ Prod.snd hne_map t
        change (concatStream Γ hneΓ t).2 = _
        rw [← hcs]
        congr! 1
      rw [hcA_eq] at hWinA
      exact (W_wit.equiv_infCycles q₀ (hJ_reach (x₀, q₀) hxq₀)
        (fun r => (pSeq r).word)
        (fun r => (pSeq r).word_ne_nil)
        (fun r => (pSeq r).word_updList (hxSeq r))
        y hy0 (fun r => (hp_spec r).2.1)).mpr hWinA

/-- Lemma 5: Fixing Eve's outgoing edge at one memory state `m : Fin k`. -/
private lemma prune_one_memState {nV nSig k nQ d : ℕ} {G : FinArena nV nSig}
    {M : ChromaticMem k nSig} {A : DetParityAut nQ nSig d}
    (𝔸 : TypedSubarena G M) (m : Fin k)
    (hWit : ∀ (qStar : Fin nQ), ReachablePair A M qStar m → Nonempty (CycleAlphabetWitness A M m))
    (J : Set ((Fin nV × Fin k) × Fin nQ))
    (hJ_mem : ∀ xq ∈ J, xq.1.2 = m)
    (hJ_reach : ∀ xq ∈ J, ReachablePair A M xq.2 m)
    (hJ_win : ∀ xq ∈ J, 𝔸.CanWin (A.AcceptsFrom xq.2) xq.1) :
    ∃ (e : (Fin nV × Fin k) → Fin nSig × (Fin nV × Fin k)) (σ : ValidStrat 𝔸),
      (∀ x, G.isEve x.1 = true → x.2 = m → 𝔸.E x (e x).1 (e x).2) ∧
      (∀ h x, x.2 = m → σ.val h x = e x) ∧
      (∀ xq ∈ J, ∀ (v : ℕ → Fin nV × Fin k) (c : ℕ → Fin nSig),
        v 0 = xq.1 →
        (∀ t, 𝔸.E (v t) (c t) (v (t + 1))) →
        (∀ t, G.isEve (v t).1 = true →
          (c t, v (t + 1)) = σ.val (List.ofFn fun i : Fin t => (v i.val, c i.val)) (v t)) →
        A.AcceptsFrom xq.2 c) := by
  classical
  by_cases hJ_nonempty : ∃ xq, xq ∈ J
  · rcases hJ_nonempty with ⟨⟨xStar, qStar⟩, hStar⟩
    rcases hWit qStar (hJ_reach (xStar, qStar) hStar) with ⟨W_wit⟩
    let 𝔐 := macroArena 𝔸 m W_wit J hJ_mem hJ_reach
    rcases W_wit.hPosVm (MacroV 𝔸 m J) 𝔐 with ⟨nxtM, hValM, hWinM⟩
    have hexPlan : ∀ (x : Fin nV × Fin k) (hx : x.2 = m),
        nxtM (.hub x hx) = (none, .planNode x hx (hValM (.hub x hx) rfl).2.choose) := by
      intro x hx
      have hv := hValM (.hub x hx) rfl
      exact Prod.ext hv.1 hv.2.choose_spec
    let sPlan : (x : Fin nV × Fin k) → x.2 = m → ValidStrat 𝔸 :=
      fun x hx => (hValM (.hub x hx) rfl).2.choose
    have hNxtHub : ∀ (x : Fin nV × Fin k) (hx : x.2 = m),
        nxtM (.hub x hx) = (none, .planNode x hx (sPlan x hx)) := hexPlan
    let dflt := 𝔸.defaultStrat
    let e : (Fin nV × Fin k) → Fin nSig × (Fin nV × Fin k) :=
      fun x => if hx : x.2 = m then (sPlan x hx).val [] x else dflt.val [] x
    let σ_fn : List ((Fin nV × Fin k) × Fin nSig) → (Fin nV × Fin k) →
        Fin nSig × (Fin nV × Fin k) := fun h u =>
      if hu : u.2 = m then
        (sPlan u hu).val [] u
      else
        match lastVisit m h with
        | some res => (sPlan res.x res.hx).val res.hist u
        | none => dflt.val h u
    have hσ_valid : ∀ h u, G.isEve u.1 = true → 𝔸.E u (σ_fn h u).1 (σ_fn h u).2 := by
      intro h u heve
      by_cases hu : u.2 = m
      · simp only [σ_fn, dif_pos hu]
        exact (sPlan u hu).property [] u heve
      · simp only [σ_fn, dif_neg hu]
        cases lastVisit m h with
        | some res => exact (sPlan res.x res.hx).property res.hist u heve
        | none => exact dflt.property h u heve
    let σ : ValidStrat 𝔸 := ⟨σ_fn, hσ_valid⟩
    -- Key unified excursion-step equation for `σ`
    have hσ_on_exc : ∀ (v : ℕ → Fin nV × Fin k) (c : ℕ → Fin nSig)
        (r : ℕ) (hr : (v r).2 = m) (i : ℕ),
        (∀ k, 0 < k → k ≤ i → (v (r + k)).2 ≠ m) →
        σ.val (List.ofFn fun idx : Fin (r + i) => (v idx.val, c idx.val)) (v (r + i)) =
          (sPlan (v r) hr).val (List.ofFn fun j : Fin i => (v (r + j.val), c (r + j.val))) (v (r + i)) := by
      intro v c r hr i hno
      cases i with
      | zero =>
        simp [σ, σ_fn, dif_pos hr]
      | succ i' =>
        have hv_ne : (v (r + (i' + 1))).2 ≠ m := hno (i' + 1) (by omega) le_rfl
        change σ_fn (List.ofFn fun idx : Fin (r + (i' + 1)) => (v idx.val, c idx.val)) (v (r + (i' + 1))) = _
        simp only [σ_fn, dif_neg hv_ne]
        rw [ofFn_add_append r (i' + 1) (fun idx => (v idx, c idx))]
        have hcons_ofFn : List.ofFn (fun j : Fin (i' + 1) => (v (r + j.val), c (r + j.val))) =
            (v r, c r) :: List.ofFn (fun j : Fin i' => (v (r + 1 + j.val), c (r + 1 + j.val))) := by
          rw [List.ofFn_succ]
          congr 1
          apply List.ext_getElem
          · simp
          · intro j hj _
            have hidx : r + (j + 1) = r + 1 + j := by omega
            simp only [List.getElem_ofFn, Fin.val_succ, hidx]
        have htl_none : ∀ w ∈ List.ofFn (fun j : Fin i' => (v (r + 1 + j.val), c (r + 1 + j.val))),
            w.1.2 ≠ m := by
          intro w hw
          rcases List.mem_ofFn.mp hw with ⟨j, rfl⟩
          have heq : r + 1 + j.val = r + (j.val + 1) := by omega
          rw [heq]
          exact hno (j.val + 1) (by omega) (by omega)
        have hlv : lastVisit m (List.ofFn (fun idx : Fin r => (v idx.val, c idx.val)) ++
            List.ofFn (fun j : Fin (i' + 1) => (v (r + j.val), c (r + j.val)))) =
            some ⟨v r, hr, List.ofFn (fun j : Fin (i' + 1) => (v (r + j.val), c (r + j.val)))⟩ := by
          rw [hcons_ofFn]
          exact lastVisit_append_of_some m _ _ (lastVisit_cons_of_none m (v r, c r) hr _ htl_none)
        rw [hlv]
    refine ⟨e, σ, ?_, ?_, ?_⟩
    · intro x heve hxm
      simp only [e, dif_pos hxm]
      exact (sPlan x hxm).property [] x heve
    · intro h x hxm
      simp [σ, σ_fn, e, dif_pos hxm]
    · rintro ⟨x₀, q₀⟩ hxq₀ v c hv0 hedge hcons
      have hEveStart : 𝔐.EveCanWin W_wit.Vm (.start x₀ q₀ hxq₀) :=
        macroArena_eveCanWin_start 𝔸 m W_wit J hJ_mem hJ_reach hJ_win x₀ q₀ hxq₀
      have hx₀ : x₀.2 = m := hJ_mem (x₀, q₀) hxq₀
      have hv0_m : (v 0).2 = m := by rw [hv0]; exact hx₀
      -- Claim (c): Split `(v, c)` into maximal excursions
      by_cases hInfVis : ∀ N : ℕ, ∃ t : ℕ, N < t ∧ (v t).2 = m
      · -- Infinitely many returns to `m`
        let nextVis : ℕ → ℕ := fun N =>
          @Nat.find (fun t => N < t ∧ (v t).2 = m) (Classical.decPred _) (hInfVis N)
        have hnext_spec : ∀ N, N < nextVis N ∧ (v (nextVis N)).2 = m :=
          fun N => @Nat.find_spec (fun t => N < t ∧ (v t).2 = m) (Classical.decPred _) (hInfVis N)
        have hnext_min : ∀ N s, N < s → s < nextVis N → (v s).2 ≠ m := by
          intro N s hs1 hs2 hsm
          exact @Nat.find_min (fun t => N < t ∧ (v t).2 = m) (Classical.decPred _) (hInfVis N) s hs2 ⟨hs1, hsm⟩
        let tau : ℕ → ℕ := Nat.rec 0 (fun _ prev => nextVis prev)
        have htau0 : tau 0 = 0 := rfl
        have htau_succ : ∀ r, tau (r + 1) = nextVis (tau r) := fun _ => rfl
        have htau_lt : ∀ r, tau r < tau (r + 1) := fun r => by rw [htau_succ]; exact (hnext_spec (tau r)).1
        have htau_m : ∀ r, (v (tau r)).2 = m := by
          intro r; cases r with
          | zero => exact hv0_m
          | succ r => rw [htau_succ]; exact (hnext_spec (tau r)).2
        let excSeq : (r : ℕ) → FinExc 𝔸 m (v (tau r)) (sPlan (v (tau r)) (htau_m r)) := fun r =>
          { len := tau (r + 1) - tau r
            hlen := by have := htau_lt r; omega
            v := fun i => v (tau r + i)
            c := fun i => c (tau r + i)
            hv0 := by simp
            hvend := by
              have heq : tau r + (tau (r + 1) - tau r) = tau (r + 1) := by have := htau_lt r; omega
              rw [heq]; exact htau_m (r + 1)
            hmid := by
              intro i hipos hilt
              rw [htau_succ] at hilt
              exact hnext_min (tau r) (tau r + i) (by omega) (by omega)
            hedge := fun i _ => by
              have hadd : tau r + i + 1 = tau r + (i + 1) := by omega
              rw [← hadd]; exact hedge (tau r + i)
            hcons := by
              intro i hilt heve
              have hadd : tau r + i + 1 = tau r + (i + 1) := by omega
              rw [← hadd, hcons (tau r + i) heve]
              apply hσ_on_exc v c (tau r) (htau_m r) i
              intro k hk1 hk2
              rw [htau_succ] at hilt
              exact hnext_min (tau r) (tau r + k) (by omega) (by omega) }
        -- Macro-play in `𝔐`
        let vMRoundInf : ℕ → ℕ → MacroV 𝔸 m J := fun r rem =>
          match rem with
          | 0 => .hub (v (tau r)) (htau_m r)
          | 1 => .planNode (v (tau r)) (htau_m r) (sPlan (v (tau r)) (htau_m r))
          | _ => .excNode (v (tau r)) (htau_m r) (sPlan (v (tau r)) (htau_m r)) (.fin (excSeq r))
        let vM : ℕ → MacroV 𝔸 m J
          | 0 => .start x₀ q₀ hxq₀
          | t + 1 => vMRoundInf (t / 3) (t % 3)
        let y : ℕ → Fin W_wit.nLam := fun k =>
          match k with
          | 0 => W_wit.encReset q₀ (hJ_reach (x₀, q₀) hxq₀)
          | r + 1 => W_wit.encCycle (excSeq r).word (excSeq r).word_ne_nil
              ((excSeq r).word_updList (htau_m r))
        let cM : ℕ → Option (Fin W_wit.nLam) := fun t =>
          if t % 3 = 0 then some (y (t / 3)) else none
        have hvM_1 : ∀ r, vM (3 * r + 1) = .hub (v (tau r)) (htau_m r) := by
          intro r
          have hd : (3 * r) / 3 = r := by omega
          have hm : (3 * r) % 3 = 0 := by omega
          change vMRoundInf ((3 * r) / 3) ((3 * r) % 3) = _
          rw [hd, hm]
          rfl
        have hvM_2 : ∀ r, vM (3 * r + 2) =
            .planNode (v (tau r)) (htau_m r) (sPlan (v (tau r)) (htau_m r)) := by
          intro r
          have hd : (3 * r + 1) / 3 = r := by omega
          have hm : (3 * r + 1) % 3 = 1 := by omega
          change vMRoundInf ((3 * r + 1) / 3) ((3 * r + 1) % 3) = _
          rw [hd, hm]
          rfl
        have hvM_3 : ∀ r, vM (3 * r + 3) =
            .excNode (v (tau r)) (htau_m r) (sPlan (v (tau r)) (htau_m r)) (.fin (excSeq r)) := by
          intro r
          have hd : (3 * r + 2) / 3 = r := by omega
          have hm : (3 * r + 2) % 3 = 2 := by omega
          change vMRoundInf ((3 * r + 2) / 3) ((3 * r + 2) % 3) = _
          rw [hd, hm]
          rfl
        have hedgeM : ∀ t, (vM t, cM t, vM (t + 1)) ∈ 𝔐.edges := by
          intro t
          change MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (vM t) (cM t) (vM (t + 1))
          by_cases ht0 : t = 0
          · subst ht0
            change MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (vM 0) (cM 0) (vM 1)
            have hv1 := hvM_1 0
            simp only [Nat.mul_zero, Nat.zero_add] at hv1
            have hx_eq : v (tau 0) = x₀ := by rw [htau0, hv0]
            rw [show vM 0 = .start x₀ q₀ hxq₀ from rfl, hv1]
            simp only [cM, Nat.zero_mod, ↓reduceIte, Nat.zero_div, y]
            exact ⟨rfl, hub_ext hx_eq⟩
          · let r := (t - 1) / 3
            have hrem : (t - 1) % 3 = 0 ∨ (t - 1) % 3 = 1 ∨ (t - 1) % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have ht_eq : t = 3 * r + 1 := by omega
              have ht1_eq : t + 1 = 3 * r + 2 := by omega
              rw [ht1_eq, ht_eq, hvM_1 r, hvM_2 r]
              have hc : cM (3 * r + 1) = none := by simp [cM]
              rw [hc]
              exact ⟨rfl, sPlan (v (tau r)) (htau_m r), rfl⟩
            · have ht_eq : t = 3 * r + 2 := by omega
              have ht1_eq : t + 1 = 3 * r + 3 := by omega
              rw [ht1_eq, ht_eq, hvM_2 r, hvM_3 r]
              have hc : cM (3 * r + 2) = none := by simp [cM]
              rw [hc]
              exact ⟨rfl, .fin (excSeq r), rfl⟩
            · have ht_eq : t = 3 * r + 3 := by omega
              have ht1_eq : t + 1 = 3 * (r + 1) + 1 := by omega
              rw [ht1_eq, ht_eq, hvM_3 r, hvM_1 (r + 1)]
              have hc : cM (3 * r + 3) = some (y (r + 1)) := by
                simp [cM, show (3 * r + 3) % 3 = 0 by omega, show (3 * r + 3) / 3 = r + 1 by omega]
              rw [hc]
              have hend_eq : v (tau (r + 1)) = (excSeq r).v (excSeq r).len := by
                show v (tau (r + 1)) = v (tau r + (tau (r + 1) - tau r))
                congr 1; have := htau_lt r; omega
              exact ⟨rfl, hub_ext hend_eq⟩
        have hconsM : ∀ t, 𝔐.isEve (vM t) = true → (cM t, vM (t + 1)) = nxtM (vM t) := by
          intro t heve
          change (macroArena 𝔸 m W_wit J hJ_mem hJ_reach).isEve (vM t) = true at heve
          by_cases ht0 : t = 0
          · subst ht0; simp [vM, macroArena] at heve
          · let r := (t - 1) / 3
            have hrem : (t - 1) % 3 = 0 ∨ (t - 1) % 3 = 1 ∨ (t - 1) % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have ht_eq : t = 3 * r + 1 := by omega
              have ht1_eq : t + 1 = 3 * r + 2 := by omega
              rw [ht1_eq, ht_eq, hvM_1 r, hvM_2 r, hNxtHub]
              simp [cM]
            · have ht_eq : t = 3 * r + 2 := by omega
              rw [ht_eq, hvM_2 r] at heve; simp [macroArena] at heve
            · have ht_eq : t = 3 * r + 3 := by omega
              rw [ht_eq, hvM_3 r] at heve; simp [macroArena] at heve
        have hprojM : IsEpsProj cM y := isEpsProj_of_mul3
          (fun r => by simp [cM, show (3 * r) / 3 = r by omega])
          (fun t ht => by simp [cM, ht])
        have hVm : W_wit.Vm y :=
          hWinM (.start x₀ q₀ hxq₀) hEveStart vM cM y rfl hedgeM hconsM hprojM
        have hAccConcat : A.AcceptsFrom q₀
            (concatStream (fun r => (excSeq r).word) (fun r => (excSeq r).word_ne_nil)) :=
          (W_wit.equiv_infCycles q₀ (hJ_reach (x₀, q₀) hxq₀)
            (fun r => (excSeq r).word) (fun r => (excSeq r).word_ne_nil)
            (fun r => (excSeq r).word_updList (htau_m r))
            y rfl (fun _ => rfl)).mp hVm
        have hcum_eq_tau : ∀ r, cumLen (fun i => (excSeq i).word) r = tau r := by
          intro r
          induction r with
          | zero => exact htau0.symm
          | succ r ih =>
            rw [cumLen, ih]
            simp only [FinExc.word, List.length_ofFn, excSeq]
            have := htau_lt r; omega
        have hconcat_eq_c :
            concatStream (fun r => (excSeq r).word) (fun r => (excSeq r).word_ne_nil) = c := by
          funext t
          rcases exists_cumLen_decomp (fun r => (excSeq r).word)
            (fun r => (excSeq r).word_ne_nil) t with ⟨r, j, hj, rfl⟩
          rw [concatStream_apply (fun r => (excSeq r).word) (fun r => (excSeq r).word_ne_nil) r j hj]
          rw [hcum_eq_tau r]
          simp only [FinExc.word, List.getElem_ofFn, excSeq]
        rwa [hconcat_eq_c] at hAccConcat
      · -- Finitely many returns to `m`
        simp only [not_forall, not_exists, not_and] at hInfVis
        rcases hInfVis with ⟨N, hNoAfter⟩
        rcases exists_fin_visits v m N hNoAfter N 0 (by omega) hv0_m with
          ⟨n, tau, htau0, htau_lt, htau_m, htau_mid, htau_end⟩
        let excFin : (i : Fin n) →
            FinExc 𝔸 m (v (tau i.val)) (sPlan (v (tau i.val)) (htau_m i.val (by omega))) := fun i =>
          { len := tau (i.val + 1) - tau i.val
            hlen := by have := htau_lt i.val i.isLt; omega
            v := fun j => v (tau i.val + j)
            c := fun j => c (tau i.val + j)
            hv0 := by simp
            hvend := by
              have heq : tau i.val + (tau (i.val + 1) - tau i.val) = tau (i.val + 1) := by
                have := htau_lt i.val i.isLt; omega
              rw [heq]; exact htau_m (i.val + 1) (by omega)
            hmid := fun j hjpos hjlt =>
              htau_mid i.val i.isLt (tau i.val + j) (by omega) (by omega)
            hedge := fun j _ => by
              have hadd : tau i.val + j + 1 = tau i.val + (j + 1) := by omega
              rw [← hadd]; exact hedge (tau i.val + j)
            hcons := fun j hjlt heve => by
              have hadd : tau i.val + j + 1 = tau i.val + (j + 1) := by omega
              rw [← hadd, hcons (tau i.val + j) heve]
              apply hσ_on_exc v c (tau i.val) (htau_m i.val (by omega)) j
              intro k hk1 hk2
              exact htau_mid i.val i.isLt (tau i.val + k) (by omega) (by omega) }
        let excInf : InfExc 𝔸 m (v (tau n)) (sPlan (v (tau n)) (htau_m n le_rfl)) :=
          { v := fun s => v (tau n + s)
            c := fun s => c (tau n + s)
            hv0 := by simp
            havoid := fun s hspos => htau_end (tau n + s) (by omega)
            hedge := fun s => by
              have hadd : tau n + s + 1 = tau n + (s + 1) := by omega
              rw [← hadd]; exact hedge (tau n + s)
            hcons := fun s heve => by
              have hadd : tau n + s + 1 = tau n + (s + 1) := by omega
              rw [← hadd, hcons (tau n + s) heve]
              apply hσ_on_exc v c (tau n) (htau_m n le_rfl) s
              intro k hk1 _
              exact htau_end (tau n + k) (by omega) }
        let vMRound : ℕ → ℕ → MacroV 𝔸 m J := fun r rem =>
          if hr : r < n then
            match rem with
            | 0 => .hub (v (tau r)) (htau_m r (by omega))
            | 1 => .planNode (v (tau r)) (htau_m r (by omega))
                (sPlan (v (tau r)) (htau_m r (by omega)))
            | _ => .excNode (v (tau r)) (htau_m r (by omega))
                (sPlan (v (tau r)) (htau_m r (by omega))) (.fin (excFin ⟨r, hr⟩))
          else if r = n then
            match rem with
            | 0 => .hub (v (tau n)) (htau_m n le_rfl)
            | 1 => .planNode (v (tau n)) (htau_m n le_rfl)
                (sPlan (v (tau n)) (htau_m n le_rfl))
            | _ => .excNode (v (tau n)) (htau_m n le_rfl)
                (sPlan (v (tau n)) (htau_m n le_rfl)) (.inf excInf)
          else
            match rem with
            | 0 => .bot0
            | 1 => .bot1
            | _ => .bot2
        let vM : ℕ → MacroV 𝔸 m J
          | 0 => .start x₀ q₀ hxq₀
          | t + 1 => vMRound (t / 3) (t % 3)
        let y : ℕ → Fin W_wit.nLam := fun k =>
          if hk0 : k = 0 then W_wit.encReset q₀ (hJ_reach (x₀, q₀) hxq₀)
          else if hkn : k - 1 < n then
            W_wit.encCycle (excFin ⟨k - 1, hkn⟩).word (excFin ⟨k - 1, hkn⟩).word_ne_nil
              ((excFin ⟨k - 1, hkn⟩).word_updList (htau_m (k - 1) (by omega)))
          else if k = n + 1 then
            W_wit.encInf excInf.c
          else
            W_wit.botLetter
        let cM : ℕ → Option (Fin W_wit.nLam) := fun t =>
          if t % 3 = 0 then some (y (t / 3)) else none
        have hvM_hub : ∀ r (hr : r ≤ n), vM (3 * r + 1) = .hub (v (tau r)) (htau_m r hr) := by
          intro r hr
          have hd : (3 * r) / 3 = r := by omega
          have hm : (3 * r) % 3 = 0 := by omega
          change vMRound ((3 * r) / 3) ((3 * r) % 3) = _
          rw [hd, hm]
          by_cases hr_lt : r < n
          · simp [vMRound, hr_lt]
          · have hr_eq : r = n := by omega
            subst hr_eq
            simp [vMRound]
        have hvM_plan : ∀ r (hr : r ≤ n), vM (3 * r + 2) =
            .planNode (v (tau r)) (htau_m r hr) (sPlan (v (tau r)) (htau_m r hr)) := by
          intro r hr
          have hd : (3 * r + 1) / 3 = r := by omega
          have hm : (3 * r + 1) % 3 = 1 := by omega
          change vMRound ((3 * r + 1) / 3) ((3 * r + 1) % 3) = _
          rw [hd, hm]
          by_cases hr_lt : r < n
          · simp [vMRound, hr_lt]
          · have hr_eq : r = n := by omega
            subst hr_eq
            simp [vMRound]
        have hvM_excFin : ∀ r (hr : r < n), vM (3 * r + 3) =
            .excNode (v (tau r)) (htau_m r (by omega))
              (sPlan (v (tau r)) (htau_m r (by omega))) (.fin (excFin ⟨r, hr⟩)) := by
          intro r hr
          have hd : (3 * r + 2) / 3 = r := by omega
          have hm : (3 * r + 2) % 3 = 2 := by omega
          change vMRound ((3 * r + 2) / 3) ((3 * r + 2) % 3) = _
          rw [hd, hm]
          simp [vMRound, hr]
        have hvM_excInf : vM (3 * n + 3) =
            .excNode (v (tau n)) (htau_m n le_rfl)
              (sPlan (v (tau n)) (htau_m n le_rfl)) (.inf excInf) := by
          have hd : (3 * n + 2) / 3 = n := by omega
          have hm : (3 * n + 2) % 3 = 2 := by omega
          change vMRound ((3 * n + 2) / 3) ((3 * n + 2) % 3) = _
          rw [hd, hm]
          simp [vMRound]
        have hvM_bot0 : ∀ r, n < r → vM (3 * r + 1) = .bot0 := by
          intro r hr
          have hd : (3 * r) / 3 = r := by omega
          have hm : (3 * r) % 3 = 0 := by omega
          change vMRound ((3 * r) / 3) ((3 * r) % 3) = _
          rw [hd, hm]
          simp [vMRound, show ¬ r < n by omega, show r ≠ n by omega]
        have hvM_bot1 : ∀ r, n < r → vM (3 * r + 2) = .bot1 := by
          intro r hr
          have hd : (3 * r + 1) / 3 = r := by omega
          have hm : (3 * r + 1) % 3 = 1 := by omega
          change vMRound ((3 * r + 1) / 3) ((3 * r + 1) % 3) = _
          rw [hd, hm]
          simp [vMRound, show ¬ r < n by omega, show r ≠ n by omega]
        have hvM_bot2 : ∀ r, n < r → vM (3 * r + 3) = .bot2 := by
          intro r hr
          have hd : (3 * r + 2) / 3 = r := by omega
          have hm : (3 * r + 2) % 3 = 2 := by omega
          change vMRound ((3 * r + 2) / 3) ((3 * r + 2) % 3) = _
          rw [hd, hm]
          simp [vMRound, show ¬ r < n by omega, show r ≠ n by omega]
        have hedgeM : ∀ t, (vM t, cM t, vM (t + 1)) ∈ 𝔐.edges := by
          intro t
          change MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (vM t) (cM t) (vM (t + 1))
          by_cases ht0 : t = 0
          · subst ht0
            change MacroEdge 𝔸 m W_wit J hJ_mem hJ_reach (vM 0) (cM 0) (vM 1)
            have hv1 := hvM_hub 0 (Nat.zero_le n)
            simp only [Nat.mul_zero, Nat.zero_add] at hv1
            have hx_eq : v (tau 0) = x₀ := by rw [htau0, hv0]
            rw [show vM 0 = .start x₀ q₀ hxq₀ from rfl, hv1]
            simp only [cM, Nat.zero_mod, ↓reduceIte, Nat.zero_div, y]
            exact ⟨rfl, hub_ext hx_eq⟩
          · let r := (t - 1) / 3
            have hrem : (t - 1) % 3 = 0 ∨ (t - 1) % 3 = 1 ∨ (t - 1) % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have ht_eq : t = 3 * r + 1 := by omega
              have ht1_eq : t + 1 = 3 * r + 2 := by omega
              have hc : cM (3 * r + 1) = none := by simp [cM]
              rw [ht1_eq, ht_eq, hc]
              by_cases hr : r ≤ n
              · rw [hvM_hub r hr, hvM_plan r hr]
                exact ⟨rfl, _, rfl⟩
              · rw [hvM_bot0 r (by omega), hvM_bot1 r (by omega)]
                exact ⟨rfl, rfl⟩
            · have ht_eq : t = 3 * r + 2 := by omega
              have ht1_eq : t + 1 = 3 * r + 3 := by omega
              have hc : cM (3 * r + 2) = none := by simp [cM]
              rw [ht1_eq, ht_eq, hc]
              by_cases hr_lt : r < n
              · rw [hvM_plan r (by omega), hvM_excFin r hr_lt]
                exact ⟨rfl, .fin (excFin ⟨r, hr_lt⟩), rfl⟩
              · by_cases hr_eq : r = n
                · rw [hr_eq, hvM_plan n le_rfl, hvM_excInf]
                  exact ⟨rfl, .inf excInf, rfl⟩
                · rw [hvM_bot1 r (by omega), hvM_bot2 r (by omega)]
                  exact ⟨rfl, rfl⟩
            · have ht_eq : t = 3 * r + 3 := by omega
              have ht1_eq : t + 1 = 3 * (r + 1) + 1 := by omega
              have hc : cM (3 * r + 3) = some (y (r + 1)) := by
                simp [cM, show (3 * r + 3) % 3 = 0 by omega, show (3 * r + 3) / 3 = r + 1 by omega]
              rw [ht1_eq, ht_eq, hc]
              by_cases hr_lt : r < n
              · rw [hvM_excFin r hr_lt, hvM_hub (r + 1) (by omega)]
                have hend_eq : v (tau (r + 1)) = (excFin ⟨r, hr_lt⟩).v (excFin ⟨r, hr_lt⟩).len := by
                  show v (tau (r + 1)) = v (tau r + (tau (r + 1) - tau r))
                  congr 1; have := htau_lt r hr_lt; omega
                refine ⟨?_, hub_ext hend_eq⟩
                simp [y, hr_lt]
              · by_cases hr_eq : r = n
                · rw [hr_eq, hvM_excInf, hvM_bot0 (n + 1) (by omega)]
                  refine ⟨?_, rfl⟩
                  simp [y]
                · rw [hvM_bot2 r (by omega), hvM_bot0 (r + 1) (by omega)]
                  refine ⟨?_, rfl⟩
                  simp [y, show ¬ r < n by omega, show r ≠ n by omega]
        have hconsM : ∀ t, 𝔐.isEve (vM t) = true → (cM t, vM (t + 1)) = nxtM (vM t) := by
          intro t heve
          change (macroArena 𝔸 m W_wit J hJ_mem hJ_reach).isEve (vM t) = true at heve
          by_cases ht0 : t = 0
          · subst ht0; simp [vM, macroArena] at heve
          · let r := (t - 1) / 3
            have hrem : (t - 1) % 3 = 0 ∨ (t - 1) % 3 = 1 ∨ (t - 1) % 3 = 2 := by omega
            rcases hrem with h0 | h1 | h2
            · have ht_eq : t = 3 * r + 1 := by omega
              have ht1_eq : t + 1 = 3 * r + 2 := by omega
              by_cases hr : r ≤ n
              · rw [ht1_eq, ht_eq, hvM_hub r hr, hvM_plan r hr, hNxtHub]
                simp [cM]
              · rw [ht_eq, hvM_bot0 r (by omega)] at heve
                simp [macroArena] at heve
            · have ht_eq : t = 3 * r + 2 := by omega
              by_cases hr : r ≤ n
              · rw [ht_eq, hvM_plan r hr] at heve; simp [macroArena] at heve
              · rw [ht_eq, hvM_bot1 r (by omega)] at heve; simp [macroArena] at heve
            · have ht_eq : t = 3 * r + 3 := by omega
              by_cases hr_lt : r < n
              · rw [ht_eq, hvM_excFin r hr_lt] at heve; simp [macroArena] at heve
              · by_cases hr_eq : r = n
                · rw [ht_eq, hr_eq, hvM_excInf] at heve; simp [macroArena] at heve
                · rw [ht_eq, hvM_bot2 r (by omega)] at heve; simp [macroArena] at heve
        have hprojM : IsEpsProj cM y := isEpsProj_of_mul3
          (fun r => by simp [cM, show (3 * r) / 3 = r by omega])
          (fun t ht => by simp [cM, ht])
        have hVm : W_wit.Vm y :=
          hWinM (.start x₀ q₀ hxq₀) hEveStart vM cM y rfl hedgeM hconsM hprojM
        have hy0 : y 0 = W_wit.encReset q₀ (hJ_reach (x₀, q₀) hxq₀) := by simp [y]
        have hy_fin : ∀ i : Fin n, y (i.val + 1) =
            W_wit.encCycle (excFin i).word (excFin i).word_ne_nil
              ((excFin i).word_updList (htau_m i.val (by omega))) := by
          intro i
          simp [y, i.isLt]
        have hy_inf : y (n + 1) = W_wit.encInf excInf.c := by simp [y]
        have hy_bot : ∀ r, n + 2 ≤ r → y r = W_wit.botLetter := by
          intro r hr
          simp [y, show r ≠ 0 by omega, show ¬ r - 1 < n by omega, show r ≠ n + 1 by omega]
        have hAccPrep : A.AcceptsFrom q₀
            (prependList ((List.ofFn fun i : Fin n => (excFin i).word).flatten) excInf.c) :=
          (W_wit.equiv_finCyclesInf q₀ (hJ_reach (x₀, q₀) hxq₀) n
            (fun i => (excFin i).word) (fun i => (excFin i).word_ne_nil)
            (fun i => (excFin i).word_updList (htau_m i.val (by omega)))
            excInf.c y hy0 hy_fin hy_inf hy_bot).mp hVm
        have hflat : (List.ofFn fun i : Fin n => (excFin i).word).flatten =
            List.ofFn (fun t : Fin (tau n) => c t.val) :=
          flatten_ofFn_blocks c tau htau0 n (fun i hi => le_of_lt (htau_lt i hi))
        rw [hflat, show excInf.c = (fun s => c (tau n + s)) from rfl,
          prependList_ofFn_self (tau n) c] at hAccPrep
        exact hAccPrep
  · -- `J = ∅`: pick default outgoing edges from `𝔸.defaultStrat`
    let dflt := 𝔸.defaultStrat
    refine ⟨fun x => dflt.val [] x, ⟨fun _ x => dflt.val [] x, fun _ x hx => dflt.property [] x hx⟩,
      fun x hx _ => dflt.property [] x hx, fun _ _ _ => rfl, ?_⟩
    intro xq hxq
    exact absurd ⟨xq, hxq⟩ hJ_nonempty

end Lemma5

/-! ### Section 5: Step 4 — Memory-State-by-Memory-State Induction (Theorem A) -/

section TheoremA

private def initSubarena {nV nSig k : ℕ} (G : FinArena nV nSig) (M : ChromaticMem k nSig) :
    TypedSubarena G M where
  E x c y := (x.1, c, y.1) ∈ G.edges ∧ y.2 = M.upd x.2 c
  sub_G _ _ _ h := h
  noDeadEnd x := by
    rcases G.noDeadEnd x.1 with ⟨c, v', hv'⟩
    exact ⟨c, (v', M.upd x.2 c), hv', rfl⟩
  adamFull _ _ _ _ hg hm := ⟨hg, hm⟩

private lemma initSubarena_canWin {nV nSig k nQ d : ℕ} (G : FinArena nV nSig)
    (M : ChromaticMem k nSig) (A : DetParityAut nQ nSig d) (v₀ : Fin nV)
    (hWinG : EveCanWin G A.Accepts v₀) :
    (initSubarena G M).CanWin (A.AcceptsFrom A.qInit) (v₀, M.mInit) := by
  rcases hWinG with ⟨stratG, hValG, hWin⟩
  let σ₀ : ValidStrat (initSubarena G M) :=
    ⟨fun h x =>
      let cv := stratG (h.map fun xc => (xc.1.1, xc.2)) x.1
      (cv.1, (cv.2, M.upd x.2 cv.1)),
     fun h x hx => ⟨hValG (h.map fun xc => (xc.1.1, xc.2)) x.1 hx, rfl⟩⟩
  refine ⟨σ₀, ?_⟩
  intro v c hv0 hedge hcons
  simp only [DetParityAut.acceptsFrom_qInit]
  apply hWin (fun t => (v t).1) c (congrArg Prod.fst hv0) (fun t => (hedge t).1)
  intro t heve
  have hc := hcons t heve
  have hmap : ((List.ofFn fun i : Fin t => (v i.val, c i.val)).map fun xc => (xc.1.1, xc.2)) =
      List.ofFn (fun i : Fin t => ((v i.val).1, c i.val)) := by
    simp [List.map_ofFn, Function.comp_def]
  simp only [σ₀, hmap] at hc
  rcases Prod.mk.inj hc with ⟨hc1, hc2⟩
  exact Prod.ext hc1 (congrArg Prod.fst hc2)

private def firstVisitDrop {nV nSig k : ℕ} (m : Fin k) :
    List ((Fin nV × Fin k) × Fin nSig) → Option (List ((Fin nV × Fin k) × Fin nSig))
  | [] => none
  | vc :: tl =>
    if vc.1.2 = m then some (vc :: tl) else firstVisitDrop m tl

private lemma firstVisitDrop_eq_none {nV nSig k : ℕ} (m : Fin k) :
    ∀ l : List ((Fin nV × Fin k) × Fin nSig),
      (∀ vc ∈ l, vc.1.2 ≠ m) → firstVisitDrop m l = none
  | [], _ => rfl
  | vc :: tl, hall => by
    have hvc : vc.1.2 ≠ m := hall vc List.mem_cons_self
    simp [firstVisitDrop, hvc, firstVisitDrop_eq_none m tl (fun w hw => hall w (List.mem_cons_of_mem vc hw))]

private lemma firstVisitDrop_append_of_none {nV nSig k : ℕ} (m : Fin k)
    (l₁ l₂ : List ((Fin nV × Fin k) × Fin nSig))
    (h₁ : ∀ vc ∈ l₁, vc.1.2 ≠ m) :
    firstVisitDrop m (l₁ ++ l₂) = firstVisitDrop m l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih =>
    have ha : a.1.2 ≠ m := h₁ a List.mem_cons_self
    simp [firstVisitDrop, ha, ih (fun w hw => h₁ w (List.mem_cons_of_mem a hw))]

theorem vandenhove_of_cycleWitnessBuilder
    (hBuild : ∀ {nQ nSig d k : ℕ} (A : DetParityAut nQ nSig d) (M : ChromaticMem k nSig),
      0 < d → 0 < nSig →
      (∀ nV (G : FinArena nV nSig), (∀ v, G.isEve v = true) → M.SufficesOn G A.Accepts) →
      ∀ (qStar : Fin nQ) (m : Fin k), ReachablePair A M qStar m →
        Nonempty (CycleAlphabetWitness A M m)) :
    VandenhoveConj912 := by
  intro nSig k W M hnSig hReg h1PW nV G
  rcases hReg with ⟨nQ, d, A, hd, hWA⟩
  have h1PA : ∀ nV' (G' : FinArena nV' nSig), (∀ v, G'.isEve v = true) →
      M.SufficesOn G' A.Accepts := by
    intro nV' G' hEve'
    rcases h1PW nV' G' hEve' with ⟨nxt', hVal', hWin'⟩
    refine ⟨nxt', hVal', fun v₀ hCanWin v c hv0 hedge hcons => ?_⟩
    have hCanWinW : EveCanWin G' W v₀ := by
      rcases hCanWin with ⟨st, hstVal, hstWin⟩
      exact ⟨st, hstVal, fun v' c' h0 he hc => (hWA c').mpr (hstWin v' c' h0 he hc)⟩
    exact (hWA c).mp (hWin' v₀ hCanWinW v c hv0 hedge hcons)
  -- State-by-state induction `j = 0 .. k`
  have hInd : ∀ j : ℕ, j ≤ k →
      ∃ 𝔸 : TypedSubarena G M,
        (∀ x c₁ y₁ c₂ y₂, G.isEve x.1 = true → x.2.val < j →
          𝔸.E x c₁ y₁ → 𝔸.E x c₂ y₂ → (c₁, y₁) = (c₂, y₂)) ∧
        (∀ v₀ : Fin nV, EveCanWin G A.Accepts v₀ →
          𝔸.CanWin (A.AcceptsFrom A.qInit) (v₀, M.mInit)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨initSubarena G M, ?_, fun v₀ hWin => initSubarena_canWin G M A v₀ hWin⟩
      intro _ _ _ _ _ _ hlt
      omega
    | succ j ih =>
      intro hjk
      rcases ih (by omega) with ⟨𝔸, hUniq, hWinInit⟩
      let m : Fin k := ⟨j, hjk⟩
      let J : Set ((Fin nV × Fin k) × Fin nQ) :=
        { xq | xq.1.2 = m ∧ ReachablePair A M xq.2 m ∧ 𝔸.CanWin (A.AcceptsFrom xq.2) xq.1 }
      rcases prune_one_memState 𝔸 m
          (fun qStar hReach => hBuild A M hd hnSig h1PA qStar m hReach)
          J (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2) with
        ⟨e, σ_m, heValid, hσ_at_m, hσ_win⟩
      let 𝔸' : TypedSubarena G M :=
        { E := fun x c y =>
            if G.isEve x.1 = true ∧ x.2 = m then (c, y) = e x else 𝔸.E x c y
          sub_G := fun x c y hE => by
            split_ifs at hE with hcond
            · rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
              exact 𝔸.sub_G x (e x).1 (e x).2 (heValid x hcond.1 hcond.2)
            · exact 𝔸.sub_G x c y hE
          noDeadEnd := fun x => by
            by_cases hcond : G.isEve x.1 = true ∧ x.2 = m
            · exact ⟨(e x).1, (e x).2, by simp [hcond]⟩
            · rcases 𝔸.noDeadEnd x with ⟨c, y, hxy⟩
              exact ⟨c, y, by simp [hcond, hxy]⟩
          adamFull := fun x c y hadam hg hm => by
            have hcond : ¬ (G.isEve x.1 = true ∧ x.2 = m) := by simp [hadam]
            simp only [if_neg hcond]
            exact 𝔸.adamFull x c y hadam hg hm }
      have hSub : ∀ x c y, 𝔸'.E x c y → 𝔸.E x c y := by
        intro x c y hE
        dsimp only [𝔸'] at hE
        split_ifs at hE with hcond
        · rcases Prod.mk.inj hE with ⟨rfl, rfl⟩
          exact heValid x hcond.1 hcond.2
        · exact hE
      have hσ_m_in_𝔸' : ∀ h x, G.isEve x.1 = true → 𝔸'.E x (σ_m.val h x).1 (σ_m.val h x).2 := by
        intro h x heve
        dsimp only [𝔸']
        split_ifs with hcond
        · exact hσ_at_m h x hcond.2
        · exact σ_m.property h x heve
      refine ⟨𝔸', ?_, ?_⟩
      · -- `uniqueEve` up to `j + 1`
        intro x c₁ y₁ c₂ y₂ heve hlt h1 h2
        by_cases hxm : x.2 = m
        · have hcond : G.isEve x.1 = true ∧ x.2 = m := ⟨heve, hxm⟩
          dsimp only [𝔸'] at h1 h2
          rw [if_pos hcond] at h1 h2
          exact h1.trans h2.symm
        · have hne_val : x.2.val ≠ j := fun hv => hxm (Fin.ext hv)
          have hcond : ¬ (G.isEve x.1 = true ∧ x.2 = m) := fun hc => hxm hc.2
          dsimp only [𝔸'] at h1 h2
          rw [if_neg hcond] at h1 h2
          exact hUniq x c₁ y₁ c₂ y₂ heve (by omega) h1 h2
      · -- `winInit` in `𝔸'` via first-visit switch `σ_init → σ_m`
        intro v₀ hEveG
        rcases hWinInit v₀ hEveG with ⟨σ_init, hσ_init_win⟩
        let switchFn : List ((Fin nV × Fin k) × Fin nSig) → (Fin nV × Fin k) →
            Fin nSig × (Fin nV × Fin k) := fun h u =>
          match firstVisitDrop m h with
          | some h_suf => σ_m.val h_suf u
          | none =>
            if u.2 = m then σ_m.val [] u else σ_init.val h u
        have hSwitchValid : ∀ h u, G.isEve u.1 = true →
            𝔸'.E u (switchFn h u).1 (switchFn h u).2 := by
          intro h u heve
          dsimp only [switchFn]
          cases hdrop : firstVisitDrop m h with
          | some h_suf => exact hσ_m_in_𝔸' h_suf u heve
          | none =>
            by_cases hum : u.2 = m
            · rw [if_pos hum]
              exact hσ_m_in_𝔸' [] u heve
            · rw [if_neg hum]
              have hcond : ¬ (G.isEve u.1 = true ∧ u.2 = m) := fun hc => hum hc.2
              dsimp only [𝔸']
              rw [if_neg hcond]
              exact σ_init.property h u heve
        refine ⟨⟨switchFn, hSwitchValid⟩, ?_⟩
        intro v c hv0 hedge' hcons'
        have hedge : ∀ t, 𝔸.E (v t) (c t) (v (t + 1)) := fun t => hSub _ _ _ (hedge' t)
        let Pvis : ℕ → Prop := fun t => (v t).2 = m
        by_cases hVis : ∃ t, Pvis t
        · let tStar := @Nat.find Pvis (Classical.decPred Pvis) hVis
          have htStar_m : (v tStar).2 = m := @Nat.find_spec Pvis (Classical.decPred Pvis) hVis
          have htStar_min : ∀ i < tStar, (v i).2 ≠ m :=
            fun i hi => @Nat.find_min Pvis (Classical.decPred Pvis) hVis i hi
          let uPref : List (Fin nSig) := List.ofFn fun i : Fin tStar => c i.val
          let qStar : Fin nQ := A.stepList A.qInit uPref
          -- Prefix `[0..tStar)` never visits `m`, so `(v, c)` followed `σ_init` on `[0, tStar)`
          have hNoVisBefore : ∀ t < tStar,
              firstVisitDrop m (List.ofFn fun i : Fin t => (v i.val, c i.val)) = none := by
            intro t ht
            apply firstVisitDrop_eq_none
            intro vc hvc
            rcases List.mem_ofFn.mp hvc with ⟨i, rfl⟩
            exact htStar_min i.val (by omega)
          have hReachStar : ReachablePair A M qStar m := by
            refine ⟨uPref, rfl, ?_⟩
            have h0m : (v 0).2 = M.mInit := congrArg Prod.snd hv0
            rw [← h0m, 𝔸.updList_ofFn_eq tStar (fun i _ => hedge i)]
            exact htStar_m
          -- Residual strategy of `σ_init` after `(v 0..tStar-1)` witnesses `(v tStar, qStar) ∈ J`
          have hCanWinStar : 𝔸.CanWin (A.AcceptsFrom qStar) (v tStar) := by
            let hPref := List.ofFn fun i : Fin tStar => (v i.val, c i.val)
            refine ⟨σ_init.shift hPref, ?_⟩
            intro v' c' hv'0 hedge_suf hcons_suf
            let pairFull : ℕ → (Fin nV × Fin k) × Fin nSig :=
              prependList hPref (fun s => (v' s, c' s))
            let vFull : ℕ → Fin nV × Fin k := fun t => (pairFull t).1
            let cFull : ℕ → Fin nSig := fun t => (pairFull t).2
            have hp_lt : ∀ t (ht : t < tStar), pairFull t = (v t, c t) := by
              intro t ht
              simp [pairFull, hPref, prependList, ht]
            have hp_ge : ∀ s : ℕ, pairFull (tStar + s) = (v' s, c' s) := by
              intro s
              simp only [pairFull, hPref, prependList, List.length_ofFn]
              have hnot : ¬ (tStar + s < tStar) := by omega
              have hsub : tStar + s - tStar = s := by omega
              rw [dif_neg hnot, hsub]
            have hvFull0 : vFull 0 = (v₀, M.mInit) := by
              by_cases ht0 : 0 < tStar
              · rw [show vFull 0 = (pairFull 0).1 from rfl, hp_lt 0 ht0, hv0]
              · have ht_zero : tStar = 0 := by omega
                have h := congrArg Prod.fst (hp_ge 0)
                rw [ht_zero, Nat.zero_add] at h
                rw [show vFull 0 = (pairFull 0).1 from rfl, h, hv'0, ht_zero, hv0]
            have hedgeFull : ∀ t, 𝔸.E (vFull t) (cFull t) (vFull (t + 1)) := by
              intro t
              by_cases ht : t < tStar
              · rw [show vFull t = (pairFull t).1 from rfl,
                    show cFull t = (pairFull t).2 from rfl, hp_lt t ht]
                by_cases ht1 : t + 1 < tStar
                · rw [show vFull (t + 1) = (pairFull (t + 1)).1 from rfl, hp_lt (t + 1) ht1]
                  exact hedge t
                · have hteq : t + 1 = tStar + 0 := by omega
                  rw [show vFull (t + 1) = (pairFull (t + 1)).1 from rfl, hteq, hp_ge 0,
                    hv'0, show tStar = t + 1 by omega]
                  exact hedge t
              · let s := t - tStar
                have hts : t = tStar + s := by omega
                have hts1 : t + 1 = tStar + (s + 1) := by omega
                rw [show vFull t = (pairFull t).1 from rfl,
                    show cFull t = (pairFull t).2 from rfl,
                    show vFull (t + 1) = (pairFull (t + 1)).1 from rfl,
                    hts1, hts, hp_ge s, hp_ge (s + 1)]
                exact hedge_suf s
            have hconsFull : ∀ t, G.isEve (vFull t).1 = true →
                (cFull t, vFull (t + 1)) =
                  σ_init.val (List.ofFn fun i : Fin t => (vFull i.val, cFull i.val)) (vFull t) := by
              intro t heve
              by_cases ht : t < tStar
              · have hcur := hp_lt t ht
                have hv_cur : vFull t = v t := congrArg Prod.fst hcur
                have hc_cur : cFull t = c t := congrArg Prod.snd hcur
                have hv_nxt : vFull (t + 1) = v (t + 1) := by
                  by_cases ht1 : t + 1 < tStar
                  · exact congrArg Prod.fst (hp_lt (t + 1) ht1)
                  · have hteq : t + 1 = tStar + 0 := by omega
                    rw [show vFull (t + 1) = (pairFull (t + 1)).1 from rfl, hteq, hp_ge 0, hv'0]
                    exact congrArg v (by omega)
                have hhist_eq : List.ofFn (fun i : Fin t => (vFull i.val, cFull i.val)) =
                    List.ofFn (fun i : Fin t => (v i.val, c i.val)) := by
                  apply List.ext_getElem
                  · simp
                  · intro i hi _
                    simp only [List.length_ofFn] at hi
                    simp only [List.getElem_ofFn]
                    exact hp_lt i (by omega)
                rw [hv_cur] at heve
                have hc_orig := hcons' t heve
                simp only [switchFn, hNoVisBefore t ht, if_neg (htStar_min t ht)] at hc_orig
                rw [hc_cur, hv_nxt, hv_cur, hhist_eq]
                exact hc_orig
              · let s := t - tStar
                have hts : t = tStar + s := by omega
                have hcur := hp_ge s
                have hnxt := hp_ge (s + 1)
                have hv_cur : vFull t = v' s := by rw [hts]; exact congrArg Prod.fst hcur
                have hc_cur : cFull t = c' s := by rw [hts]; exact congrArg Prod.snd hcur
                have hv_nxt : vFull (t + 1) = v' (s + 1) := by
                  have hts1 : t + 1 = tStar + (s + 1) := by omega
                  rw [hts1]; exact congrArg Prod.fst hnxt
                have hhist_eq : List.ofFn (fun i : Fin t => (vFull i.val, cFull i.val)) =
                    hPref ++ List.ofFn (fun i : Fin s => (v' i.val, c' i.val)) := by
                  rw [hts]
                  change List.ofFn (fun i : Fin (tStar + s) => pairFull i.val) = _
                  have hlen : hPref.length = tStar := by simp [hPref]
                  rw [← hlen]
                  exact ofFn_prependList_add hPref (fun k => (v' k, c' k)) s
                rw [hv_cur] at heve
                rw [hc_cur, hv_nxt, hv_cur, hhist_eq]
                exact hcons_suf s heve
            have hAccFull : A.AcceptsFrom A.qInit cFull :=
              hσ_init_win vFull cFull hvFull0 hedgeFull hconsFull
            have hcFull_eq : cFull = prependList uPref c' := by
              funext t
              change Prod.snd (prependList hPref (fun s => (v' s, c' s)) t) = _
              rw [prependList_map hPref (fun s => (v' s, c' s)) Prod.snd t]
              have hmap : hPref.map Prod.snd = uPref := by
                simp [hPref, uPref, List.map_ofFn, Function.comp_def]
              rw [hmap]
            rw [hcFull_eq, A.acceptsFrom_prependList] at hAccFull
            exact hAccFull
          have hinJ : (v tStar, qStar) ∈ J := ⟨htStar_m, hReachStar, hCanWinStar⟩
          -- Suffix `(v (tStar + ·), c (tStar + ·))` is `σ_m`-consistent
          let vSuf : ℕ → Fin nV × Fin k := fun s => v (tStar + s)
          let cSuf : ℕ → Fin nSig := fun s => c (tStar + s)
          have hconsSuf : ∀ s, G.isEve (vSuf s).1 = true →
              (cSuf s, vSuf (s + 1)) =
                σ_m.val (List.ofFn fun j : Fin s => (vSuf j.val, cSuf j.val)) (vSuf s) := by
            intro s heve
            have hc_orig := hcons' (tStar + s) heve
            have hadd : tStar + s + 1 = tStar + (s + 1) := by omega
            rw [hadd] at hc_orig
            cases s with
            | zero =>
              simp only [Nat.add_zero] at hc_orig
              have hdrop0 : firstVisitDrop m (List.ofFn fun i : Fin tStar => (v i.val, c i.val)) = none := by
                apply firstVisitDrop_eq_none
                intro vc hvc
                rcases List.mem_ofFn.mp hvc with ⟨i, rfl⟩
                exact htStar_min i.val i.isLt
              simpa [switchFn, hdrop0, if_pos htStar_m, vSuf, cSuf] using hc_orig
            | succ s' =>
              have hsplit := ofFn_add_append tStar (s' + 1) (fun idx => (v idx, c idx))
              have hnone1 : ∀ vc ∈ List.ofFn (fun i : Fin tStar => (v i.val, c i.val)),
                  vc.1.2 ≠ m := by
                intro vc hvc
                rcases List.mem_ofFn.mp hvc with ⟨i, rfl⟩
                exact htStar_min i.val i.isLt
              have hcons2 : List.ofFn (fun j : Fin (s' + 1) => (v (tStar + j.val), c (tStar + j.val))) =
                  (v tStar, c tStar) ::
                    List.ofFn (fun j : Fin s' => (v (tStar + 1 + j.val), c (tStar + 1 + j.val))) := by
                rw [List.ofFn_succ]
                congr 1
                apply List.ext_getElem
                · simp
                · intro j hj _
                  have hidx : tStar + (j + 1) = tStar + 1 + j := by omega
                  simp only [List.getElem_ofFn, Fin.val_succ, hidx]
              have hdrop : firstVisitDrop m
                  (List.ofFn fun idx : Fin (tStar + (s' + 1)) => (v idx.val, c idx.val)) =
                  some (List.ofFn fun j : Fin (s' + 1) => (vSuf j.val, cSuf j.val)) := by
                rw [hsplit, firstVisitDrop_append_of_none m _ _ hnone1, hcons2]
                simp [firstVisitDrop, htStar_m, ← hcons2]
              change (c (tStar + (s' + 1)), v (tStar + (s' + 1 + 1))) =
                switchFn (List.ofFn fun idx : Fin (tStar + (s' + 1)) => (v idx.val, c idx.val))
                  (v (tStar + (s' + 1))) at hc_orig
              dsimp only [switchFn] at hc_orig
              rw [hdrop] at hc_orig
              exact hc_orig
          have hAccSuf : A.AcceptsFrom qStar cSuf :=
            hσ_win (v tStar, qStar) hinJ vSuf cSuf rfl
              (fun s => by
                change 𝔸.E (v (tStar + s)) (c (tStar + s)) (v (tStar + (s + 1)))
                have hadd : tStar + s + 1 = tStar + (s + 1) := by omega
                rw [← hadd]; exact hedge (tStar + s))
              hconsSuf
          have hc_eq : c = prependList uPref cSuf := (prependList_ofFn_self tStar c).symm
          rw [hc_eq, A.acceptsFrom_prependList]
          exact hAccSuf
        · -- Never visits `m`: play followed `σ_init` everywhere
          have hNoVis : ∀ t, (v t).2 ≠ m := fun t ht => hVis ⟨t, ht⟩
          apply hσ_init_win v c hv0 hedge
          intro t heve
          have hc_orig := hcons' t heve
          have hdrop : firstVisitDrop m (List.ofFn fun i : Fin t => (v i.val, c i.val)) = none := by
            apply firstVisitDrop_eq_none
            intro vc hvc
            rcases List.mem_ofFn.mp hvc with ⟨i, rfl⟩
            exact hNoVis i.val
          simpa [switchFn, hdrop, if_neg (hNoVis t)] using hc_orig
  -- Extract chromatic strategy `nxt` at `j = k`
  rcases hInd k le_rfl with ⟨𝔸_k, hUniq_k, hWin_k⟩
  classical
  let pick : Fin nV → Fin k → Fin nSig × (Fin nV × Fin k) := fun u m =>
    ((𝔸_k.noDeadEnd (u, m)).choose, (𝔸_k.noDeadEnd (u, m)).choose_spec.choose)
  have hPickE : ∀ u m, 𝔸_k.E (u, m) (pick u m).1 (pick u m).2 :=
    fun u m => (𝔸_k.noDeadEnd (u, m)).choose_spec.choose_spec
  let nxt : Fin nV → Fin k → Fin nSig × Fin nV := fun u m =>
    ((pick u m).1, (pick u m).2.1)
  refine ⟨nxt, ?_, ?_⟩
  · intro u m _
    exact (𝔸_k.sub_G (u, m) (pick u m).1 (pick u m).2 (hPickE u m)).1
  · intro v₀ hEveW v c hv0 hedgeG hconsNxt
    have hEveA : EveCanWin G A.Accepts v₀ := by
      rcases hEveW with ⟨st, hstVal, hstWin⟩
      exact ⟨st, hstVal, fun v' c' h0 he hc => (hWA c').mp (hstWin v' c' h0 he hc)⟩
    rcases hWin_k v₀ hEveA with ⟨σ_k, hσ_k_win⟩
    let x : ℕ → Fin nV × Fin k := fun t => (v t, M.run c t)
    have hx_edge : ∀ t, 𝔸_k.E (x t) (c t) (x (t + 1)) := by
      intro t
      by_cases heve : G.isEve (v t) = true
      · have hcn := hconsNxt t heve
        rcases Prod.mk.inj hcn with ⟨hc_eq, hv_eq⟩
        have hp : 𝔸_k.E (x t) (pick (v t) (M.run c t)).1 (pick (v t) (M.run c t)).2 :=
          hPickE (v t) (M.run c t)
        have hupd := (𝔸_k.sub_G (v t, M.run c t) (pick (v t) (M.run c t)).1
          (pick (v t) (M.run c t)).2 (hPickE (v t) (M.run c t))).2
        have hy_eq : (pick (v t) (M.run c t)).2 = x (t + 1) := by
          refine Prod.ext hv_eq.symm ?_
          simp only [x, ChromaticMem.run]
          rw [hupd, ← hc_eq]
        rwa [← hc_eq, hy_eq] at hp
      · have hfalse : G.isEve (v t) = false := Bool.eq_false_iff.mpr heve
        exact 𝔸_k.adamFull (x t) (c t) (x (t + 1)) hfalse (hedgeG t) rfl
    have hx_cons : ∀ t, G.isEve (x t).1 = true →
        (c t, x (t + 1)) = σ_k.val (List.ofFn fun i : Fin t => (x i.val, c i.val)) (x t) := by
      intro t heve
      exact hUniq_k (x t) (c t) (x (t + 1))
        (σ_k.val (List.ofFn fun i : Fin t => (x i.val, c i.val)) (x t)).1
        (σ_k.val (List.ofFn fun i : Fin t => (x i.val, c i.val)) (x t)).2
        heve (x t).2.isLt (hx_edge t)
        (σ_k.property (List.ofFn fun i : Fin t => (x i.val, c i.val)) (x t) heve)
    have hAcc : A.AcceptsFrom A.qInit c :=
      hσ_k_win x c (Prod.ext hv0 rfl) hx_edge hx_cons
    exact (hWA c).mpr ((A.acceptsFrom_qInit c).mp hAcc)

theorem not_question2_of_vandenhove (hVan : VandenhoveConj912) :
    ¬ CasaresOhlmannQuestion2 := by
  rintro ⟨nSig, k, W, hnSig, hReg, ⟨M, h1P⟩, hNot2P⟩
  exact hNot2P ⟨M, hVan nSig k W M hnSig hReg h1P⟩

end TheoremA

end ModBScope

/-! ## Final Glue: Exported Target Theorems Matching `Challenge.lean` -/

theorem vandenhoveConj912_of_co24 (hCO24 : CO24PositionalLift) : VandenhoveConj912 :=
  vandenhove_of_cycleWitnessBuilder (fun A M hd hnSig h1P qStar m hReach =>
    build_cycleAlphabetWitness A M hd hnSig hCO24 h1P qStar m hReach)

theorem not_casaresOhlmannQuestion2_of_co24 (hCO24 : CO24PositionalLift) : ¬ CasaresOhlmannQuestion2 :=
  not_question2_of_vandenhove (vandenhoveConj912_of_co24 hCO24)

end CasaresOhlmann250205840Q2

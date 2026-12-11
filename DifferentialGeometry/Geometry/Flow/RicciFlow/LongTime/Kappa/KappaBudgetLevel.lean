module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineEndToEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaBlockBarrier
public import DifferentialGeometry.Analysis.Asymptotics.ExponentialBounds
import all Mathlib.Data.Nat.Find

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def budgetPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 ≤ p.2)

theorem mem_budgetPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ budgetPairs n ↔ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  unfold budgetPairs
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

theorem budgetPairs_nonempty (n : ℕ) : (budgetPairs n).Nonempty :=
  ⟨(0, 0), mem_budgetPairs.mpr ⟨le_rfl, Nat.zero_le n⟩⟩

theorem budgetPairs_mono {n n' : ℕ} (h : n ≤ n') :
    budgetPairs n ⊆ budgetPairs n' := fun p hp => by
  rw [mem_budgetPairs] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

def budgetSeq (β : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  1 / 4 * min ((1 / 2 : ℝ) ^ n)
    ((budgetPairs n).inf' (budgetPairs_nonempty n) (fun p => β p.1 p.2))

theorem budgetSeq_pos {β : ℕ → ℕ → ℝ} (hβ : ∀ j ℓ, 0 < β j ℓ) (n : ℕ) :
    0 < budgetSeq β n := by
  have h1 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h2 : 0 < (budgetPairs n).inf' (budgetPairs_nonempty n) (fun p => β p.1 p.2) :=
    (Finset.lt_inf'_iff _).mpr fun p _ => hβ p.1 p.2
  exact mul_pos (by norm_num) (lt_min h1 h2)

theorem budgetSeq_antitone (β : ℕ → ℕ → ℝ) : Antitone (budgetSeq β) := by
  intro n n' h
  unfold budgetSeq
  refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (by norm_num)
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · exact Finset.inf'_mono _ (budgetPairs_mono h) _

theorem budgetSeq_le_pow (β : ℕ → ℕ → ℝ) (n : ℕ) :
    budgetSeq β n ≤ (1 / 2 : ℝ) ^ n / 4 := by
  unfold budgetSeq
  have := min_le_left ((1 / 2 : ℝ) ^ n)
    ((budgetPairs n).inf' (budgetPairs_nonempty n) (fun p => β p.1 p.2))
  linarith

theorem budgetSeq_le (β : ℕ → ℕ → ℝ) {j ℓ n : ℕ} (hjℓ : j ≤ ℓ) (hℓn : ℓ ≤ n) :
    budgetSeq β n ≤ β j ℓ / 4 := by
  unfold budgetSeq
  have hmem : (j, ℓ) ∈ budgetPairs n := mem_budgetPairs.mpr ⟨hjℓ, hℓn⟩
  have h : (budgetPairs n).inf' (budgetPairs_nonempty n) (fun p => β p.1 p.2) ≤
      β j ℓ := Finset.inf'_le (fun p : ℕ × ℕ => β p.1 p.2) hmem
  have h2 := min_le_right ((1 / 2 : ℝ) ^ n)
    ((budgetPairs n).inf' (budgetPairs_nonempty n) (fun p => β p.1 p.2))
  linarith

theorem budgetSeq_tendsto {β : ℕ → ℕ → ℝ} (hβ : ∀ j ℓ, 0 < β j ℓ) :
    Tendsto (budgetSeq β) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).div_const 4
  rw [zero_div] at h
  exact squeeze_zero (fun n => (budgetSeq_pos hβ n).le) (budgetSeq_le_pow β) h

theorem budget_construction (β : ℕ → ℕ → ℝ) (hβ : ∀ j ℓ, 0 < β j ℓ) :
    (∀ n, 0 < budgetSeq β n) ∧ Antitone (budgetSeq β) ∧
      Tendsto (budgetSeq β) atTop (𝓝 0) ∧
      (∀ j ℓ n, j ≤ ℓ → ℓ ≤ n → budgetSeq β n ≤ β j ℓ / 4) ∧
      ∀ j n, j ≤ n → budgetSeq β n < β j n := by
  refine ⟨budgetSeq_pos hβ, budgetSeq_antitone β, budgetSeq_tendsto hβ,
    fun j ℓ n h1 h2 => budgetSeq_le β h1 h2, fun j n h => ?_⟩
  have h1 := budgetSeq_le β h le_rfl
  have h2 := hβ j n
  linarith

private theorem tendsto_not_budget :
    ∃ δ β : ℕ → ℝ, (∀ n, 0 < δ n) ∧ (∀ n, 0 < β n) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto β atTop (𝓝 0) ∧ ∀ n, 1 ≤ n → β n < δ n := by
  refine ⟨fun n => (1 / 2 : ℝ) ^ n, fun n => (1 / 4 : ℝ) ^ n, fun n => by positivity,
    fun n => by positivity, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun n hn => ?_⟩
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

theorem budget_window (β : ℕ → ℕ → ℝ) (k : ℝ → ℕ)
    (hk : ∀ t, 0 < t → ∀ s ∈ Icc (t / 2) t, k t ≤ k s + 1) {δ : ℝ → ℝ}
    (hδ : ∀ s, 0 < s → δ s ≤ budgetSeq β (k s + 1)) {j : ℕ} {t : ℝ} (ht : 0 < t)
    (hj : j ≤ k t) : ∀ s ∈ Icc (t / 2) t, δ s ≤ β j (k t) / 4 := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) hs.1
  exact (hδ s hs0).trans ((budgetSeq_antitone β (hk t ht s hs)).trans
    (budgetSeq_le β hj le_rfl))

def dyadicBlock (t : ℝ) : ℕ := (blockIndex t).toNat

theorem dyadicBlock_window {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (t / 2) t) :
    dyadicBlock s ≤ dyadicBlock t ∧ dyadicBlock t ≤ dyadicBlock s + 1 := by
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) hs.1
  have h1 := blockIndex_le hs0 hs.2
  have h2 := blockIndex_le_succ ht (by linarith [hs.1] : t ≤ 2 * s)
  unfold dyadicBlock
  omega

def kappaLevel (A : ℝ) : ℕ := Nat.find (DifferentialGeometry.Analysis.exists_lt_levelRep A)

def levelRep (A : ℝ) : ℝ := 12 * 3 ^ kappaLevel A

theorem discreteLevel_le_iff {A : ℝ} {m : ℕ} : kappaLevel A ≤ m ↔ A < 12 * 3 ^ m := by
  constructor
  · intro h
    have h3 : (3 : ℝ) ^ kappaLevel A ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) h
    have hlt : A < levelRep A :=
      Nat.find_spec (DifferentialGeometry.Analysis.exists_lt_levelRep A)
    unfold levelRep at hlt
    linarith
  · intro h
    exact Nat.find_min' (DifferentialGeometry.Analysis.exists_lt_levelRep A) h

theorem le_of_lt_kappaLevel {A : ℝ} {m : ℕ} (h : m < kappaLevel A) :
    12 * 3 ^ m ≤ A := by
  by_contra hc
  exact absurd (discreteLevel_le_iff.mpr (not_le.mp hc)) (not_le.mpr h)

theorem discreteLevel_mono : Monotone kappaLevel := fun _ A' h => by
  have hlt : A' < levelRep A' :=
    Nat.find_spec (DifferentialGeometry.Analysis.exists_lt_levelRep A')
  exact discreteLevel_le_iff.mpr (lt_of_le_of_lt h hlt)

theorem levelRep_mono : Monotone levelRep := fun A A' h => by
  unfold levelRep
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (discreteLevel_mono h)
  linarith

theorem kappaLevel_boundary (m : ℕ) : kappaLevel (12 * 3 ^ m) = m + 1 := by
  apply le_antisymm
  · refine discreteLevel_le_iff.mpr ?_
    have := pow_pos (by norm_num : (0 : ℝ) < 3) m
    rw [pow_succ]
    linarith
  · by_contra h
    exact lt_irrefl _ (discreteLevel_le_iff.mp (Nat.lt_succ_iff.mp (not_le.mp h)))

theorem kappaLevel_eq_log {A : ℝ} (hA : 0 < A) :
    (kappaLevel A : ℤ) = max 0 (Int.log 3 (A / 12) + 1) := by
  have hA12 : 0 < A / 12 := by positivity
  have h1 := Int.zpow_log_le_self (R := ℝ) (b := 3) (by norm_num) hA12
  have h2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 3) (by norm_num) (A / 12)
  simp only [Nat.cast_ofNat] at h1 h2
  rcases le_or_gt (Int.log 3 (A / 12) + 1) 0 with hneg | hpos
  · have h3 : (3 : ℝ) ^ (Int.log 3 (A / 12) + 1) ≤ 1 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hneg
      rwa [zpow_zero] at this
    have hlev : kappaLevel A ≤ 0 := discreteLevel_le_iff.mpr (by norm_num; linarith)
    rw [Nat.le_zero.mp hlev, max_eq_left hneg]
    rfl
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, Int.log 3 (A / 12) = n :=
      ⟨(Int.log 3 (A / 12)).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    rw [hn] at h1 h2
    have e2 : (3 : ℝ) ^ ((n : ℤ) + 1) = 3 ^ (n + 1) := by
      rw [← zpow_natCast]
      push_cast
      rfl
    rw [e2] at h2
    rw [zpow_natCast] at h1
    have hup : kappaLevel A ≤ n + 1 := discreteLevel_le_iff.mpr (by linarith)
    have hlow : ¬ kappaLevel A ≤ n := fun h => by
      have := discreteLevel_le_iff.mp h
      linarith
    have hlev : kappaLevel A = n + 1 := by omega
    rw [hlev, hn, max_eq_right (by omega)]
    push_cast
    rfl

theorem clog_boundary (m : ℕ) :
    Int.clog 3 (12 * (3 : ℝ) ^ m / 12) = m ∧ kappaLevel (12 * 3 ^ m) = m + 1 := by
  refine ⟨?_, kappaLevel_boundary m⟩
  have h := Int.clog_zpow (R := ℝ) (b := 3) (by norm_num) (m : ℤ)
  simp only [Nat.cast_ofNat, zpow_natCast] at h
  rw [mul_div_cancel_left₀ _ (by norm_num : (12 : ℝ) ≠ 0)]
  exact h

theorem level_request_dominates {ι : Type*} (Good : ℝ → ι → Prop) (req : ℕ → ι)
    (hreq : ∀ m : ℕ, Good (12 * 3 ^ m) (req m))
    (hvalid : ∀ A A' x, A ≤ A' → Good A' x → Good A x) (A : ℝ) :
    Good A (req (kappaLevel A)) := by
  have hlt : A < levelRep A :=
    Nat.find_spec (DifferentialGeometry.Analysis.exists_lt_levelRep A)
  exact hvalid A _ _ hlt.le (hreq _)

theorem level_block_supply {ι : Type*} (Good : ℕ → ℝ → ι → Prop) (Dom : ι → ι → Prop)
    (req : ℕ → ℕ → ι) (supply : ℕ → ι)
    (hreq : ∀ m n : ℕ, Good n (12 * 3 ^ m) (req m n))
    (hvalid : ∀ n A A' x, A ≤ A' → Good n A' x → Good n A x)
    (hDom : ∀ n A x y, Dom x y → Good n A y → Good n A x)
    (hsupply : ∀ n m, m ≤ n → Dom (supply n) (req m n)) :
    ∀ A n, kappaLevel A ≤ n → Good n A (supply n) := fun A n hn =>
  hDom n A _ _ (hsupply n _ hn)
    (level_request_dominates (Good n) (fun m => req m n) (fun m => hreq m n) (hvalid n) A)

def levelBarrier (A : ℝ) : ℝ :=
  weightedMinLevel (fun A => cutoffBarrierConst (max A 1)) (levelRep A)

theorem levelBarrier_eq_of_level_eq {A A' : ℝ} (h : kappaLevel A = kappaLevel A')
    :
    levelBarrier A = levelBarrier A' := by
  unfold levelBarrier levelRep
  rw [h]

theorem weightedMinLevel_le_levelBarrier (A : ℝ) :
    weightedMinLevel (fun A => cutoffBarrierConst (max A 1)) A ≤
      levelBarrier A :=
  level_request_dominates
    (fun A x => weightedMinLevel (fun A => cutoffBarrierConst (max A 1)) A ≤ x)
    (fun m => weightedMinLevel (fun A => cutoffBarrierConst (max A 1)) (12 * 3 ^ m))
    (fun _ => le_rfl) (fun _ _ _ h hx => (kappaLevel_mono h).trans hx) A

theorem surgeryActionBarrier_of_native_fineCap_level {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (hact : ∀ n i b, CanonicalInsertion ((N.records n i).static b))
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hfine : KappaFineScale P g N.params α levelBarrier N.Ctime) :
    SurgeryActionBarrier F δ α N.params.neckRadius levelBarrier :=
  surgeryActionBarrier_of_native_fineCap N hact hδ
    (fun A _ => weightedMinLevel_pos _ (levelRep A)) hfine

def levelBlockDelta (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) (m ℓ : ℕ) : ℝ :=
  fineCapDeltaBlock P₀ g₀ params
    (weightedMinLevel (fun A => cutoffBarrierConst (max A 1)) (12 * 3 ^ m)) Ctime ℓ

theorem levelBlockDelta_pos (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) (m ℓ : ℕ) :
    0 < levelBlockDelta P₀ g₀ params Ctime m ℓ :=
  fineCapDeltaBlock_pos _ _ _ _ _ _

theorem blockIndex_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ blockIndex s := by
  by_contra h
  have hk : blockIndex s ≤ -1 := by omega
  have h1 := le_blockTime s
  have h2 : blockTime (blockIndex s) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) hk
  have h3 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  rw [h3] at h2
  linarith

theorem kappaLevel_le_dyadicBlock {A s : ℝ} (hs : max 1 (2 ^ kappaLevel A) ≤ s) :
    kappaLevel A ≤ dyadicBlock s := by
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : (2 : ℝ) ^ kappaLevel A ≤ s := (le_max_right _ _).trans hs
  have h0 := blockIndex_nonneg hs1
  by_contra hc
  have hlt : blockIndex s ≤ (kappaLevel A : ℤ) - 1 := by
    unfold dyadicBlock at hc
    omega
  have h1 := le_blockTime s
  have h2 : blockTime (blockIndex s) ≤ (2 : ℝ) ^ ((kappaLevel A : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) hlt
  have h3 : (2 : ℝ) ^ ((kappaLevel A : ℤ) - 1) < 2 ^ kappaLevel A := by
    rw [zpow_sub_one₀ (by norm_num), zpow_natCast]
    have := pow_pos (by norm_num : (0 : ℝ) < 2) (kappaLevel A)
    linarith
  linarith

theorem budget_schedule (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) {δ : ℝ → ℝ}
    (hδ : ∀ s, 0 < s → δ s ≤
      budgetSeq (levelBlockDelta P₀ g₀ params Ctime) (dyadicBlock s + 1)) :
    KappaFineScale P₀ g₀ params
        (fun A s => fineCapEnvelope P₀ g₀ params levelBarrier Ctime A s)
        levelBarrier Ctime ∧
      ∀ A s, max 1 (2 ^ kappaLevel A) ≤ s →
        δ s < fineCapEnvelope P₀ g₀ params levelBarrier Ctime A s := by
  refine ⟨kappaFineScale_of_envelope P₀ g₀ params levelBarrier Ctime
    (fun _ _ _ _ => le_rfl), fun A s hs => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hlev := kappaLevel_le_dyadicBlock hs
  have hk : ((dyadicBlock s : ℕ) : ℤ) = blockIndex s :=
    Int.toNat_of_nonneg (blockIndex_nonneg hs1)
  have hd := hδ s hs0
  have e1 := budgetSeq_le (levelBlockDelta P₀ g₀ params Ctime) hlev
    (Nat.le_add_right (dyadicBlock s) 1)
  have e2 := budgetSeq_le (levelBlockDelta P₀ g₀ params Ctime)
    (hlev.trans (Nat.le_add_right (dyadicBlock s) 1)) le_rfl
  have p1 := levelBlockDelta_pos P₀ g₀ params Ctime (kappaLevel A) (dyadicBlock s)
  have p2 := levelBlockDelta_pos P₀ g₀ params Ctime (kappaLevel A)
    (dyadicBlock s + 1)
  have q1 : levelBlockDelta P₀ g₀ params Ctime (kappaLevel A) (dyadicBlock s) =
      fineCapDeltaBlock P₀ g₀ params (levelBarrier A) Ctime (blockIndex s) := by
    unfold levelBlockDelta levelBarrier levelRep
    rw [hk]
  have q2 : levelBlockDelta P₀ g₀ params Ctime (kappaLevel A)
      (dyadicBlock s + 1) = fineCapDeltaBlock P₀ g₀ params (levelBarrier A)
        Ctime (blockIndex s + 1) := by
    unfold levelBlockDelta levelBarrier levelRep
    push_cast
    rw [hk]
  have r1 : δ s < fineCapDeltaBlock P₀ g₀ params (levelBarrier A) Ctime
      (blockIndex s) := by
    rw [← q1]
    linarith
  have r2 : δ s < fineCapDeltaBlock P₀ g₀ params (levelBarrier A) Ctime
      (blockIndex s + 1) := by
    rw [← q2]
    linarith
  exact lt_min r1 r2

theorem budget_schedule_eventually (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) {δ : ℝ → ℝ}
    (hδ : ∀ s, 0 < s → δ s ≤
      budgetSeq (levelBlockDelta P₀ g₀ params Ctime) (dyadicBlock s + 1))
    (A : ℝ) : ∀ᶠ s in atTop,
      δ s < fineCapEnvelope P₀ g₀ params levelBarrier Ctime A s :=
  eventually_atTop.mpr ⟨max 1 (2 ^ kappaLevel A),
    fun s hs => (budget_schedule P₀ g₀ params Ctime hδ).2 A s hs⟩

end DifferentialGeometry.RicciFlow.LongTime

import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaFineEndToEndC11Q5
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaFineK3C11Q6

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def budgetPairs_C11Q7 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 ≤ p.2)

theorem mem_budgetPairs_C11Q7 {n : ℕ} {p : ℕ × ℕ} :
    p ∈ budgetPairs_C11Q7 n ↔ p.1 ≤ p.2 ∧ p.2 ≤ n := by
  unfold budgetPairs_C11Q7
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  omega

theorem budgetPairs_nonempty_C11Q7 (n : ℕ) : (budgetPairs_C11Q7 n).Nonempty :=
  ⟨(0, 0), mem_budgetPairs_C11Q7.mpr ⟨le_rfl, Nat.zero_le n⟩⟩

theorem budgetPairs_mono_C11Q7 {n n' : ℕ} (h : n ≤ n') :
    budgetPairs_C11Q7 n ⊆ budgetPairs_C11Q7 n' := fun p hp => by
  rw [mem_budgetPairs_C11Q7] at hp ⊢
  exact ⟨hp.1, hp.2.trans h⟩

def budgetSeq_C11Q7 (β : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  1 / 4 * min ((1 / 2 : ℝ) ^ n)
    ((budgetPairs_C11Q7 n).inf' (budgetPairs_nonempty_C11Q7 n) (fun p => β p.1 p.2))

theorem budgetSeq_pos_C11Q7 {β : ℕ → ℕ → ℝ} (hβ : ∀ j ℓ, 0 < β j ℓ) (n : ℕ) :
    0 < budgetSeq_C11Q7 β n := by
  have h1 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h2 : 0 < (budgetPairs_C11Q7 n).inf' (budgetPairs_nonempty_C11Q7 n) (fun p => β p.1 p.2) :=
    (Finset.lt_inf'_iff _).mpr fun p _ => hβ p.1 p.2
  exact mul_pos (by norm_num) (lt_min h1 h2)

theorem budgetSeq_antitone_C11Q7 (β : ℕ → ℕ → ℝ) : Antitone (budgetSeq_C11Q7 β) := by
  intro n n' h
  unfold budgetSeq_C11Q7
  refine mul_le_mul_of_nonneg_left (min_le_min ?_ ?_) (by norm_num)
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  · exact Finset.inf'_mono _ (budgetPairs_mono_C11Q7 h) _

theorem budgetSeq_le_pow_C11Q7 (β : ℕ → ℕ → ℝ) (n : ℕ) :
    budgetSeq_C11Q7 β n ≤ (1 / 2 : ℝ) ^ n / 4 := by
  unfold budgetSeq_C11Q7
  have := min_le_left ((1 / 2 : ℝ) ^ n)
    ((budgetPairs_C11Q7 n).inf' (budgetPairs_nonempty_C11Q7 n) (fun p => β p.1 p.2))
  linarith

theorem budgetSeq_le_C11Q7 (β : ℕ → ℕ → ℝ) {j ℓ n : ℕ} (hjℓ : j ≤ ℓ) (hℓn : ℓ ≤ n) :
    budgetSeq_C11Q7 β n ≤ β j ℓ / 4 := by
  unfold budgetSeq_C11Q7
  have hmem : (j, ℓ) ∈ budgetPairs_C11Q7 n := mem_budgetPairs_C11Q7.mpr ⟨hjℓ, hℓn⟩
  have h : (budgetPairs_C11Q7 n).inf' (budgetPairs_nonempty_C11Q7 n) (fun p => β p.1 p.2) ≤
      β j ℓ := Finset.inf'_le (fun p : ℕ × ℕ => β p.1 p.2) hmem
  have h2 := min_le_right ((1 / 2 : ℝ) ^ n)
    ((budgetPairs_C11Q7 n).inf' (budgetPairs_nonempty_C11Q7 n) (fun p => β p.1 p.2))
  linarith

theorem budgetSeq_tendsto_C11Q7 {β : ℕ → ℕ → ℝ} (hβ : ∀ j ℓ, 0 < β j ℓ) :
    Tendsto (budgetSeq_C11Q7 β) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).div_const 4
  rw [zero_div] at h
  exact squeeze_zero (fun n => (budgetSeq_pos_C11Q7 hβ n).le) (budgetSeq_le_pow_C11Q7 β) h

theorem budget_construction_C11Q7 (β : ℕ → ℕ → ℝ) (hβ : ∀ j ℓ, 0 < β j ℓ) :
    (∀ n, 0 < budgetSeq_C11Q7 β n) ∧ Antitone (budgetSeq_C11Q7 β) ∧
      Tendsto (budgetSeq_C11Q7 β) atTop (𝓝 0) ∧
      (∀ j ℓ n, j ≤ ℓ → ℓ ≤ n → budgetSeq_C11Q7 β n ≤ β j ℓ / 4) ∧
      ∀ j n, j ≤ n → budgetSeq_C11Q7 β n < β j n := by
  refine ⟨budgetSeq_pos_C11Q7 hβ, budgetSeq_antitone_C11Q7 β, budgetSeq_tendsto_C11Q7 hβ,
    fun j ℓ n h1 h2 => budgetSeq_le_C11Q7 β h1 h2, fun j n h => ?_⟩
  have h1 := budgetSeq_le_C11Q7 β h le_rfl
  have h2 := hβ j n
  linarith

theorem tendsto_not_budget_C11Q7 :
    ∃ δ β : ℕ → ℝ, (∀ n, 0 < δ n) ∧ (∀ n, 0 < β n) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto β atTop (𝓝 0) ∧ ∀ n, 1 ≤ n → β n < δ n := by
  refine ⟨fun n => (1 / 2 : ℝ) ^ n, fun n => (1 / 4 : ℝ) ^ n, fun n => by positivity,
    fun n => by positivity, tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun n hn => ?_⟩
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)

theorem budget_window_C11Q7 (β : ℕ → ℕ → ℝ) (k : ℝ → ℕ)
    (hk : ∀ t, 0 < t → ∀ s ∈ Icc (t / 2) t, k t ≤ k s + 1) {δ : ℝ → ℝ}
    (hδ : ∀ s, 0 < s → δ s ≤ budgetSeq_C11Q7 β (k s + 1)) {j : ℕ} {t : ℝ} (ht : 0 < t)
    (hj : j ≤ k t) : ∀ s ∈ Icc (t / 2) t, δ s ≤ β j (k t) / 4 := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) hs.1
  exact (hδ s hs0).trans ((budgetSeq_antitone_C11Q7 β (hk t ht s hs)).trans
    (budgetSeq_le_C11Q7 β hj le_rfl))

def dyadicBlock_C11Q7 (t : ℝ) : ℕ := (blockIndex_C11Q5 t).toNat

theorem dyadicBlock_window_C11Q7 {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (t / 2) t) :
    dyadicBlock_C11Q7 s ≤ dyadicBlock_C11Q7 t ∧ dyadicBlock_C11Q7 t ≤ dyadicBlock_C11Q7 s + 1 := by
  have hs0 : 0 < s := lt_of_lt_of_le (half_pos ht) hs.1
  have h1 := blockIndex_le_C11Q5 hs0 hs.2
  have h2 := blockIndex_le_succ_C11Q5 ht (by linarith [hs.1] : t ≤ 2 * s)
  unfold dyadicBlock_C11Q7
  omega

theorem exists_lt_levelRep_C11Q7 (A : ℝ) : ∃ m : ℕ, A < 12 * 3 ^ m := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (A / 12) (by norm_num : (1 : ℝ) < 3)
  exact ⟨m, by linarith⟩

def kappaLevel_C11Q7 (A : ℝ) : ℕ := Nat.find (exists_lt_levelRep_C11Q7 A)

def levelRep_C11Q7 (A : ℝ) : ℝ := 12 * 3 ^ kappaLevel_C11Q7 A

theorem lt_levelRep_C11Q7 (A : ℝ) : A < levelRep_C11Q7 A :=
  Nat.find_spec (exists_lt_levelRep_C11Q7 A)

theorem kappaLevel_le_iff_C11Q7 {A : ℝ} {m : ℕ} : kappaLevel_C11Q7 A ≤ m ↔ A < 12 * 3 ^ m := by
  constructor
  · intro h
    have h3 : (3 : ℝ) ^ kappaLevel_C11Q7 A ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) h
    have h4 := lt_levelRep_C11Q7 A
    unfold levelRep_C11Q7 at h4
    linarith
  · intro h
    exact Nat.find_min' (exists_lt_levelRep_C11Q7 A) h

theorem le_of_lt_kappaLevel_C11Q7 {A : ℝ} {m : ℕ} (h : m < kappaLevel_C11Q7 A) :
    12 * 3 ^ m ≤ A := by
  by_contra hc
  exact absurd (kappaLevel_le_iff_C11Q7.mpr (not_le.mp hc)) (not_le.mpr h)

theorem kappaLevel_mono_C11Q7 : Monotone kappaLevel_C11Q7 := fun _ A' h =>
  kappaLevel_le_iff_C11Q7.mpr (lt_of_le_of_lt h (lt_levelRep_C11Q7 A'))

theorem levelRep_mono_C11Q7 : Monotone levelRep_C11Q7 := fun A A' h => by
  unfold levelRep_C11Q7
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (kappaLevel_mono_C11Q7 h)
  linarith

theorem kappaLevel_boundary_C11Q7 (m : ℕ) : kappaLevel_C11Q7 (12 * 3 ^ m) = m + 1 := by
  apply le_antisymm
  · refine kappaLevel_le_iff_C11Q7.mpr ?_
    have := pow_pos (by norm_num : (0 : ℝ) < 3) m
    rw [pow_succ]
    linarith
  · by_contra h
    exact lt_irrefl _ (kappaLevel_le_iff_C11Q7.mp (Nat.lt_succ_iff.mp (not_le.mp h)))

theorem kappaLevel_eq_log_C11Q7 {A : ℝ} (hA : 0 < A) :
    (kappaLevel_C11Q7 A : ℤ) = max 0 (Int.log 3 (A / 12) + 1) := by
  have hA12 : 0 < A / 12 := by positivity
  have h1 := Int.zpow_log_le_self (R := ℝ) (b := 3) (by norm_num) hA12
  have h2 := Int.lt_zpow_succ_log_self (R := ℝ) (b := 3) (by norm_num) (A / 12)
  simp only [Nat.cast_ofNat] at h1 h2
  rcases le_or_gt (Int.log 3 (A / 12) + 1) 0 with hneg | hpos
  · have h3 : (3 : ℝ) ^ (Int.log 3 (A / 12) + 1) ≤ 1 := by
      have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hneg
      rwa [zpow_zero] at this
    have hlev : kappaLevel_C11Q7 A ≤ 0 := kappaLevel_le_iff_C11Q7.mpr (by norm_num; linarith)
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
    have hup : kappaLevel_C11Q7 A ≤ n + 1 := kappaLevel_le_iff_C11Q7.mpr (by linarith)
    have hlow : ¬ kappaLevel_C11Q7 A ≤ n := fun h => by
      have := kappaLevel_le_iff_C11Q7.mp h
      linarith
    have hlev : kappaLevel_C11Q7 A = n + 1 := by omega
    rw [hlev, hn, max_eq_right (by omega)]
    push_cast
    rfl

theorem clog_boundary_C11Q7 (m : ℕ) :
    Int.clog 3 (12 * (3 : ℝ) ^ m / 12) = m ∧ kappaLevel_C11Q7 (12 * 3 ^ m) = m + 1 := by
  refine ⟨?_, kappaLevel_boundary_C11Q7 m⟩
  have h := Int.clog_zpow (R := ℝ) (b := 3) (by norm_num) (m : ℤ)
  simp only [Nat.cast_ofNat, zpow_natCast] at h
  rw [mul_div_cancel_left₀ _ (by norm_num : (12 : ℝ) ≠ 0)]
  exact h

theorem level_request_dominates_C11Q7 {ι : Type*} (Good : ℝ → ι → Prop) (req : ℕ → ι)
    (hreq : ∀ m : ℕ, Good (12 * 3 ^ m) (req m))
    (hvalid : ∀ A A' x, A ≤ A' → Good A' x → Good A x) (A : ℝ) :
    Good A (req (kappaLevel_C11Q7 A)) :=
  hvalid A _ _ (lt_levelRep_C11Q7 A).le (hreq _)

theorem level_block_supply_C11Q7 {ι : Type*} (Good : ℕ → ℝ → ι → Prop) (Dom : ι → ι → Prop)
    (req : ℕ → ℕ → ι) (supply : ℕ → ι)
    (hreq : ∀ m n : ℕ, Good n (12 * 3 ^ m) (req m n))
    (hvalid : ∀ n A A' x, A ≤ A' → Good n A' x → Good n A x)
    (hDom : ∀ n A x y, Dom x y → Good n A y → Good n A x)
    (hsupply : ∀ n m, m ≤ n → Dom (supply n) (req m n)) :
    ∀ A n, kappaLevel_C11Q7 A ≤ n → Good n A (supply n) := fun A n hn =>
  hDom n A _ _ (hsupply n _ hn)
    (level_request_dominates_C11Q7 (Good n) (fun m => req m n) (fun m => hreq m n) (hvalid n) A)

def levelBarrier_C11Q7 (A : ℝ) : ℝ :=
  weightedMinLevel_C11Q2 (fun A => cutoffBarrierConst_C11Q3 (max A 1)) (levelRep_C11Q7 A)

theorem levelBarrier_eq_of_level_eq_C11Q7 {A A' : ℝ} (h : kappaLevel_C11Q7 A = kappaLevel_C11Q7 A')
    :
    levelBarrier_C11Q7 A = levelBarrier_C11Q7 A' := by
  unfold levelBarrier_C11Q7 levelRep_C11Q7
  rw [h]

theorem weightedMinLevel_le_levelBarrier_C11Q7 (A : ℝ) :
    weightedMinLevel_C11Q2 (fun A => cutoffBarrierConst_C11Q3 (max A 1)) A ≤
      levelBarrier_C11Q7 A :=
  level_request_dominates_C11Q7
    (fun A x => weightedMinLevel_C11Q2 (fun A => cutoffBarrierConst_C11Q3 (max A 1)) A ≤ x)
    (fun m => weightedMinLevel_C11Q2 (fun A => cutoffBarrierConst_C11Q3 (max A 1)) (12 * 3 ^ m))
    (fun _ => le_rfl) (fun _ _ _ h hx => (kappaLevel_mono_C11Q6 h).trans hx) A

theorem surgeryActionBarrier_of_native_fineCap_level_C11Q7 {P : OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (N : Pre841NativeData_C11K (fun n => (F.tower.history n).toHistory))
    (hact : ∀ n i b, ActualCanonicalInsertion_C11Q5 ((N.records n i).static b))
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hfine : KappaFineScale_C11Q5 P g N.params α levelBarrier_C11Q7 N.Ctime) :
    SurgeryActionBarrier_C11Q F δ α N.params.neckRadius levelBarrier_C11Q7 :=
  surgeryActionBarrier_of_native_fineCap_C11Q5 N hact hδ
    (fun A _ => weightedMinLevel_pos_C11Q2 _ (levelRep_C11Q7 A)) hfine

def levelBlockDelta_C11Q7 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) (m ℓ : ℕ) : ℝ :=
  fineCapDeltaBlock_C11Q5 P₀ g₀ params
    (weightedMinLevel_C11Q2 (fun A => cutoffBarrierConst_C11Q3 (max A 1)) (12 * 3 ^ m)) Ctime ℓ

theorem levelBlockDelta_pos_C11Q7 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) (m ℓ : ℕ) :
    0 < levelBlockDelta_C11Q7 P₀ g₀ params Ctime m ℓ :=
  fineCapDeltaBlock_pos_C11Q5 _ _ _ _ _ _

theorem blockIndex_nonneg_C11Q7 {s : ℝ} (hs : 1 ≤ s) : 0 ≤ blockIndex_C11Q5 s := by
  by_contra h
  have hk : blockIndex_C11Q5 s ≤ -1 := by omega
  have h1 := le_blockTime_C11Q5 s
  have h2 : blockTime_C11Q5 (blockIndex_C11Q5 s) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) hk
  have h3 : (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 := by norm_num
  rw [h3] at h2
  linarith

theorem kappaLevel_le_dyadicBlock_C11Q7 {A s : ℝ} (hs : max 1 (2 ^ kappaLevel_C11Q7 A) ≤ s) :
    kappaLevel_C11Q7 A ≤ dyadicBlock_C11Q7 s := by
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs2 : (2 : ℝ) ^ kappaLevel_C11Q7 A ≤ s := (le_max_right _ _).trans hs
  have h0 := blockIndex_nonneg_C11Q7 hs1
  by_contra hc
  have hlt : blockIndex_C11Q5 s ≤ (kappaLevel_C11Q7 A : ℤ) - 1 := by
    unfold dyadicBlock_C11Q7 at hc
    omega
  have h1 := le_blockTime_C11Q5 s
  have h2 : blockTime_C11Q5 (blockIndex_C11Q5 s) ≤ (2 : ℝ) ^ ((kappaLevel_C11Q7 A : ℤ) - 1) :=
    zpow_le_zpow_right₀ (by norm_num) hlt
  have h3 : (2 : ℝ) ^ ((kappaLevel_C11Q7 A : ℤ) - 1) < 2 ^ kappaLevel_C11Q7 A := by
    rw [zpow_sub_one₀ (by norm_num), zpow_natCast]
    have := pow_pos (by norm_num : (0 : ℝ) < 2) (kappaLevel_C11Q7 A)
    linarith
  linarith

theorem budget_schedule_C11Q7 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) {δ : ℝ → ℝ}
    (hδ : ∀ s, 0 < s → δ s ≤
      budgetSeq_C11Q7 (levelBlockDelta_C11Q7 P₀ g₀ params Ctime) (dyadicBlock_C11Q7 s + 1)) :
    KappaFineScale_C11Q5 P₀ g₀ params
        (fun A s => fineCapEnvelope_C11Q5 P₀ g₀ params levelBarrier_C11Q7 Ctime A s)
        levelBarrier_C11Q7 Ctime ∧
      ∀ A s, max 1 (2 ^ kappaLevel_C11Q7 A) ≤ s →
        δ s < fineCapEnvelope_C11Q5 P₀ g₀ params levelBarrier_C11Q7 Ctime A s := by
  refine ⟨kappaFineScale_of_envelope_C11Q5 P₀ g₀ params levelBarrier_C11Q7 Ctime
    (fun _ _ _ _ => le_rfl), fun A s hs => ?_⟩
  have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
  have hs0 : 0 < s := by linarith
  have hlev := kappaLevel_le_dyadicBlock_C11Q7 hs
  have hk : ((dyadicBlock_C11Q7 s : ℕ) : ℤ) = blockIndex_C11Q5 s :=
    Int.toNat_of_nonneg (blockIndex_nonneg_C11Q7 hs1)
  have hd := hδ s hs0
  have e1 := budgetSeq_le_C11Q7 (levelBlockDelta_C11Q7 P₀ g₀ params Ctime) hlev
    (Nat.le_add_right (dyadicBlock_C11Q7 s) 1)
  have e2 := budgetSeq_le_C11Q7 (levelBlockDelta_C11Q7 P₀ g₀ params Ctime)
    (hlev.trans (Nat.le_add_right (dyadicBlock_C11Q7 s) 1)) le_rfl
  have p1 := levelBlockDelta_pos_C11Q7 P₀ g₀ params Ctime (kappaLevel_C11Q7 A) (dyadicBlock_C11Q7 s)
  have p2 := levelBlockDelta_pos_C11Q7 P₀ g₀ params Ctime (kappaLevel_C11Q7 A)
    (dyadicBlock_C11Q7 s + 1)
  have q1 : levelBlockDelta_C11Q7 P₀ g₀ params Ctime (kappaLevel_C11Q7 A) (dyadicBlock_C11Q7 s) =
      fineCapDeltaBlock_C11Q5 P₀ g₀ params (levelBarrier_C11Q7 A) Ctime (blockIndex_C11Q5 s) := by
    unfold levelBlockDelta_C11Q7 levelBarrier_C11Q7 levelRep_C11Q7
    rw [hk]
  have q2 : levelBlockDelta_C11Q7 P₀ g₀ params Ctime (kappaLevel_C11Q7 A)
      (dyadicBlock_C11Q7 s + 1) = fineCapDeltaBlock_C11Q5 P₀ g₀ params (levelBarrier_C11Q7 A)
        Ctime (blockIndex_C11Q5 s + 1) := by
    unfold levelBlockDelta_C11Q7 levelBarrier_C11Q7 levelRep_C11Q7
    push_cast
    rw [hk]
  have r1 : δ s < fineCapDeltaBlock_C11Q5 P₀ g₀ params (levelBarrier_C11Q7 A) Ctime
      (blockIndex_C11Q5 s) := by
    rw [← q1]
    linarith
  have r2 : δ s < fineCapDeltaBlock_C11Q5 P₀ g₀ params (levelBarrier_C11Q7 A) Ctime
      (blockIndex_C11Q5 s + 1) := by
    rw [← q2]
    linarith
  exact lt_min r1 r2

theorem budget_schedule_eventually_C11Q7 (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (params : CutoffParameters) (Ctime : ℝ≥0) {δ : ℝ → ℝ}
    (hδ : ∀ s, 0 < s → δ s ≤
      budgetSeq_C11Q7 (levelBlockDelta_C11Q7 P₀ g₀ params Ctime) (dyadicBlock_C11Q7 s + 1))
    (A : ℝ) : ∀ᶠ s in atTop,
      δ s < fineCapEnvelope_C11Q5 P₀ g₀ params levelBarrier_C11Q7 Ctime A s :=
  eventually_atTop.mpr ⟨max 1 (2 ^ kappaLevel_C11Q7 A),
    fun s hs => (budget_schedule_C11Q7 P₀ g₀ params Ctime hδ).2 A s hs⟩

end DifferentialGeometry.RicciFlow.LongTime

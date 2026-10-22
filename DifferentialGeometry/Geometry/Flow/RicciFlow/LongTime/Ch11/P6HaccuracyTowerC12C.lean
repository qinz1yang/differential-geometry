import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ProfileClausesC12H
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12GapTopBudgetC11GT2

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem preparedSpatialHorizon_mono_C12C : Monotone preparedSpatialHorizon :=
  monotone_nat_of_le_succ fun n => (preparedSpatialHorizon_lt_succ_C12H n).le

theorem le_preparedSpatialHorizon_ceil_C12C (t : ℝ) :
    t ≤ preparedSpatialHorizon (Nat.ceil t + 1) := by
  change t ≤ (3 : ℝ) ^ (Nat.ceil t)
  exact (Nat.le_ceil t).trans (nat_lt_three_pow _).le

theorem exists_block_C12C {u : ℝ} (hu : 0 < u) :
    ∃ j : ℕ, preparedSpatialHorizon j < u ∧ u ≤ preparedSpatialHorizon (j + 1) := by
  classical
  have hex : ∃ j : ℕ, u ≤ preparedSpatialHorizon (j + 1) :=
    ⟨Nat.ceil u, le_preparedSpatialHorizon_ceil_C12C u⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]
    change (0 : ℝ) < u
    exact hu
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [hk]
    exact lt_of_not_ge hmin

theorem chainState_compat_C12C (S : PreparedSpatialChain pBase C P g) {M : ℕ} {t : ℝ}
    (ht : t ≤ preparedSpatialHorizon M) (k : ℕ) :
    (S.state (M + k)).parameters.delta t = (S.state M).parameters.delta t ∧
      (S.state (M + k)).parameters.neckRadius t = (S.state M).parameters.neckRadius t := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have hle : t ≤ preparedSpatialHorizon (M + k) :=
      ht.trans (preparedSpatialHorizon_mono_C12C (Nat.le_add_right M k))
    have hp := (S.successor (M + k)).parameters_past t hle
    exact ⟨hp.1.trans ih.1, hp.2.1.trans ih.2⟩

theorem chainDiagonal_eq_state_C12C (S : PreparedSpatialChain pBase C P g) {M : ℕ} {t : ℝ}
    (ht : t ≤ preparedSpatialHorizon M) :
    (chainDiagonal_C11A S).delta t = (S.state M).parameters.delta t ∧
      (chainDiagonal_C11A S).neckRadius t = (S.state M).parameters.neckRadius t := by
  change (S.state (Nat.ceil t + 1)).parameters.delta t = _ ∧
    (S.state (Nat.ceil t + 1)).parameters.neckRadius t = _
  rcases le_total (Nat.ceil t + 1) M with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hc := chainState_compat_C12C S (le_preparedSpatialHorizon_ceil_C12C t) k
    exact ⟨hc.1.symm, hc.2.symm⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk]
    exact chainState_compat_C12C S ht k

theorem chainDiagonal_block_C12C (S : PreparedSpatialChain pBase C P g) (j : ℕ) {u : ℝ}
    (hlo : preparedSpatialHorizon j < u) (hhi : u ≤ preparedSpatialHorizon (j + 1)) :
    (chainDiagonal_C11A S).delta u = S.accuracy j ∧
      (chainDiagonal_C11A S).neckRadius u ≤ (S.state j).radius ∧
      (S.state (j + 1)).radius ≤ (chainDiagonal_C11A S).neckRadius (2 * u) := by
  have hu3 : u ≤ (3 : ℝ) ^ j := hhi
  have h3 : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
  have hu0 : 0 ≤ u := (blockActivation_mem_C11W j).1.trans hlo.le
  obtain ⟨hδ, hρ⟩ := chainDiagonal_eq_state_C12C S hhi
  have h2u : 2 * u ≤ preparedSpatialHorizon (j + 2) := by
    change 2 * u ≤ (3 : ℝ) ^ (j + 1)
    rw [pow_succ]
    linarith
  obtain ⟨-, hρ2⟩ := chainDiagonal_eq_state_C12C S h2u
  refine ⟨hδ.trans ((S.successor j).delta_after u hlo), ?_, ?_⟩
  · rw [hρ]
    by_cases ha : (5 / 6 : ℝ) * 3 ^ j < u
    · rw [(S.successor j).radius_after_activation u ha]
      exact (S.successor j).radius_le
    · rw [(S.successor j).radius_before_activation u (not_lt.mp ha),
        (S.state j).radius_after u hlo.le]
  · rw [hρ2]
    have hact : 2 * u ≤ (5 / 6 : ℝ) * 3 ^ (j + 1) := by
      rw [pow_succ]
      linarith
    rw [(S.successor (j + 1)).radius_before_activation (2 * u) hact]
    have hE : (0 : ℝ) ≤ preparedSpatialHorizon (j + 1) := (blockActivation_mem_C11W (j + 1)).1
    have hm : 2 * u ≤ max (2 * u) (preparedSpatialHorizon (j + 1)) := le_max_left _ _
    have hanti := (S.state (j + 1)).radius_antitone (mem_Ici.mpr (by linarith))
      (mem_Ici.mpr (hE.trans (le_max_right _ _))) hm
    rw [(S.state (j + 1)).radius_after _ (le_max_right _ _)] at hanti
    exact hanti

theorem chainDiagonal_haccuracy_C12C (S : PreparedSpatialChain pBase C P g)
    (hS : ∀ j : ℕ, S.accuracy j * (S.state j).radius * ((3 : ℝ) ^ j + 1) ≤
      (S.state (j + 1)).radius) :
    ∀ u : ℝ, 0 ≤ u → (chainDiagonal_C11A S).delta u ^ 2 * (chainDiagonal_C11A S).neckRadius u <
      (chainDiagonal_C11A S).neckRadius (2 * u) / (u + 1) := by
  intro u hu
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0]
    have hd := (chainDiagonal_C11A S).delta_pos 0 le_rfl
    have hd1 := (chainDiagonal_C11A S).delta_lt_one 0 le_rfl
    have hρ := (chainDiagonal_C11A S).neckRadius_pos 0 le_rfl
    rw [mul_zero, zero_add, div_one]
    have hsq : (chainDiagonal_C11A S).delta 0 ^ 2 < 1 := by nlinarith
    nlinarith
  · obtain ⟨j, hlo, hhi⟩ := exists_block_C12C hpos
    obtain ⟨hδ, hρu, hρ2⟩ := chainDiagonal_block_C12C S j hlo hhi
    have ha := S.accuracy_pos j
    have ha1 := S.accuracy_lt_one j
    have hrj := (S.state j).radius_pos
    have hρpos := (chainDiagonal_C11A S).neckRadius_pos u hu
    have hu3 : u ≤ (3 : ℝ) ^ j := hhi
    have h3 : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
    have hX : 0 < (S.state j).radius * ((3 : ℝ) ^ j + 1) := by positivity
    have h2 : S.accuracy j ^ 2 < S.accuracy j := by nlinarith
    rw [hδ, lt_div_iff₀ (by linarith)]
    calc S.accuracy j ^ 2 * (chainDiagonal_C11A S).neckRadius u * (u + 1)
        ≤ S.accuracy j ^ 2 * (S.state j).radius * ((3 : ℝ) ^ j + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρu (sq_nonneg _)) (by linarith)
            (by linarith) (by positivity)
      _ < S.accuracy j * (S.state j).radius * ((3 : ℝ) ^ j + 1) := by
          have := mul_lt_mul_of_pos_right h2 hX
          linarith
      _ ≤ (S.state (j + 1)).radius := hS j
      _ ≤ (chainDiagonal_C11A S).neckRadius (2 * u) := hρ2

theorem chain_scale_of_tower_C12C {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower_C11W pBase C P g Cdist cMax Dstar εReserve)
    (hcap : ∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
      (T.lookahead j).rNext) :
    ∀ j : ℕ, T.toChain.accuracy j * (T.toChain.state j).radius * ((3 : ℝ) ^ j + 1) ≤
      (T.toChain.state (j + 1)).radius := by
  intro j
  have hd := (T.extension j).accuracy_le_cap
  have hr := (T.block j).radius_pos
  have hc : (0 : ℝ) < (3 : ℝ) ^ j + 1 := by positivity
  change T.accuracy j * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤ (T.block (j + 1)).radius
  rw [(T.extension j).radius_eq]
  calc T.accuracy j * (T.block j).radius * ((3 : ℝ) ^ j + 1)
      ≤ (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) := by gcongr
    _ ≤ _ := hcap j

def scaledRequest_C12C {j : ℕ} (X : BlockState_C11W pBase C P g j) (ℓ : BlockLookahead_C11W X)
    (req : BlockRequest_C11W) : BlockRequest_C11W :=
  ⟨req.epsCut, req.Dcut, req.mcut,
    min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1)))⟩

theorem exists_budget_tower_scaled_C12C {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} {Λrec : ℝ}
    (hΛ : 0 < Λrec) (Cderiv : ℝ≥0) (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (hstep : ∀ j, BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState_C11W pBase C P g 0) (hX₀ : Inv_C11W Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower_C11W pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ ∧ ∀ j,
      (BudgetCertificate_C11GT2 Λrec Cderiv j (T.block j) (T.lookahead j) (T.request j) ∧
        RequestCofinal_C11W4 j (T.request j) ∧ (T.request j).accuracyCap ≤ δ₀) ∧
      (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
        (T.lookahead j).rNext := by
  refine tower_of_blockSteps_policy_C11Q6
    (fun j X ℓ req => (BudgetCertificate_C11GT2 Λrec Cderiv j X ℓ req ∧
      RequestCofinal_C11W4 j req ∧ req.accuracyCap ≤ δ₀) ∧
      req.accuracyCap * X.radius * ((3 : ℝ) ^ j + 1) ≤ ℓ.rNext)
    (fun j X _ ℓ hℓ => ?_) hstep X₀ hX₀ hhist hrad
  obtain ⟨req, hready, hcert, hcof, hδ⟩ :=
    budgetChoice_certified_C11GT2 hΛ Cderiv δ₀ hδ₀ j X hℓ.rNext_pos
  have hr := X.radius_pos
  have hc : (0 : ℝ) < X.radius * ((3 : ℝ) ^ j + 1) := by positivity
  have hs : 0 < ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1)) := div_pos hℓ.rNext_pos hc
  refine ⟨scaledRequest_C12C X ℓ req, ⟨lt_min hready.cap_pos hs,
    (min_le_left _ _).trans hready.cap_le_level, (min_le_left _ _).trans hready.cap_le_quarter,
    hready.epsCut_pos, hready.Dcut_pos⟩,
    ⟨hcert.mono le_rfl le_rfl le_rfl (min_le_left _ _), hcof, (min_le_left _ _).trans hδ⟩, ?_⟩
  change min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1))) * X.radius *
    ((3 : ℝ) ^ j + 1) ≤ ℓ.rNext
  calc min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1))) * X.radius *
        ((3 : ℝ) ^ j + 1)
      = min req.accuracyCap (ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1))) *
          (X.radius * ((3 : ℝ) ^ j + 1)) := by ring
    _ ≤ ℓ.rNext / (X.radius * ((3 : ℝ) ^ j + 1)) * (X.radius * ((3 : ℝ) ^ j + 1)) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
    _ = ℓ.rNext := div_mul_cancel₀ _ hc.ne'

theorem haccuracy_of_scrsPlus_C12H {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower_C11W pB Γ P g Cdist cMax Dstar εReserve}
    (hcap : ∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
      (T.lookahead j).rNext)
    (h : SameConstructionRetentionSupplyPlus_C11GT6 T) :
    ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters)
      (_records : CutoffRecords_C11S F₀ q₀),
      F₀.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q₀.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) ∧
      q₀.recenterConstant = pB.recenterConstant ∧ AntitoneOn q₀.neckRadius (Ici 0) ∧
      Tendsto q₀.delta atTop (𝓝 0) ∧
      ∀ u : ℝ, 0 ≤ u → q₀.delta u ^ 2 * q₀.neckRadius u < q₀.neckRadius (2 * u) / (u + 1) := by
  obtain ⟨F₀, q₀, records, hT, hdiag, hΛ, hanti, hlim⟩ := obsLink_of_scrsPlus_C12H h
  exact ⟨F₀, q₀, records, hT, hdiag, hΛ, hanti, hlim,
    hacc_of_chainDiagonal_C12H T.toChain q₀ hdiag
      (chainDiagonal_haccuracy_C12C T.toChain (chain_scale_of_tower_C12C T hcap))⟩

theorem exists_tower_q0_haccuracy_C12C (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ εS : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εS Γ) ∧
    ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve δ₀ : ℝ),
      0 < δ₀ →
      (∀ j, BlockStep_C11W pB Γ P g Cdist 1 (capWindowRadius_C11E + 1) εReserve j) →
      ∀ X₀ : BlockState_C11W pB Γ P g 0,
      Inv_C11W Cdist 1 (capWindowRadius_C11E + 1) εReserve X₀ →
      X₀.history = RetainedCoreHistory.atZero P g → X₀.radius ≤ 1 →
      pB.modelAccuracy ≤ εS Γ → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∃ T : BlockTower_C11W pB Γ P g Cdist 1 (capWindowRadius_C11E + 1) εReserve,
        (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γ.Ctime j (T.block j)
          (T.lookahead j) (T.request j) ∧ RequestCofinal_C11W4 j (T.request j)) ∧
        SameConstructionRetentionSupplyPlus_C11GT6 T ∧
        ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters)
          (_records : CutoffRecords_C11S F₀ q₀),
          F₀.tower = T.toChain.tower ∧
          (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
            q₀.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) ∧
          ∀ u : ℝ, 0 ≤ u →
            q₀.delta u ^ 2 * q₀.neckRadius u < q₀.neckRadius (2 * u) / (u + 1) := by
  obtain ⟨εS, hεS, hprod⟩ := sameConstructionRetentionSupplyPlus_of_tower_C11GT6 P g
  refine ⟨εS, hεS, ?_⟩
  intro pB Γ Cdist εReserve δ₀ hδ₀ hstep X₀ hX₀ hhist hrad hacc hrB hoB
  have hΛ : 0 < pB.recenterConstant := by linarith [pB.recenterConstant_ge_four]
  obtain ⟨T, -, hT⟩ := exists_budget_tower_scaled_C12C hΛ Γ.Ctime δ₀ hδ₀ hstep X₀ hX₀ hhist hrad
  have hQ : ∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γ.Ctime j (T.block j)
      (T.lookahead j) (T.request j) ∧ RequestCofinal_C11W4 j (T.request j) :=
    fun j => ⟨(hT j).1.1, (hT j).1.2.1⟩
  have hS := hprod Cdist εReserve T hQ hacc hrB hoB
  obtain ⟨F₀, q₀, records, hTw, hdiag, -, -, -, hacc'⟩ :=
    haccuracy_of_scrsPlus_C12H (fun j => (hT j).2) hS
  exact ⟨T, hQ, hS, F₀, q₀, records, hTw, hdiag, hacc'⟩

end DifferentialGeometry.RicciFlow.LongTime

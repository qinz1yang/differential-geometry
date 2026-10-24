import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopFwd
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DeltaKnob
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Analysis.Calculus.RealInequalities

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

theorem preparedSpatialHorizon_lt_succ_C12H (n : ℕ) :
    preparedSpatialHorizon n < preparedSpatialHorizon (n + 1) := by
  cases n with
  | zero => norm_num [preparedSpatialHorizon]
  | succ k =>
    change (3 : ℝ) ^ k < 3 ^ (k + 1)
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k)

theorem chainState_delta_eq_accuracy (S : PreparedSpatialChain pBase C P g) (N : ℕ) :
    ∀ t : ℝ, 0 < t → ∃ n : ℕ, n ≤ N ∧ (S.state (N + 1)).parameters.delta t = S.accuracy n := by
  induction N with
  | zero =>
    intro t ht
    have hE : preparedSpatialHorizon 0 < t := by
      change (0 : ℝ) < t
      exact ht
    exact ⟨0, le_rfl, (S.successor 0).delta_after t hE⟩
  | succ N ih =>
    intro t ht
    by_cases hE : preparedSpatialHorizon (N + 1) < t
    · exact ⟨N + 1, le_rfl, (S.successor (N + 1)).delta_after t hE⟩
    · obtain ⟨n, hn, h⟩ := ih t ht
      refine ⟨n, hn.trans (Nat.le_succ N), ?_⟩
      rw [((S.successor (N + 1)).parameters_past t (not_lt.mp hE)).1, h]

theorem chainDiagonal_delta_eq_accuracy (S : PreparedSpatialChain pBase C P g) {t : ℝ}
    (ht : 0 < t) : ∃ n : ℕ, (chainDiagonal S).delta t = S.accuracy n := by
  obtain ⟨n, -, h⟩ := chainState_delta_eq_accuracy S (Nat.ceil t) t ht
  exact ⟨n, h⟩

theorem tower_accuracy_le_base {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (n : ℕ) :
    T.accuracy n ≤ (T.block 0).parameters.delta 0 / 4 := by
  induction n with
  | zero =>
    exact BlockTower.toChain_accuracy_le_quarter T 0
  | succ n ih =>
    have h := BlockTower.toChain_accuracy_le_quarter T (n + 1)
    have hd : (T.block (n + 1)).parameters.delta (preparedSpatialHorizon (n + 1)) =
        T.accuracy n :=
      (T.extension n).successor.delta_after _ (preparedSpatialHorizon_lt_succ_C12H n)
    have hpos : 0 < T.accuracy n := (T.extension n).accuracy_pos
    change T.accuracy (n + 1) ≤ _ at h
    rw [hd] at h
    linarith

theorem recenter_global_iff_base {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (∀ t : ℝ, 0 ≤ t → Λ * q.delta t ≤ 1 / 2) ↔ Λ * (T.block 0).parameters.delta 0 ≤ 1 / 2 := by
  have hbase : 0 < (T.block 0).parameters.delta 0 :=
    (T.block 0).parameters.delta_pos 0 le_rfl
  have h0 : q.delta 0 = (T.block 0).parameters.delta 0 := by
    rw [hq 0 le_rfl, DifferentialGeometry.RicciFlow.LongTime.chainDiagonal_delta_zero,
      BlockTower.toChain_state T 0]
  have hquarter : ∀ t : ℝ, 0 < t → q.delta t ≤ (T.block 0).parameters.delta 0 / 4 := by
    intro t ht
    obtain ⟨n, hn⟩ := chainDiagonal_delta_eq_accuracy T.toChain ht
    rw [hq t ht.le, hn]
    exact tower_accuracy_le_base T n
  exact DifferentialGeometry.Analysis.Calculus.mul_le_half_iff_of_le_quarter
    hbase h0 hquarter hΛ

theorem not_recenter_global_of_half {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t)
    (hhalf : (T.block 0).parameters.delta 0 = 1 / 2) {Λ : ℝ} (hΛ : 4 ≤ Λ) :
    ¬ ∀ t : ℝ, 0 ≤ t → Λ * q.delta t ≤ 1 / 2 := by
  rw [recenter_global_iff_base T q hq (by linarith), hhalf]
  intro h
  linarith

theorem exists_recenter_bad_twin (q : CutoffParameters) :
    ∃ q' : CutoffParameters, q'.delta = q.delta ∧ q'.neckRadius = q.neckRadius ∧
      ¬ ∀ t : ℝ, 0 ≤ t → q'.recenterConstant * q'.delta t ≤ 1 / 2 := by
  have hd : 0 < q.delta 0 := q.delta_pos 0 le_rfl
  let q' : CutoffParameters :=
    { q with
      recenterConstant := max 4 (q.delta 0)⁻¹
      recenterConstant_ge_four := le_max_left _ _ }
  refine ⟨q', rfl, rfl, ?_⟩
  intro h
  have h0 := h 0 le_rfl
  change max 4 (q.delta 0)⁻¹ * q.delta 0 ≤ 1 / 2 at h0
  have h1 : (q.delta 0)⁻¹ * q.delta 0 ≤ max 4 (q.delta 0)⁻¹ * q.delta 0 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le
  rw [inv_mul_cancel₀ hd.ne'] at h1
  linarith

theorem not_obsLink_global (S : PreparedSpatialChain pBase C P g)
    (hlim : Tendsto (chainDiagonal S).delta atTop (𝓝 0)) :
    ¬ ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      (S.observation n).parameters.delta t = (chainDiagonal S).delta t := by
  intro h
  have ha : 0 < S.accuracy 0 := S.accuracy_pos 0
  obtain ⟨t, ht⟩ := ((hlim.eventually (gt_mem_nhds ha)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hE : preparedSpatialHorizon 0 < t := by
    change (0 : ℝ) < t
    exact ht.2
  have h0 : (S.observation 0).parameters.delta t = S.accuracy 0 :=
    (S.successor 0).delta_after t hE
  rw [h 0 t ht.2.le] at h0
  linarith [ht.1]

theorem obsLink_of_scrsPlus {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (h : SameConstructionRetentionSupplyPlus T) :
    ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters)
      (_records : CutoffRecords F₀ q₀),
      F₀.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal T.toChain).delta t ∧
        q₀.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      q₀.recenterConstant = pB.recenterConstant ∧ AntitoneOn q₀.neckRadius (Ici 0) ∧
      Tendsto q₀.delta atTop (𝓝 0) := by
  obtain ⟨F₀, q₀, -, records, ⟨hT, hdiag, hst⟩, -, -, ⟨-, hanti, hlim⟩, -⟩ := h
  exact ⟨F₀, q₀, records, hT, hdiag, hst.2.2.2.2, hanti, hlim⟩

theorem recenter_q0_iff_base {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (h : SameConstructionRetentionSupplyPlus T) :
    ∃ (F₀ : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q₀ : CutoffParameters)
      (_records : CutoffRecords F₀ q₀),
      (∀ t : ℝ, 0 ≤ t → q₀.delta t = (chainDiagonal T.toChain).delta t ∧
        q₀.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      ((∀ t : ℝ, 0 ≤ t → q₀.recenterConstant * q₀.delta t ≤ 1 / 2) ↔
        pB.recenterConstant * (T.block 0).parameters.delta 0 ≤ 1 / 2) := by
  obtain ⟨F₀, q₀, records, -, hdiag, hΛ, -, -⟩ := obsLink_of_scrsPlus h
  refine ⟨F₀, q₀, records, hdiag, ?_⟩
  rw [hΛ]
  exact recenter_global_iff_base T q₀ (fun t ht => (hdiag t ht).1)
    (by linarith [pB.recenterConstant_ge_four])

theorem hacc_of_chainDiagonal (S : PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
      q.neckRadius t = (chainDiagonal S).neckRadius t)
    (hD : ∀ u : ℝ, 0 ≤ u → (chainDiagonal S).delta u ^ 2 *
      (chainDiagonal S).neckRadius u < (chainDiagonal S).neckRadius (2 * u) / (u + 1)) :
    ∀ u : ℝ, 0 ≤ u → q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1) := by
  intro u hu
  have h2u : 0 ≤ 2 * u := by linarith
  rw [(hq u hu).1, (hq u hu).2, (hq (2 * u) h2u).2]
  exact hD u hu

end DifferentialGeometry.RicciFlow.LongTime

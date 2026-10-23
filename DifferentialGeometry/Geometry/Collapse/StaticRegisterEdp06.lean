import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterV4
import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterV2
import DifferentialGeometry.Geometry.Collapse.StaticCounterexamples
import DifferentialGeometry.Geometry.Metric.Approximation.LowDimensionalRankApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterNbCw
import DifferentialGeometry.Geometry.Fibration.EdgeCollarCircleApplications
import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4Applications

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

theorem ClosedRegisterV4.edp06_side_VAL6 {D : ClosedEarlyData} {T : ClosedThresholdsV4 D}
    (R : ClosedRegisterV4 D T) :
    3 * R.later.circle.βc ≤ R.β 2 ∧ R.β 2 < 1 ∧ 0 ≤ R.later.circle.γ ∧ 1 ≤ R.later.excl.Δ := by
  refine ⟨R.three_mul_βc_le_β_two_VAL6, ?_, R.later.γ_pos.le, ?_⟩
  · rw [R.β_two_VAL6]
    have := R.later.β₂_lt_audit_VAL6
    linarith
  · have := R.later.hundred_lt_Δ_VAL6
    linarith

theorem ClosedFamilyInstanceV4.no_three_VAL6 {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedThresholdsV4 D} {R : ClosedRegisterV4 D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceV4 K R M δ εr Λz) (hex : Lc18ExclusionOutV4 R M) (x : M.X) :
    ¬ @HasEuclideanSplitting.{0, 0} M.X (M.mX.rescale (F.ρ x)⁻¹ (inv_pos.mpr (F.ρ_pos x))) x 3
      (R.β 3) := by
  rw [ClosedRegisterV4.β_three_VAL6]
  exact hex x (F.ρ x) (F.ρ_pos x) (F.ρ_bounds x).1.le (F.ρ_bounds x).2.le

theorem ClosedFamilyInstanceV4.edp06_collar_circle_VAL6 {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedThresholdsV4 D} {R : ClosedRegisterV4 D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceV4 K R M δ εr Λz) (hex : Lc18ExclusionOutV4 R M) {h : ℝ}
    (hh : h ≤ 1 / 1000) {j : M.X} (hj : j ∈ F.family.edge.centres) {x : M.X}
    (hx : dist x j < 100 * R.later.excl.Δ * F.ρ j)
    (hη : let c := F.family.edge.chart j hj
      let hMc : CompleteSpace M.X := complete_of_compact
      letI := M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
      letI := radialScaledBundle M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
      letI : IsContinuousRiemannianBundle E3 (fun x : M.X => TangentSpace 𝓘(ℝ, E3) x) :=
        radialScaledContinuous M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
      letI : IsRiemannianManifold 𝓘(ℝ, E3) M.X :=
        radialScaledManifold (m := M.mX) M.gX M.hmetric (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
      letI : CompleteSpace M.X :=
        (M.mX.rescale_completeSpace_iff (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))).mpr hMc
      |c.coord x| < 401 / 100 * R.later.excl.Δ)
    (ht : |F.family.edge.smoothing x / F.ρ x - 4 * R.later.excl.Δ| < h) :
    x ∈ scaledSplittingStratum.{0, 0} F.ρ F.ρ_pos R.β 2 ∧
      ∃ a, ∃ ha : a ∈ F.family.circle.centres, dist x a < 2 * F.ρ a ∧
        (let c := F.family.circle.chart a ha
         letI := M.mX.rescale (F.ρ a)⁻¹ (inv_pos.mpr (F.ρ_pos a))
         ‖c.coord x‖ < 2 * (1 + R.later.circle.γ)) := by
  obtain ⟨h3βc, hβ2, hγ, hΔ⟩ := R.edp06_side_VAL6
  exact edp06_collar_circle_C14 F.family h3βc hβ2 hγ hΔ hh hj hx hη ht (F.no_three_VAL6 hex x)

namespace PartialClosedThresholdValidityV4

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedThresholdsV4 D}

theorem edp06_on_tail_VAL6 (hv : PartialClosedThresholdValidityV4 K A Wseq gseq D T)
    (hf : ∀ m, ClosedMemberFacts (Wseq m)) (R : ClosedRegisterV4 D T) :
    ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
      ∃ F : ClosedFamilyInstanceV4 K R M δ εr Λz,
      ∀ h : ℝ, h ≤ 1 / 1000 → ∀ j (hj : j ∈ F.family.edge.centres) (x : M.X),
        dist x j < 100 * R.later.excl.Δ * F.ρ j →
        (let c := F.family.edge.chart j hj
         let hMc : CompleteSpace M.X := complete_of_compact
         letI := M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
         letI := radialScaledBundle M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
         letI : IsContinuousRiemannianBundle E3 (fun x : M.X => TangentSpace 𝓘(ℝ, E3) x) :=
           radialScaledContinuous M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
         letI : IsRiemannianManifold 𝓘(ℝ, E3) M.X :=
           radialScaledManifold (m := M.mX) M.gX M.hmetric (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
         letI : CompleteSpace M.X :=
           (M.mX.rescale_completeSpace_iff (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))).mpr hMc
         |c.coord x| < 401 / 100 * R.later.excl.Δ) →
        |F.family.edge.smoothing x / F.ρ x - 4 * R.later.excl.Δ| < h →
        x ∈ scaledSplittingStratum.{0, 0} F.ρ F.ρ_pos R.β 2 ∧
          ∃ a, ∃ ha : a ∈ F.family.circle.centres, dist x a < 2 * F.ρ a ∧
            (let c := F.family.circle.chart a ha
             letI := M.mX.rescale (F.ρ a)⁻¹ (inv_pos.mpr (F.ρ_pos a))
             ‖c.coord x‖ < 2 * (1 + R.later.circle.γ)) := by
  obtain ⟨εrF, δ'F, ΛzF, hfam⟩ := hv.family hf
  obtain ⟨-, -, -, -, -, -, δ, -, -, ht⟩ := hfam R
  refine ⟨δ, εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁, ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -, hex⟩ := ht m hm
  exact ⟨M, F, fun h hh j hj x hx hη hsm => F.edp06_collar_circle_VAL6 hex hh hj hx hη hsm⟩

end PartialClosedThresholdValidityV4

theorem exists_partialClosedThresholdValidityV4Rows_edp06_VAL6 (K : ℕ) (hK : 10 ≤ K)
    (A : ℝ → ℝ) (hA : ∀ x, 0 < x → 0 < A x) (Wseq : ℕ → CompactCarrier.{u})
    (gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier)
    (hf : ∀ m, ClosedMemberFacts (Wseq m))
    (hg : ∀ m, closedCollapseHypotheses (Wseq m) (gseq m) K A (closedCounterexampleRatio (m + 2))) :
    ∃ T : ClosedThresholdsV4 (earlyDataSharedV4 K),
      PartialClosedThresholdValidityV4Rows K A Wseq gseq (earlyDataSharedV4 K) T ∧
      T.Nb = sharedNb_VAL6 ∧ T.cw = sharedCw_VAL6 ∧
      ∀ R : ClosedRegisterV4 (earlyDataSharedV4 K) T,
        3 * R.later.circle.βc ≤ R.β 2 ∧ R.β 3 ≤ threeSplittingExclusionThreshold.{0, 0} ∧
        ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : ClosedModel (Wseq m) (gseq m),
          ∃ F : ClosedFamilyInstanceV4 K R M δ εr Λz,
          ∀ h : ℝ, h ≤ 1 / 1000 → ∀ j (hj : j ∈ F.family.edge.centres) (x : M.X),
            dist x j < 100 * R.later.excl.Δ * F.ρ j →
            (let c := F.family.edge.chart j hj
             let hMc : CompleteSpace M.X := complete_of_compact
             letI := M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
             letI := radialScaledBundle M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
             letI : IsContinuousRiemannianBundle E3 (fun x : M.X => TangentSpace 𝓘(ℝ, E3) x) :=
               radialScaledContinuous M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
             letI : IsRiemannianManifold 𝓘(ℝ, E3) M.X :=
               radialScaledManifold (m := M.mX) M.gX M.hmetric (F.ρ j)⁻¹
                 (inv_pos.mpr (F.ρ_pos j))
             letI : CompleteSpace M.X :=
               (M.mX.rescale_completeSpace_iff (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))).mpr hMc
             |c.coord x| < 401 / 100 * R.later.excl.Δ) →
            |F.family.edge.smoothing x / F.ρ x - 4 * R.later.excl.Δ| < h →
            x ∈ scaledSplittingStratum.{0, 0} F.ρ F.ρ_pos R.β 2 ∧
              ∃ a, ∃ ha : a ∈ F.family.circle.centres, dist x a < 2 * F.ρ a ∧
                (let c := F.family.circle.chart a ha
                 letI := M.mX.rescale (F.ρ a)⁻¹ (inv_pos.mpr (F.ρ_pos a))
                 ‖c.coord x‖ < 2 * (1 + R.later.circle.γ)) := by
  obtain ⟨T, hv, hNb, hcw⟩ :=
    exists_partialClosedThresholdValidityV4Rows_nbcw_VAL6 K hK A hA Wseq gseq hf hg
  exact ⟨T, hv, hNb, hcw, fun R => ⟨R.three_mul_βc_le_β_two_VAL6,
    hv.toPartialClosedThresholdValidityV4.β_three_le_VAL6 R,
    hv.toPartialClosedThresholdValidityV4.edp06_on_tail_VAL6 hf R⟩⟩

theorem ClosedRegisterV4.β_ne_c14PreFinal_VAL6 {D : ClosedEarlyData} {T : ClosedThresholdsV4 D}
    (hT : T.lc18 ≤ threeSplittingExclusionThreshold.{0, 0}) (R : ClosedRegisterV4 D T)
    (P : C14PreFinal) : P.β ≠ R.β := by
  intro h
  have h1 := P.β_three
  have h2 : R.β 3 < threeSplittingExclusionThreshold.{0, 0} := by
    rw [R.β_three_VAL6]
    exact R.later.β₃_lt.trans_le hT
  rw [h] at h1
  linarith

def ClosedThresholdsV4.withCollarβ₂_VAL6 {D : ClosedEarlyData} (U : ClosedThresholdsV4 D) :
    ClosedThresholdsV4 D :=
  { U with
    β₂Up := fun st cp β₃ => min (U.β₂Up st cp β₃) (posOr_VAL3 (cp.γc / 1000))
    β₂Up_pos := fun st cp β₃ => lt_min (U.β₂Up_pos st cp β₃) (posOr_pos_VAL3 _) }

theorem ClosedRegisterV4.β₂_lt_γc_of_below_VAL6 {D : ClosedEarlyData} {T U : ClosedThresholdsV4 D}
    (h : ClosedStrategyBelowV4 T U.withCollarβ₂_VAL6) (R : ClosedRegisterV4 D T) :
    R.later.excl.β₂ < R.later.circle.γc / 1000 := by
  have h1 := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (h.β₂Up_le _ _ _)
  have hγc := R.later.γc_pos
  have h2 : U.withCollarβ₂_VAL6.β₂Up R.stage R.later.circle.toPrefixV4 R.later.excl.β₃ ≤
      R.later.circle.γc / 1000 := by
    change min _ (posOr_VAL3 (R.later.circle.γc / 1000)) ≤ _
    rw [posOr_eq_VAL3 (by positivity)]
    exact min_le_right _ _
  exact h1.trans_le h2

def BoundaryThresholdsV4.withVsCap_VAL6 {D : BoundaryEarlyData} (Tb : BoundaryThresholdsV4 D) :
    BoundaryThresholdsV4 D :=
  { Tb with
    interior := fun ϑ sh bc =>
      { Tb.interior ϑ sh bc with
        errorsUp := fun st ci ex =>
          min ((Tb.interior ϑ sh bc).errorsUp st ci ex) (posOr_VAL3 (ϑ 2 / 4))
        errorsUp_pos := fun st ci ex =>
          lt_min ((Tb.interior ϑ sh bc).errorsUp_pos st ci ex) (posOr_pos_VAL3 _) } }

theorem BoundaryRegisterV4.ve_lt_ϑ_VAL6 {D : BoundaryEarlyData} {Tb : BoundaryThresholdsV4 D}
    (R : BoundaryRegisterV4 D Tb.withVsCap_VAL6) : R.later.err.co.ve < R.ϑ 2 / 4 := by
  have h := R.later.ve_lt.trans_le (min_le_right _ _)
  have hϑ := R.ϑ_pos 2
  have h2 : (Tb.withVsCap_VAL6.toClosed R.ϑ R.shortErr R.bcgErr).errorsUp R.stage R.later.circle
      R.later.excl ≤ R.ϑ 2 / 4 := by
    change min _ (posOr_VAL3 (R.ϑ 2 / 4)) ≤ _
    rw [posOr_eq_VAL3 (by positivity)]
    exact min_le_right _ _
  exact h.trans_le h2

theorem ClosedRegisterV4.β₂_lt_γc_VAL6 {D : ClosedEarlyData} {U : ClosedThresholdsV4 D}
    (R : ClosedRegisterV4 D U.withCollarβ₂_VAL6) :
    R.later.excl.β₂ < R.later.circle.γc / 1000 := by
  have h1 := R.later.β₂_lt.trans_le (min_le_left _ _)
  have hγc := R.later.γc_pos
  have h2 : U.withCollarβ₂_VAL6.β₂Up R.stage R.later.circle.toPrefixV4 R.later.excl.β₃ ≤
      R.later.circle.γc / 1000 := by
    change min _ (posOr_VAL3 (R.later.circle.γc / 1000)) ≤ _
    rw [posOr_eq_VAL3 (by positivity)]
    exact min_le_right _ _
  exact h1.trans_le h2

theorem unit_staged_caps_VAL6 :
    (∃ R : ClosedRegisterV4 unitClosedEarlyData unitClosedThresholdsV4.withCollarβ₂_VAL6,
      R.later.excl.β₂ < R.later.circle.γc / 1000 ∧ 3 * R.later.circle.βc ≤ R.β 2) ∧
    ∃ R : BoundaryRegisterV4 unitBoundaryEarlyDataV2 unitBoundaryThresholdsV4.withVsCap_VAL6,
      R.later.err.co.ve < R.ϑ 2 / 4 := by
  obtain ⟨R⟩ := exists_closedRegisterV4 unitClosedEarlyData unitClosedThresholdsV4.withCollarβ₂_VAL6
  obtain ⟨Rb⟩ := exists_boundaryRegisterV4 unitBoundaryEarlyDataV2
    unitBoundaryThresholdsV4.withVsCap_VAL6
  exact ⟨⟨R, R.β₂_lt_γc_VAL6, R.three_mul_βc_le_β_two_VAL6⟩, Rb, Rb.ve_lt_ϑ_VAL6⟩

end DifferentialGeometry.Geometry.Collapse

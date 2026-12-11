module

public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeCollarCircleApplications
public import DifferentialGeometry.Geometry.Collapse.BoundaryStaticRegister
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseRegisterExamples
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterCore
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterPartialRowsStrategy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem ClosedStaticRegister.side {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) :
    3 * R.later.circle.βc ≤ R.β 2 ∧ R.β 2 < 1 ∧ 0 ≤ R.later.circle.γ ∧ 1 ≤ R.later.excl.Δ := by
  refine ⟨R.three_mul_βc_le_β_two, ?_, R.later.γ_pos.le, ?_⟩
  · rw [R.β_two]
    have := R.later.β₂_lt_audit
    linarith
  · have := R.later.hundred_lt_Δ
    linarith

theorem ClosedFamilyInstanceAtRegister.no_three {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (hex : noThreeSplittingOnScaleWindow R M) (x : M.X) :
    ¬ @DifferentialGeometry.Geometry.Metric.Approximation.SplittingRank.HasEuclideanSplitting.{0, 0} M.X (M.mX.rescale (F.ρ x)⁻¹ (inv_pos.mpr (F.ρ_pos x))) x 3
      (R.β 3) := by
  rw [ClosedStaticRegister.β_three]
  exact hex x (F.ρ x) (F.ρ_pos x) (F.ρ_bounds x).1.le (F.ρ_bounds x).2.le

theorem ClosedFamilyInstanceAtRegister.collar_circle {K : ℕ} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (hex : noThreeSplittingOnScaleWindow R M) {h : ℝ}
    (hh : h ≤ 1 / 1000) {j : M.X} (hj : j ∈ F.family.edge.centres) {x : M.X}
    (hx : dist x j < 100 * R.later.excl.Δ * F.ρ j)
    (hη : let c := F.family.edge.chart j hj
      let hMc : CompleteSpace M.X := complete_of_compact
      letI := M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
      letI := radialScaledBundle M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
      letI : IsContinuousRiemannianBundle E3 (fun x : M.X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((F.ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (F.ρ_pos j)) 2) M.gX).toContinuousRiemannianMetric)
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
  obtain ⟨h3βc, hβ2, hγ, hΔ⟩ := R.side
  exact Collapse.collar_circle F.family h3βc hβ2 hγ hΔ hh hj hx hη ht (F.no_three hex x)

namespace PartialClosedStaticThresholdValidity

variable {K : ℕ} {A : ℝ → ℝ} {Wseq : ℕ → CompactCarrier.{u}}
  {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier}
  {D : ClosedEarlyData} {T : ClosedStaticThresholds D}

theorem on_tail (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m)) (R : ClosedStaticRegister D T) :
    ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      ∃ F : ClosedFamilyInstanceAtRegister K R M δ εr Λz,
      ∀ h : ℝ, h ≤ 1 / 1000 → ∀ j (hj : j ∈ F.family.edge.centres) (x : M.X),
        dist x j < 100 * R.later.excl.Δ * F.ρ j →
        (let c := F.family.edge.chart j hj
         let hMc : CompleteSpace M.X := complete_of_compact
         letI := M.mX.rescale (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
         letI := radialScaledBundle M.gX (F.ρ j)⁻¹ (inv_pos.mpr (F.ρ_pos j))
         letI : IsContinuousRiemannianBundle E3 (fun x : M.X => TangentSpace 𝓘(ℝ, E3) x) :=
           Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((F.ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (F.ρ_pos j)) 2) M.gX).toContinuousRiemannianMetric)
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
  exact ⟨M, F, fun h hh j hj x hx hη hsm => F.collar_circle hex hh hj hx hη hsm⟩

end PartialClosedStaticThresholdValidity

theorem ClosedStaticRegister.beta_ne_localChartFamilyBeta {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (hT : T.threeSplittingExclusionBound ≤ threeSplittingExclusionThreshold.{0, 0}) (R : ClosedStaticRegister D T)
    (P : LocalChartFamilyParameters) : P.β ≠ R.β := by
  intro h
  have h1 := P.β_three
  have h2 : R.β 3 < threeSplittingExclusionThreshold.{0, 0} := by
    rw [R.β_three]
    exact R.later.β₃_lt.trans_le hT
  rw [h] at h1
  linarith

def ClosedStaticThresholds.withCollarβ₂ {D : ClosedEarlyData} (U : ClosedStaticThresholds D) :
    ClosedStaticThresholds D :=
  { U with
    β₂Up := fun st cp β₃ => min (U.β₂Up st cp β₃) (posOr (cp.γc / 1000))
    β₂Up_pos := fun st cp β₃ => lt_min (U.β₂Up_pos st cp β₃) (posOr_pos _) }

theorem ClosedStaticRegister.β₂_lt_γc_of_below {D : ClosedEarlyData} {T U : ClosedStaticThresholds D}
    (h : ClosedStrategyBelow T U.withCollarβ₂) (R : ClosedStaticRegister D T) :
    R.later.excl.β₂ < R.later.circle.γc / 1000 := by
  have h1 := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (h.β₂Up_le _ _ _)
  have hγc := R.later.γc_pos
  have h2 : U.withCollarβ₂.β₂Up R.stage R.later.circle.toPrefix R.later.excl.β₃ ≤
      R.later.circle.γc / 1000 := by
    change min _ (posOr (R.later.circle.γc / 1000)) ≤ _
    rw [posOr_eq (by positivity)]
    exact min_le_right _ _
  exact h1.trans_le h2

def BoundaryStaticThresholds.withVsCap {D : BoundaryEarlyData} (Tb : BoundaryStaticThresholds D) :
    BoundaryStaticThresholds D :=
  { Tb with
    interior := fun ϑ sh bc =>
      { Tb.interior ϑ sh bc with
        errorsUp := fun st ci ex =>
          min ((Tb.interior ϑ sh bc).errorsUp st ci ex) (posOr (ϑ 2 / 4))
        errorsUp_pos := fun st ci ex =>
          lt_min ((Tb.interior ϑ sh bc).errorsUp_pos st ci ex) (posOr_pos _) } }

theorem BoundaryStaticRegister.ve_lt_ϑ {D : BoundaryEarlyData} {Tb : BoundaryStaticThresholds D}
    (R : BoundaryStaticRegister D Tb.withVsCap) : R.later.err.co.ve < R.ϑ 2 / 4 := by
  have h := R.later.ve_lt.trans_le (min_le_right _ _)
  have hϑ := R.ϑ_pos 2
  have h2 : (Tb.withVsCap.toClosed R.ϑ R.shortErr R.bcgErr).errorsUp R.stage R.later.circle
      R.later.excl ≤ R.ϑ 2 / 4 := by
    change min _ (posOr (R.ϑ 2 / 4)) ≤ _
    rw [posOr_eq (by positivity)]
    exact min_le_right _ _
  exact h.trans_le h2

theorem ClosedStaticRegister.β₂_lt_γc {D : ClosedEarlyData} {U : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D U.withCollarβ₂) :
    R.later.excl.β₂ < R.later.circle.γc / 1000 := by
  have h1 := R.later.β₂_lt.trans_le (min_le_left _ _)
  have hγc := R.later.γc_pos
  have h2 : U.withCollarβ₂.β₂Up R.stage R.later.circle.toPrefix R.later.excl.β₃ ≤
      R.later.circle.γc / 1000 := by
    change min _ (posOr (R.later.circle.γc / 1000)) ≤ _
    rw [posOr_eq (by positivity)]
    exact min_le_right _ _
  exact h1.trans_le h2

theorem unit_staged_caps :
    (∃ R : ClosedStaticRegister unitClosedEarlyData unitClosedThresholdsStagedExtended.withCollarβ₂,
      R.later.excl.β₂ < R.later.circle.γc / 1000 ∧ 3 * R.later.circle.βc ≤ R.β 2) ∧
    ∃ R : BoundaryStaticRegister unitBoundaryEarlyData unitBoundaryThresholdsStagedExtended.withVsCap,
      R.later.err.co.ve < R.ϑ 2 / 4 := by
  obtain ⟨R⟩ := exists_closedStaticRegister unitClosedEarlyData unitClosedThresholdsStagedExtended.withCollarβ₂
  obtain ⟨Rb⟩ := exists_boundary_static_register unitBoundaryEarlyData
    unitBoundaryThresholdsStagedExtended.withVsCap
  exact ⟨⟨R, R.β₂_lt_γc, R.three_mul_βc_le_β_two⟩, Rb, Rb.ve_lt_ϑ⟩

end DifferentialGeometry.Geometry.Collapse

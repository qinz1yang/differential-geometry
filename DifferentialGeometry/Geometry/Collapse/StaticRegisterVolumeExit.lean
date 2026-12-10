module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.FirstScaleEverywhere
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.StandingSequence
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem ClosedStaticRegister.wPrime_pos {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    (R : ClosedStaticRegister D T) : 0 < closedWPrime R.later.scale := by
  have hw := R.later.w_pos
  have hΛ := R.later.Λ_pos
  unfold closedWPrime
  positivity

theorem ClosedFamilyInstanceAtRegister.volume_exit {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceAtRegister K R M δ εr Λz) (p : M.X) :
    0 < closedStaticVStar T R.later.scale ∧
      closedStaticVStar T R.later.scale ≤ (DifferentialGeometry.Geometry.Measure.ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 := by
  have h := Comparison.Volume.volume_lower_at_modified_scale_of_pos M.gX p R.wPrime_pos (F.ρ_pos p)
    (F.ρ_bounds p).2.le
  have he : closedStaticVStar T R.later.scale =
      closedWPrime R.later.scale / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) := by
    rw [closedStaticVStar, hv.I₁_eq]
  rw [he]
  exact h

theorem ClosedFamilyInstanceDensity.volume_exit {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    {R : ClosedStaticRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    (F : ClosedFamilyInstanceDensity K R M δ εr Λz) (p : M.X) :
    0 < closedStaticVStar T R.later.scale ∧
      closedStaticVStar T R.later.scale ≤ (DifferentialGeometry.Geometry.Measure.ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 :=
  F.toUnorientedInstance.volume_exit hv p

theorem PartialClosedStaticThresholdValidity.volume_exit_on_tail {K : ℕ} {A : ℝ → ℝ}
    {Wseq : ℕ → CompactCarrier.{u}}
    {gseq : ∀ m, SmoothRiemannianMetric (Wseq m).model (Wseq m).Carrier} {D : ClosedEarlyData}
    {T : ClosedStaticThresholds D} (hv : PartialClosedStaticThresholdValidity K A Wseq gseq D T)
    (hf : ∀ m, Boundary.ClosedMemberFacts (Wseq m)) (R : ClosedStaticRegister D T) :
    ∃ δ εr Λz : ℝ, ∀ m, R.later.tail ≤ m → ∃ M : Boundary.ClosedModel (Wseq m) (gseq m),
      ∃ F : ClosedFamilyInstanceAtRegister K R M δ εr Λz, ∀ p : M.X,
        0 < closedStaticVStar T R.later.scale ∧
          closedStaticVStar T R.later.scale ≤ (DifferentialGeometry.Geometry.Measure.ballVolume M.gX p (F.ρ p)).toReal / F.ρ p ^ 3 := by
  obtain ⟨εrF, δ'F, ΛzF, h⟩ := hv.family hf
  obtain ⟨-, -, -, -, -, -, δ, -, -, ht⟩ := h R
  refine ⟨δ, εrF R.stage R.later.circle R.later.excl R.later.err R.later.scale R.later.split.b
    R.later.split.β₁, ΛzF R.stage R.later.circle R.later.excl R.later.err R.later.scale
    R.later.split.b R.later.split.β₁, fun m hm => ?_⟩
  obtain ⟨M, ⟨F⟩, -⟩ := ht m hm
  exact ⟨M, F, fun p => F.volume_exit hv p⟩

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian Set
open DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem exists_level_point_between {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ a b c : ℝ} (hρ : 0 < ρ)
    {y₁ y₂ : M} (hy₁ : y₁ ∈ riemannianBallOf g p ρ) (hy₂ : y₂ ∈ riemannianBallOf g p ρ)
    (h₁ : metricScalarAt g y₁ ≤ a) (h₂ : b ≤ metricScalarAt g y₂) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∃ z ∈ riemannianBallOf g p ρ, metricScalarAt g z = c ∧ z ∈ connectedComponent p := by
  have hSigma_keep : SigmaCompactSpace M := ‹SigmaCompactSpace M›
  have hpc := isPathConnected_riemannianBallOf (I := ThreeModel) g p hρ
  have hpre := hpc.isConnected.isPreconnected
  have hpm : p ∈ riemannianBallOf g p ρ := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  obtain ⟨z, hz, hzc⟩ := hpre.intermediate_value hy₁ hy₂ hcont.continuousOn
    ⟨(h₁.trans hac), (hcb.trans h₂)⟩
  exact ⟨z, hz, hzc, hpre.subset_connectedComponent hpm hz⟩

theorem slice_level_point {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) (p : s.stage.Carrier) {ρ a b c : ℝ} (hρ : 0 < ρ)
    {y₁ y₂ : s.stage.Carrier} (hy₁ : y₁ ∈ riemannianBallOf s.metric p ρ)
    (hy₂ : y₂ ∈ riemannianBallOf s.metric p ρ)
    (h₁ : metricScalarAt s.metric y₁ ≤ a) (h₂ : b ≤ metricScalarAt s.metric y₂) (hac : a ≤ c)
    (hcb : c ≤ b) :
    ∃ z ∈ riemannianBallOf s.metric p ρ, metricScalarAt s.metric z = c ∧
      z ∈ connectedComponent p :=
  exists_level_point_between s.metric p hρ hy₁ hy₂ h₁ h₂ hac hcb

end DifferentialGeometry.RicciFlow.LongTime

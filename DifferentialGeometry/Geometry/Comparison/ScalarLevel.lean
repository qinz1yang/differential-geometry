module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

universe u

theorem scalar_le_mul_of_minimizing_segment_level
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M)
    {a b Λ C : ℝ} {γ : ℝ → M} (hab : a ≤ b) (hΛ : 0 < Λ)
    (hmin : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b,
      riemannianEDistOf g (γ v) (γ w) = ENNReal.ofReal |v - w|)
    (hcont : ContinuousOn (fun v => metricScalarAt g (γ v)) (Icc a b))
    (hleft : metricScalarAt g (γ a) < Λ)
    (hright : Λ < metricScalarAt g (γ b))
    (hlocal : ∀ v ∈ Icc a b, metricScalarAt g (γ v) = Λ → ∀ y,
      riemannianEDistOf g (γ v) y < ENNReal.ofReal (Real.sqrt Λ)⁻¹ →
        metricScalarAt g y ≤ C * Λ)
    (hlen : b - a < (Real.sqrt Λ)⁻¹) :
    metricScalarAt g (γ b) ≤ C * Λ := by
  obtain ⟨s, hs, hsΛ, -⟩ := hcont.exists_eq_and_forall_gt hab hleft.le hright
  have hsa : a ≤ s := hs.1
  have hsb : s < b := hs.2
  have hsab : s ∈ Icc a b := ⟨hsa, hsb.le⟩
  have hb : γ b ∈ riemannianBallOf g (γ s) (Real.sqrt Λ)⁻¹ := by
    change riemannianEDistOf g (γ s) (γ b) < ENNReal.ofReal (Real.sqrt Λ)⁻¹
    rw [hmin s hsab b ⟨hab, le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr hsb.le), neg_sub]
    exact (ENNReal.ofReal_lt_ofReal_iff
      (inv_pos.mpr (Real.sqrt_pos.mpr hΛ))).mpr (by linarith)
  exact hlocal s hsab hsΛ (γ b) hb

end DifferentialGeometry.Geometry

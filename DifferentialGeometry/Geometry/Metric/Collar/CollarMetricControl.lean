module

public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Geometry.Comparison.MetricDistanceTransfer
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric

public section

set_option autoImplicit false

noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal EuclideanSpace

namespace DifferentialGeometry.Geometry.Metric.Collar

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem collar_pathELength_bounds (C : Neck.CylinderReference)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder M ∞)
    {U : Set Neck.Cylinder} {times : Set ℝ} {order : ℕ} {eps : ℝ}
    {h : ℝ → SmoothRiemannianMetric Neck.CylinderModel Neck.Cylinder}
    (cmp : Neck.MetricComparisonOn h g F U times order eps) (hmetric : h 0 = C.metric 0)
    (heps : 0 ≤ eps) (hzero : 0 ∈ times)
    (hsource : U ⊆ F.source) {gamma : ℝ → Neck.Cylinder} {a b : ℝ}
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) Neck.CylinderModel 1 gamma (Icc a b))
    (hU : ∀ s ∈ Icc a b, gamma s ∈ U) :
    ENNReal.ofReal (Real.sqrt (1 - eps)) * metricPathELength (C.metric 0) gamma a b ≤
        metricPathELength (g 0) ((F : Neck.Cylinder → M) ∘ gamma) a b ∧
      metricPathELength (g 0) ((F : Neck.Cylinder → M) ∘ gamma) a b ≤
        ENNReal.ofReal (Real.sqrt (1 + eps)) * metricPathELength (C.metric 0) gamma a b := by
  have hFd : ∀ s ∈ Ioo a b, MDifferentiableAt Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (gamma s) := by
    intro s hs
    exact (F.contMDiffOn_toFun.contMDiffAt
      (F.open_source.mem_nhds (hsource (hU s ⟨hs.1.le, hs.2.le⟩)))).mdifferentiableAt
        (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  constructor
  · apply Comparison.metricPathELength_map_ge (C.metric 0) (g 0) (F : Neck.Cylinder → M)
      (Real.sqrt_nonneg _) hgamma hFd
    intro s hs v
    by_cases hle : eps ≤ 1
    · rw [Real.sq_sqrt (sub_nonneg.mpr hle)]
      have hh := (cmp.equivalence 0 hzero (gamma s) (hU s ⟨hs.1.le, hs.2.le⟩) v).1
      rwa [hmetric, cmp.pullback_eq 0 (gamma s) (hU s ⟨hs.1.le, hs.2.le⟩)] at hh
    · have hnonpos : 1 - eps ≤ 0 := by linarith
      rw [Real.sqrt_eq_zero_of_nonpos hnonpos]
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using
        DifferentialGeometry.metric_inner_self_nonneg (g 0) (F (gamma s))
          (mfderiv Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F (gamma s) v)
  · apply Comparison.metricPathELength_map_le (C.metric 0) (g 0) (F : Neck.Cylinder → M)
      (Real.sqrt_nonneg _) hgamma hFd
    intro s hs v
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1 + eps)]
    have hh := (cmp.equivalence 0 hzero (gamma s) (hU s ⟨hs.1.le, hs.2.le⟩) v).2
    rwa [hmetric, cmp.pullback_eq 0 (gamma s) (hU s ⟨hs.1.le, hs.2.le⟩)] at hh

end DifferentialGeometry.Geometry.Metric.Collar

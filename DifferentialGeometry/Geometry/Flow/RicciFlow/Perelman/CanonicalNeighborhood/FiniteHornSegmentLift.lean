module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornAnnulusCompactness
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornDefs
public import DifferentialGeometry.Geometry.Comparison.Ends.Collar
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRadial
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.BasisPoints
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRayRegularity
public import DifferentialGeometry.Geometry.Geodesic.Completion
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornBarrier

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_lift_completion_segment
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) (i : ℕ)
    {r : ℝ} (hr : 0 < r) (x : W)
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = H.endpoint) (hf1 : f ⟨1, by norm_num⟩ = x)
    (hfK : ∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i))
    (hfDist : ∀ s t, dist (f s) (f t) = r * dist s t) :
    ∃ a : DifferentialGeometry.Geometry.EndRay H.endpoint, a.length = r ∧ a.point r = x ∧
      ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) →
        (a.point (r * s) : UniformSpace.Completion W) = f s := by
  have hU : ∀ z, z ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) →
      z ≠ H.endpoint → ∃ y : W, (y : UniformSpace.Completion W) = z := by
    intro z hz hne
    obtain ⟨y, hy⟩ := Geometry.Neck.FiniteHorn.finiteHorn_mem_range_of_mem_closure_subend g H i hz hne
    exact ⟨y, hy⟩
  obtain ⟨a, haLength, haEnd, haPoint⟩ :=
    DifferentialGeometry.Geometry.EndRay.of_isometric_completionSegment
      (U := H.subend i) (e := H.endpoint) hU hr f hf0 hf1 hfK hfDist
  refine ⟨a, haLength, haEnd, ?_⟩
  intro s hs
  exact haPoint s hs

variable [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_completion_segment_eq_endRay
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : DifferentialGeometry.Geometry.EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = H.endpoint → f ⟨1, by norm_num⟩ = a.point r →
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i)) →
        (∀ s t, dist (f s) (f t) = r * dist s t) →
        ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → f s = (a.point (r * s) : UniformSpace.Completion W) := by
  obtain ⟨d, hd, hunique⟩ := Geometry.Neck.FiniteHorn.endRay_unique_inward g H
  refine ⟨d, hd, ?_⟩
  intro a r hr hrd i f hf0 hf1 hfK hfDist
  obtain ⟨b, hbLength, hbEnd, hbPoint⟩ :=
    DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_lift_completion_segment g H i hr (a.point r) f hf0 hf1 hfK hfDist
  have hagree := hunique a b r hr hrd (by rw [hbLength]) hbEnd.symm
  intro s hs
  have hparam : r * s ∈ Ioc (0 : ℝ) r :=
    ⟨mul_pos hr hs, by simpa only [mul_one] using mul_le_mul_of_nonneg_left s.property.2 hr.le⟩
  exact (hbPoint s hs).symm.trans (congrArg
    (fun x : W => (x : UniformSpace.Completion W)) (hagree (r * s) hparam).symm)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

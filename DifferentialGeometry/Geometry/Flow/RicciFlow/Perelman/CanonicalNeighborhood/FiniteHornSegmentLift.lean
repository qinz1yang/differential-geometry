module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornAnnulusCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornRayUniqueness

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold ThreeSpaceModel ∞ W]

private def _root_.DifferentialGeometry.Geometry.Neck.endRayOfGeneral {E : UniformSpace.Completion W}
    (a : DifferentialGeometry.Geometry.EndRay E) : Geometry.Neck.EndRay E where
  length := a.length
  length_pos := a.length_pos
  point := a.point
  radial := a.radial
  minimizing := a.minimizing

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_lift_completion_segment
    (g : SmoothRiemannianMetric ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) (i : ℕ)
    {r : ℝ} (hr : 0 < r) (x : W)
    (f : Icc (0 : ℝ) 1 → UniformSpace.Completion W)
    (hf0 : f ⟨0, by norm_num⟩ = H.endpoint) (hf1 : f ⟨1, by norm_num⟩ = x)
    (hfK : ∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i))
    (hfDist : ∀ s t, dist (f s) (f t) = r * dist s t) :
    ∃ a : Geometry.Neck.EndRay H.endpoint, a.length = r ∧ a.point r = x ∧
      ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) →
        (a.point (r * s) : UniformSpace.Completion W) = f s := by
  have hU : ∀ z, z ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i) →
      z ≠ H.endpoint → ∃ y : W, (y : UniformSpace.Completion W) = z := by
    intro z hz hne
    obtain ⟨y, hy⟩ := finiteHorn_mem_range_of_mem_closure_subend g H i hz hne
    exact ⟨y, hy⟩
  obtain ⟨a, haLength, haEnd, haPoint⟩ :=
    DifferentialGeometry.Geometry.EndRay.of_isometric_completionSegment
      (U := H.subend i) (e := H.endpoint) hU hr f hf0 hf1 hfK hfDist
  refine ⟨DifferentialGeometry.Geometry.Neck.endRayOfGeneral a, haLength, haEnd, ?_⟩
  intro s hs
  exact haPoint s hs

variable [SigmaCompactSpace W]

theorem _root_.DifferentialGeometry.Geometry.Neck.FiniteHorn.finiteHorn_completion_segment_eq_endRay
    (g : SmoothRiemannianMetric ThreeSpaceModel W) (H : Geometry.Neck.FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : Geometry.Neck.EndRay H.endpoint, ∀ r : ℝ,
      0 < r → r < min a.length d → ∀ i : ℕ,
      ∀ f : Icc (0 : ℝ) 1 → UniformSpace.Completion W,
        f ⟨0, by norm_num⟩ = H.endpoint → f ⟨1, by norm_num⟩ = a.point r →
        (∀ s, f s ∈ closure ((fun y : W => (y : UniformSpace.Completion W)) '' H.subend i)) →
        (∀ s t, dist (f s) (f t) = r * dist s t) →
        ∀ s : Icc (0 : ℝ) 1, 0 < (s : ℝ) → f s = (a.point (r * s) : UniformSpace.Completion W) := by
  obtain ⟨d, hd, hunique⟩ := Geometry.Neck.FiniteHorn.finiteHorn_endRay_unique_inward g H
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

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

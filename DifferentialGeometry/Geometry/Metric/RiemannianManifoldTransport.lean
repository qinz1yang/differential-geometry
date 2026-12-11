module

public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric.Splitting

namespace DifferentialGeometry.Geometry.Metric

section Transport

variable {V E H H' M N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ V H} {J : ModelWithCorners ℝ E H'}
  [MetricSpace M] [ChartedSpace H M] [MetricSpace N] [ChartedSpace H' N]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun y : N => TangentSpace J y)]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem enorm_mfderiv_inverse_eq_cross (f : M → N) (g : N → M)
    (hf : ∀ x, MDifferentiableAt I J f x) (hg : ∀ y, MDifferentiableAt J I g y)
    (hfg : ∀ y, f (g y) = y)
    (hiso : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ₑ = ‖v‖ₑ)
    (y : N) (w : TangentSpace J y) : ‖mfderiv J I g y w‖ₑ = ‖w‖ₑ := by
  have hd := mfderiv_comp y (hf (g y)) (hg y)
  have hid : f ∘ g = id := funext hfg
  rw [hid, mfderiv_id] at hd
  have hw : mfderiv I J f (g y) (mfderiv J I g y w) = w :=
    (congrArg (fun T => T w) hd).symm
  calc ‖mfderiv J I g y w‖ₑ = ‖mfderiv I J f (g y) (mfderiv J I g y w)‖ₑ :=
        (hiso (g y) _).symm
    _ = ‖w‖ₑ := by rw [hw, hfg y]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem isRiemannianManifold_of_enorm_mfderiv_eq_cross [IsRiemannianManifold J N]
    (f : M → N) (g : N → M) (hf : ContMDiff I J 1 f) (hg : ContMDiff J I 1 g)
    (hfg : ∀ y, f (g y) = y) (hgf : ∀ x, g (f x) = x)
    (hiso : ∀ (x : M) (v : TangentSpace I x), ‖mfderiv I J f x v‖ₑ = ‖v‖ₑ)
    (hdist : ∀ x y, dist (f x) (f y) = dist x y) : IsRiemannianManifold I M := by
  have hiso' := enorm_mfderiv_inverse_eq_cross f g
    (fun x => (hf x).mdifferentiableAt one_ne_zero)
    (fun y => (hg y).mdifferentiableAt one_ne_zero) hfg hiso
  refine ⟨fun x y => ?_⟩
  have h1 : riemannianEDist J (f x) (f y) ≤ riemannianEDist I x y :=
    riemannianEDist_comp_le_of_enorm_mfderiv_eq_cross f hf hiso x y
  have h2 : riemannianEDist I (g (f x)) (g (f y)) ≤ riemannianEDist J (f x) (f y) :=
    riemannianEDist_comp_le_of_enorm_mfderiv_eq_cross g hg hiso' (f x) (f y)
  rw [hgf, hgf] at h2
  have hN : edist (f x) (f y) = riemannianEDist J (f x) (f y) :=
    IsRiemannianManifold.out (f x) (f y)
  have hed : edist (f x) (f y) = edist x y := by
    rw [edist_dist, edist_dist, hdist]
  rw [← hed, hN]
  exact le_antisymm h1 h2

end Transport

end DifferentialGeometry.Geometry.Metric

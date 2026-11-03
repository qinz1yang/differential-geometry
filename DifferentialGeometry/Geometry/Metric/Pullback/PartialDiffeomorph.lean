module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry

open Bundle Filter
open scoped Manifold ContDiff Topology

variable {E F EX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
variable {H G HX : Type*} [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {IX : ModelWithCorners ℝ EX HX}
variable {M N X : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]

omit [IsManifold IX ∞ X] in
theorem mfderiv_inner_eq_of_eventually_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (F : PartialDiffeomorph I J M N ∞)
    (hF : ∀ y ∈ F.source, ∀ v w : TangentSpace I y,
      h.inner (F y) (mfderiv I J (F : M → N) y v)
        (mfderiv I J (F : M → N) y w) = g.inner y v w)
    {φ : X → M} {ψ : X → N} {x : X}
    (hφ : MDifferentiableAt IX I φ x) (hx : φ x ∈ F.source)
    (hψ : ψ =ᶠ[𝓝 x] fun z => F (φ z))
    (v w : TangentSpace IX x) :
    h.inner (ψ x) (mfderiv IX J ψ x v) (mfderiv IX J ψ x w) =
      g.inner (φ x) (mfderiv IX I φ x v) (mfderiv IX I φ x w) := by
  have hderiv : mfderiv IX J ψ x =
      (mfderiv I J (F : M → N) (φ x)).comp (mfderiv IX I φ x) := by
    rw [hψ.mfderiv_eq]
    exact mfderiv_comp x (F.mdifferentiableAt (by simp) hx) hφ
  rw [hψ.eq_of_nhds, hderiv]
  simpa only [ContinuousLinearMap.comp_apply] using
    hF (φ x) hx (mfderiv IX I φ x v) (mfderiv IX I φ x w)

end DifferentialGeometry

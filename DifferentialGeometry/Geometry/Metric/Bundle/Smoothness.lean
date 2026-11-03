module

public import DifferentialGeometry.Geometry.Metric.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric

theorem contMDiff_metric_mfderiv_pairing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (f : E → M)
    (hf : ContMDiff (modelWithCornersSelf ℝ E) I ∞ f) (v w : E) :
    ContMDiff (modelWithCornersSelf ℝ E) 𝓘(ℝ, ℝ) ∞
      (fun z : E => g.inner (f z)
        (mfderiv (modelWithCornersSelf ℝ E) I f z v)
        (mfderiv (modelWithCornersSelf ℝ E) I f z w)) := by
  let D := modelWithCornersSelf ℝ E
  have htangent : ContMDiff D.tangent I.tangent ∞ (tangentMap D I f) :=
    ContMDiff.contMDiff_tangentMap hf (le_refl _)
  have hsection (a : E) : ContMDiff D I.tangent ∞
      (fun z : E => TotalSpace.mk' E (f z) (mfderiv D I f z a)) := by
    have hconst : ContMDiff D D.tangent ∞ (fun z : E =>
        (TotalSpace.mk' E z a : TangentBundle D E)) :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : E => a)).mpr
        contDiff_const
    have hcomp := htangent.comp hconst
    exact hcomp.congr fun _ => rfl
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let _ := rb
  have hinner := ContMDiff.inner_bundle
    (F := E) (B := M) (E := (TangentSpace I : M → Type _))
    (b := f) (v := fun z => mfderiv D I f z v)
    (w := fun z => mfderiv D I f z w) (hsection v) (hsection w)
  exact hinner.congr (fun _ => rfl)

end DifferentialGeometry.Geometry.Metric

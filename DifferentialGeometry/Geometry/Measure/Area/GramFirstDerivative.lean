module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import DifferentialGeometry.Geometry.Measure.Area.Riemannian
public import DifferentialGeometry.Analysis.Calculus.SqrtGramDerivative

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry
open scoped Bundle Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem hasDerivAt_tangentTwoJacobian
    {G : ℝ → SmoothRiemannianMetric I M} {x : ℝ → M}
    {v w : ∀ r, TangentSpace I (x r)} {t A' B' C' : ℝ}
    (hA : HasDerivAt (fun r => (G r).inner (x r) (v r) (v r)) A' t)
    (hB : HasDerivAt (fun r => (G r).inner (x r) (v r) (w r)) B' t)
    (hC : HasDerivAt (fun r => (G r).inner (x r) (w r) (w r)) C' t)
    (hframe : LinearIndependent ℝ ![v t, w t]) :
    HasDerivAt (fun r => tangentTwoJacobian (G r) (v r) (w r))
      (((G t).inner (x t) (w t) (w t) * A' +
          (G t).inner (x t) (v t) (v t) * C' -
          2 * (G t).inner (x t) (v t) (w t) * B') /
        (2 * tangentTwoJacobian (G t) (v t) (w t))) t := by
  have hpos : 0 < tangentTwoJacobian (G t) (v t) (w t) := by
    let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨(G t).toRiemannianMetric⟩
    change 0 < twoJacobian (v t) (w t)
    rw [twoJacobian_eq_sqrt_det_gram]
    exact Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent hframe).det_pos
  have hdetpos : 0 < (G t).inner (x t) (v t) (v t) *
      (G t).inner (x t) (w t) (w t) - (G t).inner (x t) (v t) (w t) ^ 2 :=
    (Real.sqrt_pos.mp (by simpa only [tangentTwoJacobian] using hpos))
  exact DifferentialGeometry.Analysis.hasDerivAt_sqrt_det_gram hA hB hC hdetpos

end DifferentialGeometry.Geometry

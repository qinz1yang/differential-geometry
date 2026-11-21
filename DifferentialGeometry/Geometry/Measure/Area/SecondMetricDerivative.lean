module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.Measure.Area.Riemannian
public import DifferentialGeometry.Analysis.Calculus.SqrtGramDerivative

@[expose] public section

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem hasDerivAt_deriv_tangentTwoJacobian_at_conformal
    {G : ℝ → SmoothRiemannianMetric I M} {t : ℝ} {x : M} {v w : TangentSpace I x}
    (hA : ContDiffAt ℝ 2 (fun r => (G r).inner x v v) t)
    (hB : ContDiffAt ℝ 2 (fun r => (G r).inner x w w) t)
    (hC : ContDiffAt ℝ 2 (fun r => (G r).inner x v w) t)
    (horth : (G t).inner x v w = 0)
    (heq : (G t).inner x v v = (G t).inner x w w) :
    let a := fun r => (G r).inner x v v
    let b := fun r => (G r).inner x w w
    let c := fun r => (G r).inner x v w
    HasDerivAt (deriv (fun r => tangentTwoJacobian (G r) v w))
      ((deriv (deriv a) t + deriv (deriv b) t) / 2 -
        ((deriv a t - deriv b t) ^ 2 + 4 * deriv c t ^ 2) / (4 * a t)) t := by
  dsimp only
  by_cases hv : v = 0
  · subst v
    have hw : w = 0 := by
      by_contra hw
      have hp := (G t).pos x w hw
      have hz : (G t).inner x w w = 0 := by simpa using heq.symm
      linarith
    subst w
    simpa [tangentTwoJacobian] using hasDerivAt_const t (0 : ℝ)
  · exact Real.hasDerivAt_deriv_sqrt_gram_of_conformal hA hB hC ((G t).pos x v hv) heq horth

end DifferentialGeometry.Geometry

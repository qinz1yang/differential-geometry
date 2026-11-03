module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Complemented
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.UniformSpace.Dini
public import DifferentialGeometry.Geometry.Comparison.VectorAdaptedStability
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgeBandEnclosure

@[expose] public section

set_option autoImplicit false

open Set Metric ContinuousLinearMap

namespace DifferentialGeometry.MetricGeometry

variable {X : Type*} [MetricSpace X]

theorem edgeBand_buffer_subset_of_band {Q : X → WithLp 2 (ℝ × ℝ)} {p : X} {A : Set X}
    {Δ τ μ : ℝ} {Λ : NNReal} {ρ F f : X → ℝ} (hΔ : 1000000 ≤ Δ) (hτ : τ ≤ 1 / 10000)
    (hμ : μ ≤ 1 / 1000000) (hΛ : 100 * Δ * Λ ≤ 1 / 1000000)
    (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hpA : p ∈ A) (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hρ : LipschitzWith Λ ρ) (hρp : ρ p = 1)
    (hF : ∀ x, |F x - infDist x A| ≤ μ * Δ)
    (hf : ∀ x ∈ ball p (100 * Δ), |f x - (Q x).fst| ≤ μ * Δ)
    {x : X} (hx : x ∈ ball p (100 * Δ)) (hfx : |f x| ≤ 10 * Δ)
    (hη : Δ / 10 ≤ F x / ρ x) (hη' : F x / ρ x ≤ 10 * Δ) {y : X} (hy : dist x y < 303) :
    y ∈ ball p (16 * Δ) ∧ Δ / 25 ≤ infDist y A ∧ infDist y A ≤ 21 / 2 * Δ := by
  obtain ⟨h15, hlo, hhi⟩ := edgeBand_mem_ball_and_infDist_window (by linarith only [hΔ]) hτ hμ hΛ hQp hdist
    hheight hpA hborder hρ hρp hF hf hx hfx hη hη'
  exact edgeBand_buffer_subset hΔ h15 hlo hhi hy

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Comparison

theorem identity_rank_two_and_opNorm :
    Function.Surjective (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ ≤ Real.sqrt 2 * 1 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearMap.id ℝ _
  refine ⟨surjective_of_gram_perturbation (γ := 1 / 200) (A := L) (B := L) (by norm_num) ?_ ?_,
    opNorm_le_of_components zero_le_one (fun v => ?_) (fun v => ?_)⟩
  · dsimp only [L]
    rw [adjoint_id, ContinuousLinearMap.id_comp, ← ContinuousLinearMap.one_def, sub_self,
      norm_zero]
    norm_num
  · rw [sub_self, norm_zero]
    norm_num
  · rw [one_mul, ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v 0
  · rw [one_mul, ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le v 1

theorem translate_identity_adapted_clauses (c : EuclideanSpace ℝ (Fin 2)) :
    let J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => y + c
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100, ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100,
        dist (J y) (J z) ≤ (1 + 1 / 200) * dist y z) ∧
      (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100,
        infDist (J y) (ball (J 0) 100) ≤ 100 * (1 / 200)) ∧
      ∀ w ∈ ball (J 0) 100, infDist w (J '' ball (0 : EuclideanSpace ℝ (Fin 2)) 100) ≤
        100 * (1 / 200) := by
  intro J
  refine vector_adapted_metric_clauses_of_perturbation (χ := fun y => y) rfl
    (fun y _ z _ => by
      have h : (1 : ℝ) * dist y z ≤ (1 + 1 / 200 / 4) * dist y z :=
        mul_le_mul_of_nonneg_right (by norm_num) (dist_nonneg (x := y) (y := z))
      rw [one_mul] at h
      exact h)
    (fun y hy => by rw [infDist_zero_of_mem hy]; norm_num)
    (fun w hw => by rw [image_id', infDist_zero_of_mem hw]; norm_num)
    (fun y _ z _ => by simp [J])

end DifferentialGeometry.Geometry.Comparison

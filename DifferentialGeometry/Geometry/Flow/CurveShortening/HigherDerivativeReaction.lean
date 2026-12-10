module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.CurvatureContractions
public import DifferentialGeometry.Geometry.Curvature.ContractionBounds

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private def toTerm : CurvatureContractions.CurvatureContraction → DifferentialGeometry.Geometry.Curvature.Term
  | .inner i j k => .inner i j k
  | .ricci m v k => .ricci m v k
  | .tensor .ricci m p v => .tensor .ricci m p v
  | .tensor .riemann m p v => .tensor .riemann m p v

private theorem admissible_toTerm {A : CurvatureContractions.CurvatureContraction} {w n a : ℕ}
    (h : A.Admissible w n a) : (toTerm A).Admissible w n a := by
  cases A with
  | inner i j k =>
      simpa [toTerm, CurvatureContractions.CurvatureContraction.Admissible,
        DifferentialGeometry.Geometry.Curvature.Term.Admissible] using h
  | ricci m v k =>
      simpa [toTerm, CurvatureContractions.CurvatureContraction.Admissible,
        DifferentialGeometry.Geometry.Curvature.Term.Admissible] using h
  | tensor kind m p v =>
      cases kind <;>
        simpa [toTerm, CurvatureContractions.CurvatureContraction.Admissible,
          DifferentialGeometry.Geometry.Curvature.Term.Admissible] using h

private theorem eval_toTerm
    (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (W : c.Field (I := I)) (x t : ℝ) (A : CurvatureContractions.CurvatureContraction) :
    A.eval c G W x t =
      DifferentialGeometry.Geometry.Curvature.Term.eval (G.metric t) (c.lift x t)
        (fun j => c.iteratedDs G.metric j (c.unitTangent G.metric) x t)
        (W x t)
        (fun kind j =>
          match kind with
          | .ricci => CurvatureContractions.CurvatureTensorKind.ricci.field G j t (c.lift x t)
          | .riemann => CurvatureContractions.CurvatureTensorKind.riemann.field G j t (c.lift x t))
        (toTerm A) := by
  cases A with
  | inner i j k => rfl
  | ricci m v k => rfl
  | tensor kind m p v => cases kind <;> rfl

theorem CurvatureContractions.CurvatureContraction.abs_eval_le_of_lower_derivative_bounds
    (c : CurveMap M) (G : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (W : c.Field (I := I))
    {m : ℕ} (hm : 2 ≤ m) {C D ρ : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) (hρ : 1 ≤ ρ)
    (x t : ℝ)
    (hambient : ∀ (kind : CurvatureTensorKind) (j : ℕ), j ≤ m + 1 →
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (G.metric t) (c.lift x t) (kind.arity + j)
        (kind.field G j t (c.lift x t))) ≤ C)
    (hjets : ∀ j ≤ m, Real.sqrt (c.normSq G.metric
      (c.iteratedDs G.metric j (c.unitTangent G.metric)) x t) ≤ D * ρ ^ j)
    (A : CurvatureContraction) (hA : A.Admissible (m + 3) (m + 2) (m + 1)) :
    let N := fun j => Real.sqrt (c.normSq G.metric
      (c.iteratedDs G.metric j (c.unitTangent G.metric)) x t)
    |A.eval c G W x t| ≤ C * D ^ (m + 4) *
      (ρ ^ (m + 3) + ρ ^ 2 * N (m + 1) + ρ * N (m + 2)) * Real.sqrt (c.normSq G.metric W x t) := by
  let Z := fun j => c.iteratedDs G.metric j (c.unitTangent G.metric) x t
  let T : (kind : DifferentialGeometry.Geometry.Curvature.TensorKind) →
      (j : ℕ) → (Fin (kind.arity + j) → TangentSpace I (c.lift x t)) → ℝ :=
    fun kind j =>
      match kind with
      | .ricci => CurvatureTensorKind.ricci.field G j t (c.lift x t)
      | .riemann => CurvatureTensorKind.riemann.field G j t (c.lift x t)
  have hZ : ∀ j ≤ m, Real.sqrt
      ((G.metric t).inner (c.lift x t) (Z j) (Z j)) ≤ D * ρ ^ j := by
    intro j hj
    simpa [Z, CurveMap.normSq] using hjets j hj
  have hT : ∀ (kind : DifferentialGeometry.Geometry.Curvature.TensorKind) (j : ℕ),
      j ≤ m + 1 → ∀ v : Fin (kind.arity + j) → TangentSpace I (c.lift x t),
        |T kind j v| ≤ C * ∏ i, Real.sqrt
          ((G.metric t).inner (c.lift x t) (v i) (v i)) := by
    intro kind j hj v
    cases kind
    · have hb := abs_apply_le_sqrt_normSq_mul_prod (G.metric t) (c.lift x t) (2 + j)
        (CurvatureTensorKind.ricci.field G j t (c.lift x t)) v
      have ha := hambient .ricci j hj
      simpa [T] using hb.trans (mul_le_mul_of_nonneg_right ha
        (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)))
    · have hb := abs_apply_le_sqrt_normSq_mul_prod (G.metric t) (c.lift x t) (4 + j)
        (CurvatureTensorKind.riemann.field G j t (c.lift x t)) v
      have ha := hambient .riemann j hj
      simpa [T] using hb.trans (mul_le_mul_of_nonneg_right ha
        (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)))
  have hmain :=
    DifferentialGeometry.Geometry.Curvature.abs_eval_le_of_lower_derivative_bounds
      (g := G.metric t) (x := c.lift x t) Z (W x t) T hm hC hD hρ hT hZ
      (toTerm A) (admissible_toTerm hA)
  simpa [Z, T, eval_toTerm, CurveMap.normSq] using hmain

def curvatureForcingConstant (m : ℕ) (C D : ℝ) : ℝ :=
  (1 + ((CurvatureContractions.curvatureForcingExpansion m).map (fun z => |z.1|)).sum) * C * D ^ (m + 4)

theorem le_curvatureForcingConstant (m : ℕ) {C D : ℝ} (hC : 0 ≤ C) (hD : 1 ≤ D) :
    C ≤ curvatureForcingConstant m C D := by
  have hsum : 0 ≤ ((CurvatureContractions.curvatureForcingExpansion m).map (fun z => |z.1|)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact abs_nonneg _
  have hfirst : C ≤ (1 + ((CurvatureContractions.curvatureForcingExpansion m).map (fun z => |z.1|)).sum) * C := by
    nlinarith only [mul_nonneg hsum hC]
  exact hfirst.trans (le_mul_of_one_le_right (hC.trans hfirst) (one_le_pow₀ hD))

variable [CompleteSpace E] [SigmaCompactSpace M] [I.Boundaryless]
    {J : TimeInterval.RealTimeInterval} {a b s u : ℝ}

end DifferentialGeometry.Geometry.Flow.CurveShortening

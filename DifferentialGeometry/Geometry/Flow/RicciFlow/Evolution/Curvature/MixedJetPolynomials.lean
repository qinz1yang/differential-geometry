module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.RmJetEvolutionPolynomial
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.SimpleRing.Principal

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open _root_.Bundle _root_.Manifold Filter Set DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

def curvatureJetVariableDerivative (n N K : ℕ) (h : N + 2 ≤ K) :
    CurvatureJetPolynomialVariable n N → MvPolynomial (CurvatureJetPolynomialVariable n K) ℝ
  | Sum.inl ij => MvPolynomial.C 2 * ∑ a : Fin n, ∑ c : Fin n,
      MvPolynomial.X (Sum.inl (ij.1, a)) * MvPolynomial.X (Sum.inl (ij.2, c)) *
        curvatureJetRicciPoly (n := n) K a c
  | Sum.inr ks => MvPolynomial.rename
      (curvatureJetVariableCastLe (ks.1.val + 2) K (by have := ks.1.isLt; omega))
      (curvatureJetTimeDerivativePoly (n := n) ks.1.val ks.2)

def curvatureJetSharpPoly (n N : ℕ) (i j : Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ :=
  ∑ f : Fin n, MvPolynomial.X (Sum.inl (j, f)) * curvatureJetRicciPoly (n := n) N i f

noncomputable def mixedJetDerivativePolynomialAux (n p : ℕ) :
    (q : ℕ) → ((Fin (4 + p) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ) →
      (Fin (4 + p) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q + 2)) ℝ
  | 0, _, slots => curvatureJetTimeDerivativePoly (n := n) p slots
  | q + 1, P, slots =>
      ∑ i : CurvatureJetPolynomialVariable n (p + 2 * (q + 1)),
        curvatureJetVariableDerivative n (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega) i *
          MvPolynomial.rename
            (curvatureJetVariableCastLe (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
            (MvPolynomial.pderiv i (P slots))

noncomputable def mixedJetPolynomial (n p : ℕ) :
    (q : ℕ) → (Fin (4 + p) → Fin n) →
      MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ
  | 0 => fun slots => MvPolynomial.X (Sum.inr ⟨⟨p, Nat.lt_succ_self p⟩, slots⟩)
  | q + 1 => fun slots =>
      mixedJetDerivativePolynomialAux n p q (mixedJetPolynomial n p q) slots +
      ∑ k : Fin (4 + p), ∑ e : Fin n,
        curvatureJetSharpPoly (n := n) (p + 2 * q + 2) (slots k) e *
          MvPolynomial.rename
            (curvatureJetVariableCastLe (p + 2 * q) (p + 2 * q + 2) (by omega))
            (mixedJetPolynomial n p q (Function.update slots k e))

noncomputable def mixedJetDerivativePolynomial (n p q : ℕ) (slots : Fin (4 + p) → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q + 2)) ℝ :=
  mixedJetDerivativePolynomialAux n p q (mixedJetPolynomial n p q) slots

noncomputable def mixedJetRicciCorrection (n p q : ℕ) (slots : Fin (4 + p) → Fin n) :
    MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q + 2)) ℝ :=
  ∑ k : Fin (4 + p), ∑ e : Fin n,
    curvatureJetSharpPoly (n := n) (p + 2 * q + 2) (slots k) e *
      MvPolynomial.rename
        (curvatureJetVariableCastLe (p + 2 * q) (p + 2 * q + 2) (by omega))
        (mixedJetPolynomial n p q (Function.update slots k e))

theorem mixedJetPolynomial_succ (n p q : ℕ) (slots : Fin (4 + p) → Fin n) :
    mixedJetPolynomial n p (q + 1) slots =
      mixedJetDerivativePolynomial n p q slots + mixedJetRicciCorrection n p q slots := rfl

section Helper

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureJetRicciPolyAtLevel (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)
    {N n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis)
        (curvatureJetRicciPoly (n := n) N i j) =
      metricRicciAt (S.metric t) x (vec2 (basis i) (basis j)) := by
  classical
  have hrm04 : (S.rm04 t) x =
      metricRm04At (I := I) (M := M) (S.metric t) x :=
    metricRm04_apply (I := I) (M := M) (S.metric t) x
  have hbridge : ∀ a c : Fin n,
      component0S (I := I) basis (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S t 0 x) (slots4 a i j c) =
        component0S (I := I) basis
          (metricRm04At (I := I) (M := M) (S.metric t) x) (slots4 a i j c) := by
    intro a c
    rw [DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero, hrm04]
  let K := metricCurvatureSections (I := I) (M := M) (S.metric t)
  have hLower := rm04LowersRm13At_of_realizes (I := I) (S.metric t)
    (metricCov (S.metric t))
    (metricRm13 (S.metric t)) (metricRm04 (S.metric t))
    K.rm13Realizes K.rm04Realizes x
  have hTrace := ricciFirstTraceAt_of_curvatureTensor_section (I := I) (S.metric t) basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S.metric t) x basis)
    (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (S.metric t) x basis)
    (metricRicci (S.metric t)) (metricRm13 (S.metric t))
    (metricRm04 (S.metric t)) K.ricciRealizes hLower i j
  simpa only [curvatureJetRicciPoly, curvatureJetRmVar, map_sum, map_mul,
    MvPolynomial.eval_X, curvatureJetPolynomialValues, hbridge,
    ← rm04CompAt_apply, rm04CompAt,
    metricRicci_apply, metricRm04_apply] using hTrace.symm

end Helper
section NablaDerivative

end NablaDerivative
section VariableDerivative

end VariableDerivative
section Sharp

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem eval_curvatureJetSharpPoly (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)
    {N n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis)
        (curvatureJetSharpPoly (n := n) N i j) =
      basis.repr (ricciSharp (I := I) (S.metric t) x (basis i)) j := by
  simp only [curvatureJetSharpPoly, map_sum, map_mul, MvPolynomial.eval_X,
    curvatureJetPolynomialValues, eval_curvatureJetRicciPolyAtLevel (N := N) S t basis]
  symm
  simpa only [inner_ricciSharp, metricRicciAt_apply_eq_ricciTensor] using
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.basis_repr_eq_sum_inv_inner (I := I) (S.metric t) x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) (S.metric t) x basis)
      (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) (S.metric t) x basis)
      (ricciSharp (I := I) (S.metric t) x (basis i)) j)

omit [SigmaCompactSpace M] in
theorem component0S_covariantEndomorphismAction0S_correction
    {p N n : ℕ} {x : M} {A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x}
    {P : (Fin (4 + p) → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (t : ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hA : ∀ slots, component0S (I := I) basis A slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis) (P slots))
    (slots : Fin (4 + p) → Fin n) :
    component0S (I := I) basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) A
          (ricciSharp (I := I) (S.metric t) x)) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) t basis)
        (∑ k : Fin (4 + p), ∑ e : Fin n,
          curvatureJetSharpPoly (n := n) (N + 2) (slots k) e *
            MvPolynomial.rename
              (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2))
              (P (Function.update slots k e))) := by
  have haction : component0S (I := I) basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I) A
        (ricciSharp (I := I) (S.metric t) x)) slots =
      ∑ k : Fin (4 + p), ∑ e : Fin n,
        basis.repr (ricciSharp (I := I) (S.metric t) x (basis (slots k))) e *
          component0S (I := I) basis A (Function.update slots k e) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.tensor0SComponent_covariantEndomorphismAction0S (I := I) basis A
      (ricciSharp (I := I) (S.metric t) x) slots
  have hcast : (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) t basis) ∘
      (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2)) =
      curvatureJetPolynomialValues (I := I) (M := M) S N t basis := by
    funext v
    exact curvatureJetPolynomialValues_castLe S (Nat.le_add_right N 2) t basis v
  rw [haction, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, eval_curvatureJetSharpPoly (N := N + 2) S t basis (slots k) e,
    MvPolynomial.eval_rename, hcast, hA (Function.update slots k e)]

end Sharp

section Main

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

end Main

end DifferentialGeometry.RicciFlow.Evolution.Curvature

end

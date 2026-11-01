import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetTimeDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.RmJetEvolutionPolynomial
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.CoefficientEvolution
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
import DifferentialGeometry.Geometry.TensorField.Coordinates.Derivative
import DifferentialGeometry.Geometry.Metric.SolutionBasic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

theorem hasDerivWithinAt_eval_rename_pderiv {σ τ : Type*} [Fintype σ]
    (ι : σ → τ) (A : σ → MvPolynomial τ ℝ) (P : MvPolynomial σ ℝ)
    {w : ℝ → τ → ℝ} {J : Set ℝ} {t : ℝ}
    (hd : ∀ i, HasDerivWithinAt (fun s => w s (ι i))
      (MvPolynomial.eval (w t) (A i)) J t) :
    HasDerivWithinAt
      (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P))
      (MvPolynomial.eval (w t)
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i P))) J t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (MvPolynomial.C c))) =
        fun _ : ℝ => c := by
      funext s
      simp
    have hder : MvPolynomial.eval (w t)
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i (MvPolynomial.C c))) = 0 := by
      simp
    rw [hfun, hder]
    exact hasDerivWithinAt_const t J c
  | add P Q hP hQ =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (P + Q))) =
        fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P) +
          MvPolynomial.eval (w s) (MvPolynomial.rename ι Q) := by
      funext s
      simp
    rw [hfun]
    have hsum : (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i (P + Q))) =
        (∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i P)) +
          ∑ i : σ, A i * MvPolynomial.rename ι (MvPolynomial.pderiv i Q) := by
      simp only [map_add, mul_add, Finset.sum_add_distrib]
    rw [hsum, map_add]
    exact hP.fun_add hQ
  | mul_X P i hP =>
    have hfun : (fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι (P * MvPolynomial.X i))) =
        fun s => MvPolynomial.eval (w s) (MvPolynomial.rename ι P) * w s (ι i) := by
      funext s
      simp
    rw [hfun]
    have hthis : ∀ j : σ, MvPolynomial.eval (w t)
          (A j * MvPolynomial.rename ι (MvPolynomial.pderiv j (P * MvPolynomial.X i))) =
        MvPolynomial.eval (w t) (A j) *
            MvPolynomial.eval (w t) (MvPolynomial.rename ι (MvPolynomial.pderiv j P))
            * w t (ι i) +
          (if j = i then MvPolynomial.eval (w t) (A j) *
            MvPolynomial.eval (w t) (MvPolynomial.rename ι P) else 0) := by
      intro j
      by_cases hji : j = i
      · rw [ite_eq_left hji, MvPolynomial.pderiv_mul, hji, MvPolynomial.pderiv_X_self, mul_one]
        simp only [map_add, map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X]
        ring
      · rw [ite_eq_right hji, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Ne.symm hji),
          mul_zero, add_zero]
        simp only [map_mul, MvPolynomial.rename_X, MvPolynomial.eval_X]
        ring
    have hsum : MvPolynomial.eval (w t)
          (∑ j : σ, A j * MvPolynomial.rename ι (MvPolynomial.pderiv j (P * MvPolynomial.X i))) =
        MvPolynomial.eval (w t) (∑ j : σ, A j * MvPolynomial.rename ι (MvPolynomial.pderiv j P))
            * w t (ι i) +
          MvPolynomial.eval (w t) (A i) * MvPolynomial.eval (w t) (MvPolynomial.rename ι P) := by
      rw [map_sum, Finset.sum_congr rfl (fun j _ => hthis j), Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_mul, map_sum]
        exact congrArg (· * w t (ι i)) (Finset.sum_congr rfl fun j _ =>
          (MvPolynomial.eval_mul (f := w t) (p := A j)
            (q := MvPolynomial.rename ι (MvPolynomial.pderiv j P))).symm)
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj
          rw [ite_eq_right hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    simpa only [mul_comm] using hP.fun_mul (hd i)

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
  {D : RealTimeInterval}

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem eval_curvatureJetRicciPolyAtLevel (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {N n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis)
        (curvatureJetRicciPoly (n := n) N i j) =
      metricRicciAt (S.base.metric t) x (vec2 (basis i) (basis j)) := by
  classical
  have hrm04 : (S.base.rm04 t) x =
      metricRm04At (I := I) (M := M) (S.base.metric t) x :=
    metricRm04_apply (I := I) (M := M) (S.base.metric t) x
  have hbridge : ∀ a c : Fin n,
      component0S (I := I) basis (nablaKRm04Field (I := I) S t 0 x) (slots4 a i j c) =
        component0S (I := I) basis
          (metricRm04At (I := I) (M := M) (S.base.metric t) x) (slots4 a i j c) := by
    intro a c
    rw [nablaKRm04Field_zero, hrm04]
  let K := metricCurvatureSections (I := I) (M := M) (S.base.metric t)
  have hLower := rm04LowersRm13At_of_realizes (I := I) (S.base.metric t)
    (metricCov (S.base.metric t))
    (metricRm13 (S.base.metric t)) (metricRm04 (S.base.metric t))
    K.rm13Realizes K.rm04Realizes x
  have hTrace := ricciFirstTraceAt_of_curvatureTensor_section (I := I) (S.base.metric t) basis
    (basisInvMetric (I := I) (S.base.metric t) x basis)
    (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)
    (metricRicci (S.base.metric t)) (metricRm13 (S.base.metric t))
    (metricRm04 (S.base.metric t)) K.ricciRealizes hLower i j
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
  {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem eval_curvatureJetSharpPoly (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    {N n : ℕ} {x : M} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (i j : Fin n) :
    MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis)
        (curvatureJetSharpPoly (n := n) N i j) =
      basis.repr (ricciSharp (I := I) (S.base.metric t) x (basis i)) j := by
  simp only [curvatureJetSharpPoly, map_sum, map_mul, MvPolynomial.eval_X,
    curvatureJetPolynomialValues, eval_curvatureJetRicciPolyAtLevel (N := N) S t basis]
  symm
  simpa only [inner_ricciSharp, metricRicciAt_apply_eq_ricciTensor] using
    (basis_repr_eq_sum_inv_inner (I := I) (S.base.metric t) x basis
      (basisInvMetric (I := I) (S.base.metric t) x basis)
      (basisInvMetric_isInverse (I := I) (S.base.metric t) x basis)
      (ricciSharp (I := I) (S.base.metric t) x (basis i)) j)

omit [SigmaCompactSpace M] in
theorem component0S_covariantEndomorphismAction0S_correction
    {p N n : ℕ} {x : M} {A : Tensor0SSpace (4 + p) I x}
    {P : (Fin (4 + p) → Fin n) → MvPolynomial (CurvatureJetPolynomialVariable n N) ℝ}
    (S : SolutionOn (I := I) (M := M) D) (t : ℝ)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hA : ∀ slots, component0S (I := I) basis A slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S N t basis) (P slots))
    (slots : Fin (4 + p) → Fin n) :
    component0S (I := I) basis
        (covariantEndomorphismAction0S (I := I) A
          (ricciSharp (I := I) (S.base.metric t) x)) slots =
      MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) t basis)
        (∑ k : Fin (4 + p), ∑ e : Fin n,
          curvatureJetSharpPoly (n := n) (N + 2) (slots k) e *
            MvPolynomial.rename
              (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2))
              (P (Function.update slots k e))) := by
  have haction : component0S (I := I) basis
      (covariantEndomorphismAction0S (I := I) A
        (ricciSharp (I := I) (S.base.metric t) x)) slots =
      ∑ k : Fin (4 + p), ∑ e : Fin n,
        basis.repr (ricciSharp (I := I) (S.base.metric t) x (basis (slots k))) e *
          component0S (I := I) basis A (Function.update slots k e) :=
    tensor0SComponent_covariantEndomorphismAction0S (I := I) basis A
      (ricciSharp (I := I) (S.base.metric t) x) slots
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
  {D : RealTimeInterval}

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
  [IsManifold I 2 M] [T2Space M] [SigmaCompactSpace M] in
theorem tensor0SSpace_eq_zero_of_finrank_zero {s : ℕ} {x : M} (hs : 0 < s)
    (h0 : Module.finrank ℝ E = 0) (T : Tensor0SSpace s I x) : T = 0 := by
  let : Subsingleton E := (Module.finrank_zero_iff (R := ℝ) (M := E)).mp h0
  apply Tensor0SSpace.toModel_injective
  change Tensor0SSpace.toModel T = Tensor0SSpace.toModel (0 : Tensor0SSpace s I x)
  rw [Tensor0SSpace.toModel_zero]
  ext v
  exact (Tensor0SSpace.toModel T).map_coord_zero (⟨0, hs⟩ : Fin s) (Subsingleton.elim _ _)

end Main

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

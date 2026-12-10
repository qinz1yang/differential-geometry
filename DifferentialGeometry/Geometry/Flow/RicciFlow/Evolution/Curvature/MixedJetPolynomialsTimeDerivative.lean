module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.CoefficientEvolution
public import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivative
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Derivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomials
public import DifferentialGeometry.Analysis.Calculus.Polynomial.ChainRule
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import DifferentialGeometry.Geometry.TensorField.Defs

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Evolution.Curvature

open _root_.Bundle _root_.Manifold Filter Set DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

universe u uE uH

section Helper

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

end Helper
section NablaDerivative

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem curvatureJetTimeDerivativePoly_hasDerivWithinAt (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {n k : ℕ} (t : ℝ) (ht : t ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) (slots : Fin (4 + k) → Fin n) :
    HasDerivWithinAt
      (fun s => component0S (I := I) basis (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s k x) slots)
      (MvPolynomial.eval (curvatureJetPolynomialValues S (k + 2) t basis)
        (curvatureJetTimeDerivativePoly (n := n) k slots)) D.carrier t := by
  have hmain := hasDerivWithinAt_curvature_canonical_residual (I := I) (M := M) S hS k
    ⟨t, ht⟩ x
  have hcomp := (tensor0SEvalCLM (I := I) (M := M)
      (fun a : Fin (4 + k) => basis (slots a))).hasFDerivAt.comp_hasDerivWithinAt t hmain
  have hev : (⇑(tensor0SEvalCLM (I := I) (M := M) (fun a : Fin (4 + k) => basis (slots a))) ∘
        fun r : ℝ => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S r k x) =
      fun s : ℝ => component0S (I := I) basis (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s k x) slots := by
    funext s
    simp only [Function.comp_apply, tensor0SEvalCLM_apply, component0S_apply]
  rw [hev] at hcomp
  have hsplit : (tensor0SEvalCLM (I := I) (M := M) (fun a : Fin (4 + k) => basis (slots a)))
        (metricTraceFirstTwo0STensor (I := I) (S.metric t)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t (k + 2) x) + rmResidualField S ⟨t, ht⟩ k x) =
      component0S (I := I) basis
          (metricTraceFirstTwo0STensor (I := I) (S.metric t)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S t (k + 2) x)) slots +
        component0S (I := I) basis (rmResidualField S ⟨t, ht⟩ k x) slots := by
    rw [ContinuousLinearMap.map_add, tensor0SEvalCLM_apply, tensor0SEvalCLM_apply]
    rfl
  refine hcomp.congr_deriv ?_
  refine hsplit.trans ?_
  rw [eval_curvatureJetTracePoly (I := I) (M := M) S t basis slots,
    eval_curvatureExpressionPoly_residual (I := I) (M := M) S ht basis slots]
  simp only [curvatureJetTimeDerivativePoly, MvPolynomial.eval_add]

end NablaDerivative
section VariableDerivative

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem hasDerivWithinAt_curvatureJetPolynomialValues_variableDerivative
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (t : D.RegularTime) {x : M}
    {n N : ℕ} (basis : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    ∀ i : CurvatureJetPolynomialVariable n N,
      HasDerivWithinAt
        (fun s => curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) s basis
          (curvatureJetVariableCastLe N (N + 2) (Nat.le_add_right N 2) i))
        (MvPolynomial.eval (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) (t : ℝ) basis)
          (curvatureJetVariableDerivative n N (N + 2) le_rfl i)) D.carrier (t : ℝ) := by
  intro i
  cases i with
  | inl ij =>
    have hd := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_hasDerivWithinAt_of_pairings (I := I) (S.metric) basis
      (fun a c => metricRicciAt (S.metric (t : ℝ)) x (vec2 (basis a) (basis c)))
      (fun a c => (metricDerivAt S hS t x (basis a) (basis c)).hasDerivWithinAt) (J := D.carrier)
      ij.1 ij.2
    refine hd.congr_deriv ?_
    simp only [curvatureJetVariableDerivative, curvatureJetPolynomialValues, map_mul, map_sum,
      MvPolynomial.eval_X, MvPolynomial.eval_C,
      eval_curvatureJetRicciPolyAtLevel (N := N + 2) S (t : ℝ) basis]
  | inr ks =>
    have hd := curvatureJetTimeDerivativePoly_hasDerivWithinAt S hS (t : ℝ) t.2 x basis ks.2
    refine hd.congr_deriv ?_
    have hcast : (curvatureJetPolynomialValues (I := I) (M := M) S (N + 2) (t : ℝ) basis) ∘
        (curvatureJetVariableCastLe (ks.1.val + 2) (N + 2) (by have := ks.1.isLt; omega)) =
        curvatureJetPolynomialValues (I := I) (M := M) S (ks.1.val + 2) (t : ℝ) basis := by
      funext v
      exact curvatureJetPolynomialValues_castLe S (by omega) (t : ℝ) basis v
    simp only [curvatureJetVariableDerivative, MvPolynomial.eval_rename, hcast]

end VariableDerivative
section Sharp

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

end Sharp

section Main

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

omit [SigmaCompactSpace M] in
theorem mixedJetPolynomial_hasDerivWithinAt (n p : ℕ) (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) :
    ∀ q : ℕ, ∀ t ∈ D.regular, ∀ x : M,
      ∀ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
      HasDerivWithinAt
        (fun s => DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
          (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q s)
        (tensorOfPolynomialComponents (I := I) basis (mixedJetDerivativePolynomial n p q)
          (curvatureJetPolynomialValues S (p + 2 * q + 2) t basis)) D.carrier t ∧
      ∀ slots : Fin (4 + p) → Fin n,
        component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
            (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q t) slots =
          MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis)
            (mixedJetPolynomial n p q slots) := by
  intro q
  induction q with
  | zero =>
    intro t ht x basis
    constructor
    · refine tensor0S_hasDerivWithinAt_of_components (I := I) basis ?_
      intro slots
      have hd := curvatureJetTimeDerivativePoly_hasDerivWithinAt S hS t ht x basis slots
      simpa only [DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_zero, component0S_tensorOfPolynomialComponents,
        mixedJetDerivativePolynomial, mixedJetDerivativePolynomialAux] using hd
    · intro slots
      simp only [DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_zero, mixedJetPolynomial,
        curvatureJetPolynomialValues, MvPolynomial.eval_X]
  | succ q ih =>
    intro t ht x basis
    have hnext : ∀ s ∈ D.regular, ∀ slots : Fin (4 + p) → Fin n,
        component0S (I := I) basis
          (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
            (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) (q + 1) s) slots =
          MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) s basis)
            (mixedJetPolynomial n p (q + 1) slots) := by
      intro s hs slots
      have huniqS : UniqueDiffWithinAt ℝ D.carrier s :=
        uniqueDiffWithinAt_of_mem_nhds (D.regular_mem_nhds hs)
      have hval : DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
          (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) (q + 1) s =
          tensorOfPolynomialComponents (I := I) basis (mixedJetDerivativePolynomial n p q)
              (curvatureJetPolynomialValues S (p + 2 * q + 2) s basis) +
            DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.covariantEndomorphismAction0S (I := I)
              (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
                (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q s)
              (ricciSharp (I := I) (S.metric s) x) := by
        have hder := (ih s hs x basis).1.derivWithin huniqS
        have hder' : derivWithin (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
            (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q) D.carrier s =
            tensorOfPolynomialComponents (I := I) basis (mixedJetDerivativePolynomial n p q)
              (curvatureJetPolynomialValues S (p + 2 * q + 2) s basis) := hder
        rw [DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_succ, DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin, hder']
      rw [hval, component0S_add_field (I := I), component0S_tensorOfPolynomialComponents,
        component0S_covariantEndomorphismAction0S_correction (p := p) (N := p + 2 * q)
          (A := DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
            (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q s)
          (P := mixedJetPolynomial n p q) S s basis
          (fun slots' => (ih s hs x basis).2 slots') slots,
        mixedJetPolynomial_succ, map_add]
      rfl
    constructor
    · refine tensor0S_hasDerivWithinAt_of_components (I := I) basis ?_
      intro slots
      rw [component0S_tensorOfPolynomialComponents]
      have hpt : ∀ u : ℝ,
          MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) u basis)
              (mixedJetPolynomial n p (q + 1) slots) =
            MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1) + 2) u basis)
              (MvPolynomial.rename
                (curvatureJetVariableCastLe (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
                (mixedJetPolynomial n p (q + 1) slots)) := fun u => by
        symm
        rw [MvPolynomial.eval_rename]
        exact congrArg
          (fun f => MvPolynomial.eval f (mixedJetPolynomial n p (q + 1) slots))
          (funext fun i => curvatureJetPolynomialValues_castLe S (by omega) u basis i)
      have hchain : HasDerivWithinAt
          (fun s => MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) s basis)
            (mixedJetPolynomial n p (q + 1) slots))
          (MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1) + 2) t basis)
            (mixedJetDerivativePolynomial n p (q + 1) slots)) D.carrier t := by
        have hd := DifferentialGeometry.Analysis.hasDerivWithinAt_eval_rename_pderiv
          (curvatureJetVariableCastLe (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
          (curvatureJetVariableDerivative n (p + 2 * (q + 1)) (p + 2 * (q + 1) + 2) (by omega))
          (mixedJetPolynomial n p (q + 1) slots)
          (w := fun s j => curvatureJetPolynomialValues S (p + 2 * (q + 1) + 2) s basis j)
          (J := D.carrier) (t := t)
          (fun i => hasDerivWithinAt_curvatureJetPolynomialValues_variableDerivative
            S hS ⟨t, ht⟩ basis i)
        refine ((Filter.EventuallyEq.hasDerivWithinAt_iff (Filter.Eventually.of_forall hpt)
          (hpt t)).mpr hd).congr_deriv ?_
        simp only [mixedJetDerivativePolynomial, mixedJetDerivativePolynomialAux]
      have hev : (fun s => component0S (I := I) basis
            (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
              (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) (q + 1) s) slots) =ᶠ[𝓝[D.carrier] t]
          (fun s => MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * (q + 1)) s basis)
            (mixedJetPolynomial n p (q + 1) slots)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (D.regular_isOpen.mem_nhds ht)] with s hs
        exact hnext s hs slots
      exact (Filter.EventuallyEq.hasDerivWithinAt_iff hev (hnext t ht slots)).mpr hchain
    · exact fun slots => hnext t ht slots

end Main

theorem exists_mixed_curvature_jet_polynomials (n p q : ℕ) :
    ∃ P : (Fin (4 + p) → Fin n) →
        MvPolynomial (CurvatureJetPolynomialVariable n (p + 2 * q)) ℝ,
      ∀ {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [CompleteSpace E]
        {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        [I.Boundaryless]
        {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
        [T2Space M] [SigmaCompactSpace M]
        {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
        IsSolutionOn S D → ∀ t ∈ D.regular, ∀ x : M,
        ∀ basis : Module.Basis (Fin n) ℝ (TangentSpace I x),
          DifferentiableAt ℝ
            (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
              (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q) t ∧
          ∀ slots : Fin (4 + p) → Fin n,
            component0S (I := I) basis
              (DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
                (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q t) slots =
              MvPolynomial.eval (curvatureJetPolynomialValues S (p + 2 * q) t basis)
                (P slots) := by
  classical
  refine ⟨mixedJetPolynomial n p q, ?_⟩
  intro E _ _ _ _ H _ I _ M _ _ _ _ _ _ _ D S hS t ht x basis
  by_cases hn : n = 0
  · subst hn
    have h0 : Module.finrank ℝ E = 0 := by
      change Module.finrank ℝ (TangentSpace I x) = 0
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis basis
    refine ⟨?_, ?_⟩
    · refine (Filter.EventuallyEq.differentiableAt_iff
        (f₀ := DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin S.metric D.carrier
          (fun s => DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field S s p x) q)
        (f₁ := fun _ : ℝ => (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x))
        (Filter.Eventually.of_forall fun s =>
          DifferentialGeometry.Geometry.TensorField.tensor0SSpace_eq_zero_of_finrank_zero (by omega) h0 _)).mpr
        (differentiableAt_const (0 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (4 + p) I x))
    · intro slots
      exact Fin.elim0 (slots ⟨0, by omega⟩)
  · let : NeZero (Module.finrank ℝ E) := ⟨fun hzero => hn (by
      have hcard : Module.finrank ℝ E = n := by
        change Module.finrank ℝ (TangentSpace I x) = n
        simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis basis
      exact hcard ▸ hzero)⟩
    obtain ⟨hd, hcomp⟩ := mixedJetPolynomial_hasDerivWithinAt n p S hS q t ht x basis
    exact ⟨(hd.hasDerivAt (D.regular_mem_nhds ht)).differentiableAt, hcomp⟩

end DifferentialGeometry.RicciFlow.Evolution.Curvature

end

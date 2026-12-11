module

public import DifferentialGeometry.Analysis.InnerProductSpace.DualNormComparison
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
public import DifferentialGeometry.Geometry.Connection.Convergence.DifferenceDerivativeBound
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.GradientFormula

public section

set_option autoImplicit false
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem dualNormSq_metricFlatLinear_gradFun
    (g : SmoothRiemannianMetric I M) (F : M → ℝ) (x : M) :
    dualNormSq (DifferentialGeometry.Geometry.Metric.metricFlatLinear g x) (mfderiv I 𝓘(ℝ, ℝ) F x).toLinearMap =
      g.inner x (gradFun g F x) (gradFun g F x) := by
  have hgN : (DifferentialGeometry.Geometry.Metric.metricFlatLinear g x).Nondegenerate :=
    nondegenerate_of_symm_of_pos (g := DifferentialGeometry.Geometry.Metric.metricFlatLinear g x)
      (fun v w => g.symm x v w)
      (fun v hv => by simpa only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply] using g.pos x v hv)
  exact dualNormSq_eq_of_forall_apply_eq (w := gradFun g F x) hgN (by
    intro v
    rw [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply]
    exact inner_gradFun g F x v)

theorem inner_gradFun_le_of_metric_lower_bound
    (g h : SmoothRiemannianMetric I M) (F : M → ℝ) (x : M) (C : ℝ)
    (hbound : ∀ v : TangentSpace I x, g.inner x v v ≤ C * h.inner x v v) :
    h.inner x (gradFun h F x) (gradFun h F x) ≤
      C * g.inner x (gradFun g F x) (gradFun g F x) := by
  have hle : ∀ v : TangentSpace I x,
      DifferentialGeometry.Geometry.Metric.metricFlatLinear g x v v ≤ C * DifferentialGeometry.Geometry.Metric.metricFlatLinear h x v v := by
    intro v
    simpa only [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply] using hbound v
  have h := dualNormSq_le_of_forall_apply_self_le
    (g := DifferentialGeometry.Geometry.Metric.metricFlatLinear g x) (h := DifferentialGeometry.Geometry.Metric.metricFlatLinear h x)
    (fun v w => g.symm x v w) (fun v w => h.symm x v w)
    (fun v hv => g.pos x v hv) (fun v hv => h.pos x v hv) hle
    (mfderiv I 𝓘(ℝ, ℝ) F x).toLinearMap
  simpa only [dualNormSq_metricFlatLinear_gradFun] using h

theorem inner_gradFun_le_of_metricUniformEquivalentOn
    {K : Set M} (g h : SmoothRiemannianMetric I M) {C : ℝ}
    (heq : MetricUniformEquivalentOn K g h C) (F : M → ℝ) {x : M} (hx : x ∈ K) :
    h.inner x (gradFun h F x) (gradFun h F x) ≤
      C * g.inner x (gradFun g F x) (gradFun g F x) := by
  apply inner_gradFun_le_of_metric_lower_bound
  exact fun v => ((DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm heq).2 x hx v).2

variable [T2Space M] [I.Boundaryless] [BoundarylessManifold I M]

theorem hessFun_sub_eq_connectionDifference
    (g h : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (x : M) (v w : TangentSpace I x) :
    hessFun h F x v w - hessFun g F x v w =
      -mvfderiv I F x (Connection.ConnectionDifference.connectionDifference h g x w v) := by
  simpa only [Connection.ConnectionDifference.connectionDifference] using
    DifferentialGeometry.Geometry.Connection.hessFun_sub_eq_neg_mvfderiv_connectionDifference
      (I := I) h g isOpen_univ hF.contMDiffOn (Set.mem_univ x) v w

theorem abs_hessFun_sub_le_of_connectionDifference_bound
    (g h : SmoothRiemannianMetric I M) (F : M → ℝ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (x : M) (v w : TangentSpace I x) (C : ℝ)
    (hbound : let A := Connection.ConnectionDifference.connectionDifference h g x w v
      Real.sqrt (g.inner x A A) ≤
        C * Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w)) :
    |hessFun h F x v w - hessFun g F x v w| ≤
      C * Real.sqrt (g.inner x (gradFun g F x) (gradFun g F x)) *
        Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) := by
  have hdual : g.inner x (gradFun g F x)
      (Connection.ConnectionDifference.connectionDifference h g x w v) =
      mvfderiv I F x (Connection.ConnectionDifference.connectionDifference h g x w v) :=
    inner_gradFun g F x _
  rw [hessFun_sub_eq_connectionDifference g h F hF x v w, abs_neg, ← hdual]
  apply (DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic g x _ _).trans
  have hh := mul_le_mul_of_nonneg_left hbound
    (Real.sqrt_nonneg (g.inner x (gradFun g F x) (gradFun g F x)))
  convert hh using 1
  ring

theorem gradient_sq_le_and_laplacian_le_of_metric_first_order
    (g0 gt : SmoothRiemannianMetric I M)
    {Lambda C0 C1 : ℝ}
    (hLambda : 1 ≤ Lambda)
    (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1)
    (hequiv : MetricUniformEquivalentOn (I := I) Set.univ g0 gt Lambda)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gt g0 C1)
    {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hx : x ∈ U)
    (hgrad : g0.inner x (gradientFun g0 f x) (gradientFun g0 f x) ≤ C0)
    (hhess : ∀ v : TangentSpace I x,
      hessFun g0 f x v v ≤ C0 * g0.inner x v v) :
    Real.sqrt (gt.inner x (gradientFun gt f x) (gradientFun gt f x)) ≤
        Real.sqrt (Lambda * C0) ∧
      laplacian (leviCivitaConnection gt) gt f x ≤
        (Module.finrank ℝ E : ℝ) *
          (C0 * Lambda + Real.sqrt C0 *
            ((3 / 2 : ℝ) * Lambda ^ 3 * C1 * Lambda)) := by
  classical
  have hLambda0 : 0 ≤ Lambda := le_trans zero_le_one hLambda
  have hgradient :
      Real.sqrt (gt.inner x (gradientFun gt f x) (gradientFun gt f x)) ≤
        Real.sqrt (Lambda * C0) := by
    have hnorm : gt.inner x (gradientFun gt f x) (gradientFun gt f x) ≤
        Lambda * C0 := by
      have h := inner_gradFun_le_of_metricUniformEquivalentOn (K := Set.univ) g0 gt
        hequiv f (Set.mem_univ x)
      exact h.trans (mul_le_mul_of_nonneg_left hgrad hLambda0)
    exact Real.sqrt_le_sqrt hnorm
  refine ⟨hgradient, ?_⟩
  obtain ⟨basis, hON⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gt x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gt x
      basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank ℝ (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal
      (I := I) gt basis hON
  have hlap :
      laplacian (I := I) (leviCivitaConnection (I := I) gt) gt f x =
        ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
          hessFun (I := I) gt f x (basis i) (basis i) := by
    rw [DifferentialGeometry.Geometry.Connection.lap_eq_hess_on (I := I) gt hU hf hx,
      DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_eq_sum_basis (I := I) gt
        basis
        (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
          (Idx := Fin (Module.finrank ℝ (TangentSpace I x))))
        hinv (DifferentialGeometry.Geometry.Connection.hessTensorAt (I := I) gt f x)]
    simp only [DifferentialGeometry.Geometry.Connection.hessTensorAt_apply,
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric,
      DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hlap]
  let A : ℝ := (3 / 2 : ℝ) * Lambda ^ 3 * C1
  have hA0 : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hsymm : MetricUniformEquivalentOn (I := I) Set.univ gt g0 Lambda :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_symm (I := I) hequiv
  have hone (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      gt.inner x (basis i) (basis i) = 1 := by
    simpa using hON i i
  have hdiag : ∀ i : Fin (Module.finrank ℝ (TangentSpace I x)),
      hessFun (I := I) gt f x (basis i) (basis i) ≤
        C0 * Lambda + Real.sqrt C0 * (A * Lambda) := by
    intro i
    let e : TangentSpace I x := basis i
    let Dv : TangentSpace I x :=
      (CovariantDerivative.difference
        (leviCivitaConnection (I := I) gt) (leviCivitaConnection (I := I) g0) x e) e
    have he0 : 0 ≤ g0.inner x e e := metric_inner_self_nonneg (I := I) g0 x e
    have he_le : g0.inner x e e ≤ Lambda := by
      have h := (hsymm.2 x (Set.mem_univ x) e).2
      rw [show gt.inner x e e = 1 by simpa [e] using hone i, mul_one] at h
      exact h
    have hD : Real.sqrt (g0.inner x Dv Dv) ≤ A * Lambda := by
      have h := DifferentialGeometry.Geometry.Connection.Convergence.connectionDifference_gJet_le
        (I := I) hequiv hjet (Set.mem_univ x) e e
      change Real.sqrt (g0.inner x Dv Dv) ≤ _ at h
      calc
        Real.sqrt (g0.inner x Dv Dv) ≤
            A * Real.sqrt (g0.inner x e e) * Real.sqrt (g0.inner x e e) := by
          simpa only [A] using h
        _ = A * g0.inner x e e := by
          rw [mul_assoc, ← pow_two, Real.sq_sqrt he0]
        _ ≤ A * Lambda := mul_le_mul_of_nonneg_left he_le hA0
    have hdf : |mvfderiv (I := I) f x Dv| ≤ Real.sqrt C0 * (A * Lambda) := by
      rw [← inner_gradientFun (I := I) g0 f x Dv]
      calc
        |g0.inner x (gradientFun (I := I) g0 f x) Dv| ≤
            Real.sqrt (g0.inner x (gradientFun (I := I) g0 f x)
              (gradientFun (I := I) g0 f x)) *
              Real.sqrt (g0.inner x Dv Dv) :=
          DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
            (I := I) (M := M) g0 x _ _
        _ ≤ Real.sqrt C0 * (A * Lambda) :=
          mul_le_mul (Real.sqrt_le_sqrt hgrad) hD (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
    have hdiff := hessFun_sub_eq_neg_mvfderiv_connectionDifference
      (I := I) gt g0 hU hf hx e e
    change hessFun (I := I) gt f x e e - hessFun (I := I) g0 f x e e =
      -mvfderiv (I := I) f x Dv at hdiff
    have hh0 : hessFun (I := I) g0 f x e e ≤ C0 * Lambda :=
      (hhess e).trans (mul_le_mul_of_nonneg_left he_le hC0)
    change hessFun (I := I) gt f x e e ≤
      C0 * Lambda + Real.sqrt C0 * (A * Lambda)
    linarith [neg_le_abs (mvfderiv (I := I) f x Dv)]
  calc
    ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        hessFun (I := I) gt f x (basis i) (basis i) ≤
      ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        (C0 * Lambda + Real.sqrt C0 * (A * Lambda)) :=
      Finset.sum_le_sum fun i _ => hdiag i
    _ = (Module.finrank ℝ E : ℝ) *
        (C0 * Lambda + Real.sqrt C0 * (A * Lambda)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [show Module.finrank ℝ (TangentSpace I x) =
        Module.finrank ℝ E by rfl]
    _ = (Module.finrank ℝ E : ℝ) *
        (C0 * Lambda + Real.sqrt C0 *
          ((3 / 2 : ℝ) * Lambda ^ 3 * C1 * Lambda)) := by
      rfl

end DifferentialGeometry.Geometry.Operator

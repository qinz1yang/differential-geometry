module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds

public section

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS exists_tangent_orthonormalBasis_with_norm_sum)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (coframeS_zero_eq_unitZeroSec)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


attribute [local instance] FibreBounds.tensorRSRiemannianNormedAddCommGroup

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_connectionDifferenceFib
    (g₁ g₀ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) n e K J =
      g₀.inner x (e (K 0))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1))) := by
  unfold fiberNormSqComponent
  have happly : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
            (fun k => g₀.inner x (e (K k))))))
      (fun k => e (J k)) =
      Tensor0SSpace.eval
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
            (fun k => g₀.inner x (e (K k)))))
        (fun _ : Fin 1 => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          (e (J 0)) (e (J 1))) := by
    rw [Tensor0SSpace.eval_eq, ConnectionDifference.connectionDifferenceFib_apply_eval, Tensor0SSpace.eval_eq]
  rw [happly, Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_one]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      {δ : ℝ} (_hδ : δ < 1 / 2) (_hδ0 : 0 ≤ δ)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) ≤
        C ^ 2 * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ := connectionDifference_gFibreNorm_le_iteratedCovGrad (I := I) (M := M) g₀
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * C₀, by positivity, ?_⟩
  intro g₁ T δ hδ hδ0 h hbound x
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := hn
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  have hconnectionDifferenceSec : (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x =
      ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x :=
    ConnectionDifference.connectionDifferenceSection_toSection (I := I) g₁ g₀ x
  rw [hconnectionDifferenceSec]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 2 x
    (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) e bse hnE hbse horth]
  have heach : ∀ (K : Fin 1 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) n e K J) ^ 2 ≤ C₀ ^ 2 * G ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_connectionDifferenceFib]
    set u : TangentSpace I x :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hkk : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by
      rw [horth (K 0) (K 0)]; simp
    rw [hkk, one_mul] at hcs
    have hsqrt := hpw g₁ T h hδ hδ0 hbound x (e (J 0)) (e (J 1))
    have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
    rw [hJ0, hJ1, Real.sqrt_one, mul_one, mul_one] at hsqrt
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have hsq_le : g₀.inner x u u ≤ (C₀ * G) ^ 2 := by
      rw [← hsqrt_eq]
      have := mul_self_le_mul_self hsqrt_nn hsqrt
      nlinarith only [this, hsqrt]
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (C₀ * G) ^ 2 := hsq_le
      _ = C₀ ^ 2 * G ^ 2 := by ring
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
          (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n, C₀ ^ 2 * G ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ) *
        (C₀ ^ 2 * G ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * C₀) ^ 2 * G ^ 2 := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [Fintype.card_fin, ← hnE]
        have hsq : Real.sqrt ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 3 :=
          Real.sq_sqrt (by positivity)
        rw [mul_pow, hsq]
        push_cast
        ring

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      (_hbound : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M),
      letI : Bundle.RiemannianBundle
          (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x) ≤
        C ^ 2 * ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I y) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * C₀, by positivity, ?_⟩
  intro g₁ T δ hδ hδ0 h hbound x
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  have hnE : n = Module.finrank ℝ E := hn
  set G : ℝ := ‖((CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  have hconnectionDifferenceSec : (ConnectionDifference.connectionDifferenceSection (I := I) g₁ g₀).toSection x =
      ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x :=
    ConnectionDifference.connectionDifferenceSection_toSection (I := I) g₁ g₀ x
  rw [hconnectionDifferenceSec]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g₀ 1 2 x
    (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) e bse hnE hbse horth]
  have heach : ∀ (K : Fin 1 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) n e K J) ^ 2 ≤ C₀ ^ 2 * G ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_connectionDifferenceFib]
    set u : TangentSpace I x :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hkk : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by
      rw [horth (K 0) (K 0)]; simp
    rw [hkk, one_mul] at hcs
    have hsqrt := hpw g₁ T h hδ hδ0 hbound x (e (J 0)) (e (J 1))
    have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
    rw [hJ0, hJ1, Real.sqrt_one, mul_one, mul_one] at hsqrt
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have hsq_le : g₀.inner x u u ≤ (C₀ * G) ^ 2 := by
      rw [← hsqrt_eq]
      have := mul_self_le_mul_self hsqrt_nn hsqrt
      nlinarith only [this, hsqrt]
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (C₀ * G) ^ 2 := hsq_le
      _ = C₀ ^ 2 * G ^ 2 := by ring
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
          (ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n, C₀ ^ 2 * G ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ) *
        (C₀ ^ 2 * G ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * C₀) ^ 2 * G ^ 2 := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [Fintype.card_fin, ← hnE]
        have hsq : Real.sqrt ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 3 :=
          Real.sq_sqrt (by positivity)
        rw [mul_pow, hsq]
        push_cast
        ring




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds

end

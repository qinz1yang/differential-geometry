module

public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Recast
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Tower
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.JetComparison

@[expose] public section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (covariantTensorInnerPointwise lowerAllUpperIndices lowerAllUpperIndices_apply tensorInnerPointwise)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise tensorInnerPointwise_0s_eq_diag_sum_orthoFrame)

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set Filter Topology Metric
open DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lowerAllUpper_zero_unit
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (W : SmoothCcTensor g 0 s) (w : Fin (0 + s) → E) :
    lowerAllUpperIndices (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)) w =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
          (fun j : Fin s =>
            (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
              (w (Fin.natAdd 0 j))) := by
  let W0 : TensorRSSpace 0 s I x := W.toSection x
  change lowerAllUpperIndices (I := I) (M := M) g 0 s x
      (TensorRSSpace.toModel W0) w =
    (TensorRSSpace.toCLM W0) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
      (fun j : Fin s =>
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (w (Fin.natAdd 0 j)))
  rw [lowerAllUpperIndices_apply, separableFormAt_zero]
  rw [show (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x W0
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq0_eq_normSq0S
    (g : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (W : SmoothCcTensor g 0 s) :
    riemannianFiberNormSq (I := I) (M := M) g 0 s x (W.toSection x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x s
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g 0 s x
    (W.toSection x)]
  rw [show tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel (W.toSection x)) (TensorRSSpace.toModel (W.toSection x)) =
      covariantTensorInnerPointwise (I := I) (M := M) (0 + s) g x
        (lowerAllUpperIndices (I := I) (M := M) g 0 s x
          (TensorRSSpace.toModel (W.toSection x)))
        (lowerAllUpperIndices (I := I) (M := M) g 0 s x
          (TensorRSSpace.toModel (W.toSection x))) from rfl]
  rw [tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) g x (0 + s)
    basis hON _ _]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON) _]
  symm
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (Nat.zero_add s).symm) (Equiv.refl _)) _ _ ?_
  intro slots
  rw [Coordinates.component0S_apply]
  rw [lowerAllUpper_zero_unit (I := I) g s x W]
  rw [sq]
  congr 1 <;>
    (congr 1; funext a;
     simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq];
     rw [ContinuousLinearEquiv.symm_apply_apply];
     congr 1;
     apply Fin.ext;
     simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem fibreNormSq_cross_le
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hequiv : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (s : ℕ) (x : M) (T : SmoothCcTensor g₀ 0 s) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      Λ ^ s * riemannianFiberNormSq (I := I) (M := M) gBase 0 s x
        ((T.recast (g' := gBase)).toSection x) := by
  rw [riemannianFiberNormSq0_eq_normSq0S (I := I) g₀ s x T,
    riemannianFiberNormSq0_eq_normSq0S (I := I) gBase s x (T.recast (g' := gBase))]
  have h := (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_le_of_metric_equiv (I := I) gBase g₀ x s hΛ (hequiv x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from T.toSection x)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))).2
  rwa [zpow_natCast] at h

def morreyUniformConst (Λ Cb Kjet : ℝ) (n s : ℕ) : ℝ :=
  Real.sqrt (Λ ^ s) * (Cb * ((n / 2 + 2 : ℕ) : ℝ) * Kjet)

lemma morreyUniformConst_nonneg {Λ Cb Kjet : ℝ} (hΛ : 0 ≤ Λ) (hCb : 0 ≤ Cb)
    (hKjet : 0 ≤ Kjet) (n s : ℕ) : 0 ≤ morreyUniformConst Λ Cb Kjet n s := by
  unfold morreyUniformConst
  have hp : (0 : ℝ) ≤ Λ ^ s := pow_nonneg hΛ s
  positivity

lemma morreyUniformConst_sq {Λ Cb Kjet : ℝ} (hΛ : 0 ≤ Λ) (n s : ℕ) :
    morreyUniformConst Λ Cb Kjet n s ^ 2 =
      Λ ^ s * (Cb ^ 2 * (((n / 2 + 2 : ℕ) : ℝ) ^ 2 * Kjet ^ 2)) := by
  unfold morreyUniformConst
  rw [mul_pow, Real.sq_sqrt (pow_nonneg hΛ s)]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem fibreMorrey_uniform
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hequiv : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (s : ℕ) {Cb Kjet : ℝ}
    (hbase : ∀ (W : SmoothCcTensor gBase 0 s) (y : M),
      riemannianFiberNormSq (I := I) (M := M) gBase 0 s y (W.toSection y) ≤
        Cb ^ 2 * ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j W‖ ^ 2)
    (hjet : ∀ (S : SmoothCcTensor g₀ 0 s),
      ∀ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (S.recast (g' := gBase))‖ ≤
          Kjet * ∑ i ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s i S‖)
    (T : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      morreyUniformConst Λ Cb Kjet (Module.finrank ℝ E) s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s j T‖ ^ 2 := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ
  set w : ℕ := Module.finrank ℝ E / 2 + 2 with hw_def
  set Q : ℝ := ∑ i ∈ Finset.range w, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s i T‖ ^ 2
    with hQ_def
  set S : ℝ := ∑ i ∈ Finset.range w, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s i T‖
    with hS_def
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hCS : S ^ 2 ≤ (w : ℝ) * Q := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range w)
      (f := fun i => ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s i T‖)
    simpa [hS_def, hQ_def] using h
  have hjet_sq : ∀ j ∈ Finset.range w,
      ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))‖ ^ 2 ≤
        Kjet ^ 2 * S ^ 2 := by
    intro j hj
    have h := hjet T j hj
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))‖ ^ 2
        ≤ (Kjet * S) ^ 2 := h2
      _ = Kjet ^ 2 * S ^ 2 := by ring
  have hjet_sum : (∑ j ∈ Finset.range w,
      ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))‖ ^ 2) ≤
      (w : ℝ) ^ 2 * Kjet ^ 2 * Q := by
    have hstep := Finset.sum_le_sum hjet_sq
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstep
    have hmul : (w : ℝ) * (Kjet ^ 2 * S ^ 2) ≤
        (w : ℝ) * (Kjet ^ 2 * ((w : ℝ) * Q)) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg w)
      exact mul_le_mul_of_nonneg_left hCS (sq_nonneg Kjet)
    calc (∑ j ∈ Finset.range w,
        ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))‖ ^ 2)
        ≤ (w : ℝ) * (Kjet ^ 2 * S ^ 2) := hstep
      _ ≤ (w : ℝ) * (Kjet ^ 2 * ((w : ℝ) * Q)) := hmul
      _ = (w : ℝ) ^ 2 * Kjet ^ 2 * Q := by ring
  have hCb_sq_nn : (0 : ℝ) ≤ Cb ^ 2 := sq_nonneg Cb
  have hbase' :
      riemannianFiberNormSq (I := I) (M := M) gBase 0 s x
          ((T.recast (g' := gBase)).toSection x) ≤
        Cb ^ 2 * ((w : ℝ) ^ 2 * Kjet ^ 2 * Q) :=
    le_trans (hbase (T.recast (g' := gBase)) x)
      (mul_le_mul_of_nonneg_left hjet_sum hCb_sq_nn)
  have hfib := fibreNormSq_cross_le (I := I) gBase g₀ hΛ hequiv s x T
  have hpow_nn : (0 : ℝ) ≤ Λ ^ s := pow_nonneg hΛ0 s
  calc riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x)
      ≤ Λ ^ s * riemannianFiberNormSq (I := I) (M := M) gBase 0 s x
          ((T.recast (g' := gBase)).toSection x) := hfib
    _ ≤ Λ ^ s * (Cb ^ 2 * ((w : ℝ) ^ 2 * Kjet ^ 2 * Q)) :=
        mul_le_mul_of_nonneg_left hbase' hpow_nn
    _ = morreyUniformConst Λ Cb Kjet (Module.finrank ℝ E) s ^ 2 * Q := by
        rw [morreyUniformConst_sq hΛ0, ← hw_def]
        ring

def baseMorreyConst (gBase : SmoothRiemannianMetric I M) (r s : ℕ) : ℝ :=
  (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
    (I := I) (M := M) gBase r s).choose

omit [BoundarylessManifold I M] in
lemma baseMorreyConst_nonneg (gBase : SmoothRiemannianMetric I M) (r s : ℕ) :
    0 ≤ baseMorreyConst (I := I) (M := M) gBase r s :=
  (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
    (I := I) (M := M) gBase r s).choose_spec.1

omit [BoundarylessManifold I M] in
lemma fibreNormSq_le_baseMorreyConst
    (gBase : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor gBase r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) gBase r s x (W.toSection x) ≤
      baseMorreyConst (I := I) (M := M) gBase r s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) gBase r s j W‖ ^ 2 :=
  (exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical
    (I := I) (M := M) gBase r s).choose_spec.2 W x

omit [BoundarylessManifold I M] in
theorem fibreMorrey_uniform_base
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hequiv : ∀ (x : M) (v : TangentSpace I x),
      Λ⁻¹ * gBase.inner x v v ≤ g₀.inner x v v ∧
        g₀.inner x v v ≤ Λ * gBase.inner x v v)
    (s : ℕ) {Kjet : ℝ}
    (hjet : ∀ (S : SmoothCcTensor g₀ 0 s),
      ∀ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
        ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (S.recast (g' := gBase))‖ ≤
          Kjet * ∑ i ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
            ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s i S‖)
    (T : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      morreyUniformConst Λ (baseMorreyConst (I := I) (M := M) gBase 0 s) Kjet
          (Module.finrank ℝ E) s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s j T‖ ^ 2 :=
  fibreMorrey_uniform (I := I) gBase g₀ hΛ hequiv s
    (fibreNormSq_le_baseMorreyConst (I := I) gBase 0 s) hjet T x

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def kjetOneC (n : ℕ) (Λ Λ' : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt (2 * Real.sqrt (Λ ^ n)) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetOnePt n Λ Λ' s

lemma kjetOneC_nonneg {Λ Λ' : ℝ} (hΛ' : 0 ≤ Λ') (n s : ℕ) :
    0 ≤ kjetOneC n Λ Λ' s :=
  mul_nonneg (Real.sqrt_nonneg _) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetOnePt_nonneg hΛ' n s)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem jetCross_l2_one
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (hΛ' : 0 ≤ Λ')
    (s : ℕ) (T : SmoothCcTensor g₀ 0 s) {j : ℕ} (hj : j ≤ 1) :
    ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))‖ ≤
      kjetOneC (Module.finrank ℝ E) Λ Λ' s *
        ∑ k ∈ Finset.range 2, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s k T‖ := by
  have hP : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetOnePt (Module.finrank ℝ E) Λ Λ' s :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetOnePt_nonneg hΛ' _ s
  have h := DifferentialGeometry.metric_iteratedCovGrad_norm_le_sum
    (I := I) (M := M) (g := gBase) (g₀ := g₀) hEq hP 2 1 0 s
    (fun T {j} hj x =>
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.sqrtRiemannianFiberNormSq_one_le (I := I) gBase g₀ hEq hjet s T hj x)
  simpa [kjetOneC, metricJetComparisonConstant] using h T hj

def kjetConst (n : ℕ) (Λ Λ' Λ'' : ℝ) (s : ℕ) : ℝ :=
  Real.sqrt (3 * Real.sqrt (Λ ^ n)) * DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetTowerPt n Λ Λ' Λ'' s

lemma kjetConst_nonneg {Λ Λ' Λ'' : ℝ} (hΛ : 0 ≤ Λ) (hΛ' : 0 ≤ Λ') (hΛ'' : 0 ≤ Λ'')
    (n s : ℕ) : 0 ≤ kjetConst n Λ Λ' Λ'' s :=
  mul_nonneg (Real.sqrt_nonneg _) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetTowerPt_nonneg hΛ hΛ' hΛ'' n s)

omit [NeZero (Module.finrank ℝ E)] in
theorem jetCross_l2
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀ Λ'')
    (hΛ' : 0 ≤ Λ') (hΛ'' : 0 ≤ Λ'')
    (s : ℕ) (T : SmoothCcTensor g₀ 0 s) {j : ℕ} (hj : j ≤ 2) :
    ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (T.recast (g' := gBase))‖ ≤
      kjetConst (Module.finrank ℝ E) Λ Λ' Λ'' s *
        ∑ k ∈ Finset.range 3, ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s k T‖ := by
  have hΛ0 : 0 ≤ Λ := le_trans zero_le_one hEq.1
  have hP : 0 ≤ DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetTowerPt (Module.finrank ℝ E) Λ Λ' Λ'' s :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.jetTowerPt_nonneg hΛ0 hΛ' hΛ'' _ s
  have h := DifferentialGeometry.metric_iteratedCovGrad_norm_le_sum
    (I := I) (M := M) (g := gBase) (g₀ := g₀) hEq hP 3 2 0 s
    (fun T {j} hj x =>
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.sqrtRiemannianFiberNormSq_cross_le (I := I) gBase g₀ hEq hjet hJet1 hJet2 s T hj x)
  simpa [kjetConst, metricJetComparisonConstant] using h T hj

omit [NeZero (Module.finrank ℝ E)] in
theorem kjet_of_class
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀ Λ'')
    (hΛ' : 0 ≤ Λ') (hΛ'' : 0 ≤ Λ'')
    (hdim : Module.finrank ℝ E / 2 + 2 = 3)
    (s : ℕ) (S : SmoothCcTensor g₀ 0 s)
    (j : ℕ) (hj : j ∈ Finset.range (Module.finrank ℝ E / 2 + 2)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 s j (S.recast (g' := gBase))‖ ≤
      kjetConst (Module.finrank ℝ E) Λ Λ' Λ'' s *
        ∑ i ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s i S‖ := by
  rw [hdim] at hj ⊢
  have hj2 : j ≤ 2 := by
    have := Finset.mem_range.mp hj
    omega
  exact jetCross_l2 (I := I) gBase g₀ hEq hjet hJet1 hJet2 hΛ' hΛ'' s S hj2

theorem fibreMorrey_uniform_class
    (gBase g₀ : SmoothRiemannianMetric I M) {Λ Λ' Λ'' : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ)
    (hjet : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 g₀ gBase Λ')
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) Set.univ 1 gBase g₀ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) Set.univ 2 gBase g₀ Λ'')
    (hΛ' : 0 ≤ Λ') (hΛ'' : 0 ≤ Λ'')
    (hdim : Module.finrank ℝ E / 2 + 2 = 3)
    (s : ℕ) (T : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (T.toSection x) ≤
      morreyUniformConst Λ (baseMorreyConst (I := I) (M := M) gBase 0 s)
          (kjetConst (Module.finrank ℝ E) Λ Λ' Λ'' s) (Module.finrank ℝ E) s ^ 2 *
        ∑ j ∈ Finset.range (Module.finrank ℝ E / 2 + 2),
          ‖CovariantGradient.iteratedCovGrad (I := I) g₀ 0 s j T‖ ^ 2 :=
  fibreMorrey_uniform_base (I := I) gBase g₀ hEq.1
    (fun y v => hEq.2 y (Set.mem_univ y) v) s
    (fun S j hj =>
      kjet_of_class (I := I) gBase g₀ hEq hjet hJet1 hJet2 hΛ' hΛ'' hdim s S j hj) T x

end DifferentialGeometry.Analysis.Sobolev

end

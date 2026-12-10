module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.MetricComparisonEndomorphismFieldJetBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Coefficients.SecondOrderLipschitzBounds
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.UniformInverseMetricDifferenceSlotCoefficientBounds
public import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.UniformRS

public import DifferentialGeometry.Geometry.Metric.Volume.UniformComparison
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotDifferenceFactor

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Metric.Volume
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.EndomorphismInsertion
open DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Integration.L2.Tensor
  (integrable_riemannianFiberNormSq_toSection
   tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Integration.L2.Tensor (inverseMetricDifferenceSlotCoefficient_eq_slotInsertEndoCc normSq_le_integral_of_pointwise_fiberNormSq_le_rs norm_le_of_pointwise_fiberNormSq_bound_rs tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs)
open DifferentialGeometry.Geometry.Connection.CovariantGradient (iteratedCovGrad iteratedCovGrad_zero)
open DifferentialGeometry.Analysis.Sobolev (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo operatorFieldComposition_h2_h2_to_h2_uniform_bound exists_uniform_inverseMetricDifferenceSlotCoefficient_secondOrder_bound)
open DifferentialGeometry.Geometry.Connection.OperatorField (ccOperatorFieldComp)
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet (ccTensorToHs)
open DifferentialGeometry.Analysis.Spectral (metricComparisonEndomorphismField inverseMetricDifferenceSlotCoefficient iteratedCovGrad_add iteratedCovGrad_neg)
open DifferentialGeometry.Analysis.Spectral
  (h2CovsumC h2CovsumC_nonneg IsCurvAction0 covsum_hs_two exists_uniform_curvature_action_parameters)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower
  (metricComparisonEndomorphismField_diff_split iteratedCovGrad_slotInsert_fullRaised_id_succ_eq_zero
   sharpFlatEndoCc_eq_slotInsert_fullRaised)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SlotInsertion (slotInsertEndoCc)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus (slotInsertEndoCc_add)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem permICG (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (T : SmoothCcTensor g 0 s) (k : ℕ) :
    ‖iteratedCovGrad (I := I) g 0 s k
        (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ T)‖ =
      ‖iteratedCovGrad (I := I) g 0 s k T‖ := by
  classical
  have hbridge : ∀ W : SmoothCcTensor g 0 s,
      ‖iteratedCovGrad (I := I) g 0 s k W‖ ^ 2 =
        ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (s + k) x
          ((iteratedCovGrad (I := I) g 0 s k W).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    intro W
    rw [SmoothCcTensor.norm_def (I := I) (M := M)
      (iteratedCovGrad (I := I) g 0 s k W)]
    exact tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
      (I := I) (M := M) g (s + k)
        (iteratedCovGrad (I := I) g 0 s k W)
  have hsq :
      ‖iteratedCovGrad (I := I) g 0 s k
          (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ T)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g 0 s k T‖ ^ 2 := by
    rw [hbridge (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ T), hbridge T]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun x =>
        Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
          (I := I) (M := M) g σ T k x))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [I.Boundaryless] in
private theorem perturbICG
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g 2 2 i
        (slotInsertEndoCc (I := I) (M := M) g 1
          (symmRaiseEndo (I := I) (M := M) g T))‖ ≤
      3 * ‖iteratedCovGrad (I := I) g 0 2 i T‖ := by
  have hslot := iteratedCovGrad_slotInsertEndoCc_one_le_three_mul_slotInsertEndoCc_zero (I := I) (M := M) hDim g i
    (symmRaiseEndo (I := I) (M := M) g T)
  have hbase :
      ‖iteratedCovGrad (I := I) g 1 1 i
          (slotInsertEndoCc (I := I) (M := M) g 0
            (symmRaiseEndo (I := I) (M := M) g T))‖ ≤
        ‖iteratedCovGrad (I := I) g 0 2 i T‖ := by
    rw [insert_symmRaise_eq (I := I) (M := M) g T]
    calc
      _ = ‖iteratedCovGrad (I := I) g 0 2 i
          (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))‖ := by
            simpa only [Nat.zero_add, Nat.reduceAdd] using
              norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
                (I := I) (M := M) g 0
                (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 2) 1)
                  (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) i
      _ = ‖iteratedCovGrad (I := I) g 0 2 i
          (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)‖ :=
        permICG (I := I) (M := M) g
          (Equiv.swap (0 : Fin 2) 1)
          (Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) i
      _ ≤ _ := Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.symm_iteratedCovGrad_norm (I := I) (M := M) g T i
  exact hslot.trans (mul_le_mul_of_nonneg_left hbase (by norm_num))

omit [I.Boundaryless] in
private theorem idSlotJet
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) ≤
      27 * ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
  have h0 : ‖iteratedCovGrad (I := I) g 2 2 0
      (slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2 ≤
      27 * ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal := by
    rw [iteratedCovGrad_zero]
    exact norm_le_of_pointwise_fiberNormSq_bound_rs (I := I) (M := M) g 2 2
      (slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g)) 27
      (riemannianFiberNormSq_slotInsertEndoCc_metricComparisonEndomorphismField_le (I := I) (M := M) hDim g)
  have h1 : ‖iteratedCovGrad (I := I) g 2 2 1
      (slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ = 0 :=
    iteratedCovGrad_slotInsertEndoCc_metricComparisonEndomorphismField_succ_eq_zero (I := I) (M := M) hDim g 0
  have h2 : ‖iteratedCovGrad (I := I) g 2 2 2
      (slotInsertEndoCc (I := I) (M := M) g 1
        (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ = 0 :=
    iteratedCovGrad_slotInsertEndoCc_metricComparisonEndomorphismField_succ_eq_zero (I := I) (M := M) hDim g 1
  have hexp : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) =
      ‖iteratedCovGrad (I := I) g 2 2 0
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2 +
      ‖iteratedCovGrad (I := I) g 2 2 1
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2 +
      ‖iteratedCovGrad (I := I) g 2 2 2
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2 := by
    norm_num [Finset.sum_range_succ]
  rw [hexp, h1, h2]
  simpa using h0

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
private theorem iteratedCovGradNormSq_add_le (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s) :
    (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g r s j (A + B)‖ ^ 2) ≤
      2 * ((∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
  calc
    (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g r s j (A + B)‖ ^ 2) ≤
        ∑ j ∈ Finset.range 3,
          2 * (‖iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [iteratedCovGrad_add]
      have htri := norm_add_le
        (iteratedCovGrad (I := I) g r s j A)
        (iteratedCovGrad (I := I) g r s j B)
      calc
        ‖iteratedCovGrad (I := I) g r s j A +
            iteratedCovGrad (I := I) g r s j B‖ ^ 2 ≤
            (‖iteratedCovGrad (I := I) g r s j A‖ +
              ‖iteratedCovGrad (I := I) g r s j B‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * (‖iteratedCovGrad (I := I) g r s j A‖ ^ 2 +
            ‖iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
          nlinarith [sq_nonneg
            (‖iteratedCovGrad (I := I) g r s j A‖ -
              ‖iteratedCovGrad (I := I) g r s j B‖)]
    _ = 2 * ((∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s j A‖ ^ 2) +
        ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r s j B‖ ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]

theorem invCoeff_h2_lip_uniform
    (hDim : Module.finrank ℝ E = 3)
    (gBase : SmoothRiemannianMetric I M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ g : SmoothRiemannianMetric I M,
        MetricUniformEquivalentOn (I := I) Set.univ gBase g Λ →
        (∀ a : ℕ, a ≤ 3 →
          MetricCovDerivOrderBoundOn (I := I) Set.univ a g gBase Λ) →
        ∀ (T U : SmoothCcTensor g 0 2)
          (gT gU : SmoothRiemannianMetric I M),
          (∀ (y : M) (v w : TangentSpace I y),
            gT.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g T y v w) →
          (∀ (y : M) (v w : TangentSpace I y),
            gU.inner y v w =
              g.inner y v w + ccTensorBilinSymm (I := I) g U y v w) →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ ≤ ρ →
          ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖ ≤ ρ →
          (∀ x : M,
            riemannianFiberNormSq (I := I) (M := M) g 2 2 x
                ((inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                  inverseMetricDifferenceSlotCoefficient (I := I) g gU).toSection x) ≤
              (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
                (T - U)‖) ^ 2) ∧
            (∑ j ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 2 2 j
                (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                  inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) ≤
              (C * ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ)
                (T - U)‖) ^ 2 := by
  classical
  obtain ⟨Kcurv, hKcurv⟩ :=
    exists_uniform_curvature_action_parameters (I := I) (M := M) gBase hΛ
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    exists_uniform_inverseMetricDifferenceSlotCoefficient_secondOrder_bound (I := I) (M := M) hDim gBase hΛ
  obtain ⟨Cmul, hCmul, hmul⟩ :=
    operatorFieldComposition_h2_h2_to_h2_uniform_bound (I := I) (M := M) hDim gBase hΛ 2 2 2
  obtain ⟨Cpt, hCpt, hpoint⟩ :=
    DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.morreyRS_uniform (I := I) (M := M) hDim gBase hΛ 2 2
  let Ch : ℝ := h2CovsumC Kcurv.rankTwo
  let vol : ℝ := volCompareC (E := E) Λ *
    ((riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ).toReal
  let Cp : ℝ := 3 * Ch
  let Z : ℝ := 2 * ((Cinv * ρ) ^ 2 + 27 * vol)
  let A : ℝ := Real.sqrt Z
  let C0 : ℝ := Cmul ^ 2 * Cp * A ^ 2
  let C : ℝ := (Cpt + 1) * C0
  have hCh : 0 ≤ Ch := by
    dsimp only [Ch]; exact h2CovsumC_nonneg Kcurv.rankTwo
  have hvol : 0 ≤ vol := by
    dsimp only [vol]
    exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hCp : 0 ≤ Cp := by
    dsimp only [Cp]
    exact mul_nonneg (by norm_num) hCh
  have hZ : 0 ≤ Z := by
    dsimp only [Z]
    exact mul_nonneg (by norm_num)
      (add_nonneg (sq_nonneg (Cinv * ρ)) (mul_nonneg (by norm_num) hvol))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hAsq : A ^ 2 = Z := by simpa only [A] using Real.sq_sqrt hZ
  have hC0 : 0 ≤ C0 := by
    dsimp only [C0]
    exact mul_nonneg (mul_nonneg (sq_nonneg Cmul) hCp) (sq_nonneg A)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (add_nonneg hCpt (by norm_num)) hC0
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro g hEq hjet T U gT gU hTtie hUtie hT hU
  have hact : IsCurvAction0 (I := I) (M := M) g 2 Kcurv.rankTwo :=
    (hKcurv.bounds g hEq hjet).1
  have hjet1 := hjet 1 (by norm_num)
  have hjet2 := hjet 2 (by norm_num)
  have hvolg : ((riemannianVolumeMeasure (I := I) (M := M) g) Set.univ).toReal ≤
      vol := by
    simpa only [vol] using
      (volumeReal_cross (I := I) (M := M) gBase g hEq).1
  let NT : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let NU : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) U‖
  let N : ℝ := ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  have hid : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) ≤ 27 * vol := by
    refine (idSlotJet (I := I) (M := M) hDim g).trans ?_
    exact mul_le_mul_of_nonneg_left hvolg (by norm_num)
  have hfull : ∀ gm : SmoothRiemannianMetric I M,
      ∀ W : SmoothCcTensor g 0 2,
      ‖ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) W‖ ≤ ρ →
      (∀ (y : M) (v w : TangentSpace I y),
        gm.inner y v w =
          g.inner y v w + ccTensorBilinSymm (I := I) g W y v w) →
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 2 2 j
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gm))‖ ^ 2) ≤ A ^ 2 := by
    intro gm W hW hWtie
    rw [slotInsertEndoCc_metricComparisonEndomorphismField_eq_inverseMetricDifferenceSlotCoefficient_add_slotInsertEndoCc_self (I := I) (M := M) g gm]
    have hdiff := (hinv g hEq hjet W gm hW hWtie).2
    calc
      _ ≤ 2 * ((∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 2 2 j
            (inverseMetricDifferenceSlotCoefficient (I := I) g gm)‖ ^ 2) +
          ∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 2 2 j
              (slotInsertEndoCc (I := I) (M := M) g 1
                (metricComparisonEndomorphismField (I := I) (M := M) g g))‖ ^ 2) :=
        iteratedCovGradNormSq_add_le (I := I) (M := M) g _ _
      _ ≤ 2 * ((Cinv * ρ) ^ 2 + 27 * vol) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ hid) (by norm_num)
        refine hdiff.trans ?_
        exact pow_le_pow_left₀
          (mul_nonneg hCinv (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hW hCinv) 2
      _ = A ^ 2 := by rw [hAsq]
  have hfullT := hfull gT T hT hTtie
  have hfullU := hfull gU U hU hUtie
  have hpert : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (slotInsertEndoCc (I := I) (M := M) g 1
          (symmRaiseEndo (I := I) (M := M) g (T - U)))‖ ^ 2) ≤
      (Cp * N) ^ 2 := by
    have hsum : ∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 2 j (T - U)‖ ≤ Ch * N := by
      dsimp only [Ch, N]
      exact covsum_hs_two (I := I) (M := M) g 2 hact (T - U)
    have hsq : (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 2 j (T - U)‖ ^ 2) ≤ (Ch * N) ^ 2 :=
      (Finset.sum_sq_le_sq_sum_of_nonneg (fun j _ => norm_nonneg _)).trans
        (pow_le_pow_left₀
          (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hsum 2)
    calc
      (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 2 2 j
            (slotInsertEndoCc (I := I) (M := M) g 1
              (symmRaiseEndo (I := I) (M := M) g (T - U)))‖ ^ 2) ≤
          ∑ j ∈ Finset.range 3,
            (3 * ‖iteratedCovGrad (I := I) g 0 2 j (T - U)‖) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _)
          (perturbICG (I := I) (M := M) hDim g (T - U) j) 2
      _ = 9 * (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 2 j (T - U)‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ 9 * (Ch * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (Cp * N) ^ 2 := by dsimp only [Cp]; ring
  have hMid : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (symmRaiseEndo (I := I) (M := M) g (T - U)))
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gT)))‖ ^ 2) ≤
      (Cmul * (Cp * N) * A) ^ 2 :=
    hmul g hEq hjet1 hjet2 _ _ (Cp * N) A
      (mul_nonneg hCp hN) hA hpert hfullT
  have hOut : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
          (slotInsertEndoCc (I := I) (M := M) g 1
            (metricComparisonEndomorphismField (I := I) (M := M) g gU))
          (ccOperatorFieldComp (I := I) (M := M) g 2 2 2
            (slotInsertEndoCc (I := I) (M := M) g 1
              (symmRaiseEndo (I := I) (M := M) g (T - U)))
            (slotInsertEndoCc (I := I) (M := M) g 1
              (metricComparisonEndomorphismField (I := I) (M := M) g gT))))‖ ^ 2) ≤
      (C0 * N) ^ 2 := by
    have h := hmul g hEq hjet1 hjet2 _ _ A (Cmul * (Cp * N) * A) hA
      (mul_nonneg (mul_nonneg hCmul (mul_nonneg hCp hN)) hA) hfullU hMid
    refine h.trans (le_of_eq ?_)
    dsimp only [C0]
    ring
  have hD : (∑ j ∈ Finset.range 3,
      ‖iteratedCovGrad (I := I) g 2 2 j
        (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
          inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) ≤ (C0 * N) ^ 2 := by
    rw [inverseMetricDifferenceSlotCoefficient_sub_eq_neg_comp (I := I) (M := M) g gT gU T U hTtie hUtie]
    simp only [iteratedCovGrad_neg, norm_neg]
    exact hOut
  have hC0C : C0 ≤ C := by
    dsimp only [C]
    calc
      C0 = 1 * C0 := by ring
      _ ≤ (Cpt + 1) * C0 :=
        mul_le_mul_of_nonneg_right (by linarith) hC0
  have hCptC : Cpt * C0 ≤ C := by
    dsimp only [C]
    calc
      Cpt * C0 ≤ Cpt * C0 + C0 := le_add_of_nonneg_right hC0
      _ = (Cpt + 1) * C0 := by ring
  refine ⟨?_, ?_⟩
  · intro x
    have hpt := hpoint g hEq hjet1 hjet2
      (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
        inverseMetricDifferenceSlotCoefficient (I := I) g gU) x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          ((inverseMetricDifferenceSlotCoefficient (I := I) g gT -
            inverseMetricDifferenceSlotCoefficient (I := I) g gU).toSection x) ≤
          Cpt ^ 2 * (∑ j ∈ Finset.range 3,
            ‖iteratedCovGrad (I := I) g 2 2 j
              (inverseMetricDifferenceSlotCoefficient (I := I) g gT -
                inverseMetricDifferenceSlotCoefficient (I := I) g gU)‖ ^ 2) := hpt
      _ ≤ Cpt ^ 2 * (C0 * N) ^ 2 :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg Cpt)
      _ = (Cpt * C0 * N) ^ 2 := by ring
      _ ≤ (C * N) ^ 2 :=
        pow_le_pow_left₀
          (mul_nonneg (mul_nonneg hCpt hC0) hN)
          (mul_le_mul_of_nonneg_right hCptC hN) 2
  · refine hD.trans ?_
    exact pow_le_pow_left₀ (mul_nonneg hC0 hN)
      (mul_le_mul_of_nonneg_right hC0C hN) 2

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients

end

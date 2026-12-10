module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.TensorRaise
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondOrderSobolevBound
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Action.FirstOrderExtensions
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

abbrev H2.rank4H2 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 4 (2 : ℝ)

abbrev H2.rank4End (g : SmoothRiemannianMetric I M) :=
  H2.rank4H2 (I := I) (M := M) g →L[ℝ] H2.rank4H2 (I := I) (M := M) g

local instance rank4EndNorm
    (g : SmoothRiemannianMetric I M) :
    NormedAddCommGroup (H2.rank4End (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance rank4EndSpace
    (g : SmoothRiemannianMetric I M) :
    NormedSpace ℝ (H2.rank4End (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedSpace

def metricPerturbationCoefficientH2
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    SmoothCcTensor g 4 4 :=
  Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3
    (DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma metricPerturbationCoefficientH2_add
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2) :
      metricPerturbationCoefficientH2 (I := I) (M := M) g (T + U) =
      metricPerturbationCoefficientH2 (I := I) (M := M) g T +
        metricPerturbationCoefficientH2 (I := I) (M := M) g U := by
  simp only [metricPerturbationCoefficientH2, DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo_add, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_add]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma metricPerturbationCoefficientH2_smul
    (g : SmoothRiemannianMetric I M) (a : ℝ) (T : SmoothCcTensor g 0 2) :
    metricPerturbationCoefficientH2 (I := I) (M := M) g (a • T) =
      a • metricPerturbationCoefficientH2 (I := I) (M := M) g T := by
  simp only [metricPerturbationCoefficientH2, DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo_smul, Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma perm_iteratedCovGrad_norm
    (g : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 2))
    (T : SmoothCcTensor g 0 2) (k : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k
        (domDomCongrSection (I := I) g σ T)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ := by
  classical
  set μ := riemannianVolumeMeasure (I := I) (M := M) g
  have hbridge : ∀ W : SmoothCcTensor g 0 2,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k W‖ ^ 2 =
        ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (2 + k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 k W).toSection x) ∂μ := by
    intro W
    rw [SmoothCcTensor.norm_def (I := I) (M := M)
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 k W)]
    exact Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
      (I := I) (M := M) g (2 + k)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 k W)
  have hintegrand : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (2 + k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 k
            (domDomCongrSection (I := I) g σ T)).toSection x) =
        riemannianFiberNormSq (I := I) (M := M) g 0 (2 + k) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T).toSection x) :=
    fun x => riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g (s := 2) σ T k x
  have hsq :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k
          (domDomCongrSection (I := I) g σ T)‖ ^ 2 =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ ^ 2 := by
    rw [hbridge (domDomCongrSection (I := I) g σ T), hbridge T]
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall hintegrand)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma symm_iteratedCovGrad_norm
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (k : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k
        (SectionDifference.ccTensor02Symm (I := I) (M := M) g T)‖ ≤
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ := by
  classical
  let Tsw : SmoothCcTensor g 0 2 :=
    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) T
  have hiter :
      CovariantGradient.iteratedCovGrad (I := I) g 0 2 k
          (SectionDifference.ccTensor02Symm (I := I) (M := M) g T) =
        (1 / 2 : ℝ) • CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T +
          (1 / 2 : ℝ) • CovariantGradient.iteratedCovGrad (I := I) g 0 2 k Tsw := by
    dsimp only [Tsw]
    exact SectionDifference.iteratedCovGrad_ccTensor02Symm_eq (I := I) (M := M) g T k
  rw [hiter]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have habs : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by
    rw [Real.norm_eq_abs]
    norm_num
  rw [habs]
  have hperm :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k Tsw‖ =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ := by
    exact perm_iteratedCovGrad_norm (I := I) (M := M) g
      (Equiv.swap (0 : Fin 2) 1) T k
  rw [hperm]
  have hnn : 0 ≤ ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k T‖ := norm_nonneg _
  linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma raise_iteratedCovGrad_norm
    (g : SmoothRiemannianMetric I M) (s i : ℕ)
    (W : SmoothCcTensor g 0 (s + 2)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 1 (s + 1) i
        (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s W)‖ =
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) i W‖ := by
  have hsq :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 1 (s + 1) i
          (DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g s W)‖ ^ 2 =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 (s + 2) i W‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def, SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun x => ?_)
    exact Tensor.CovGrad.ConnectionDifference.riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
      (I := I) (M := M) g s W i x
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [I.Boundaryless] in
lemma norm_iteratedCovGrad_slotInsertEndoCc_le_of_finrank_eq_three
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3 Λ)‖ ≤
      27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ := by
  classical
  set F : M → ℝ := fun x => 27 *
    riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
      ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)).toSection x) with hF
  have hFint : MeasureTheory.Integrable F
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    dsimp only [F]
    exact (Integration.L2.Tensor.integrable_riemannianFiberNormSq_toSection
      (I := I) (M := M) g 1 (1 + i)
        (CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ))).const_mul _
  have hpt : ∀ x,
      riemannianFiberNormSq (I := I) (M := M) g 4 (4 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 4 4 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3 Λ)).toSection x) ≤
        F x := by
    intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo
      (I := I) (M := M) g 3 Λ i x
    rw [hDim] at h
    norm_num at h
    simpa only [F, Nat.reduceAdd] using h
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 4 (4 + i)
      (CovariantGradient.iteratedCovGrad (I := I) g 4 4 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3 Λ)) F hFint hpt
  have hint :
      ∫ x, riemannianFiberNormSq (I := I) (M := M) g 1 (1 + i) x
          ((CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)).toSection x)
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
    rw [SmoothCcTensor.norm_def,
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
        (I := I) (M := M) g 1 (1 + i)]
  rw [hF, MeasureTheory.integral_const_mul, hint] at hsq
  refine le_of_sq_le_sq ?_
    (mul_nonneg (by norm_num) (norm_nonneg _))
  calc
    ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 3 Λ)‖ ^ 2
        ≤ 27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := hsq
    _ ≤ (27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
        (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖) ^ 2 := by
      nlinarith [sq_nonneg
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖]

private theorem perturbCc_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 2,
      ‖appHs (I := I) (M := M) g 4 4 2
          (metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ := by
  classical
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 2 2
  obtain ⟨Capp, hCapp, happ⟩ :=
    appHs_h2_norm (I := I) (M := M) hDim g 4 4
  let C : ℝ := Capp * 27 * Cin
  refine ⟨C, by
    dsimp only [C]
    positivity, ?_⟩
  intro T
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let A : ℝ := 27 * (Cin * N)
  have hN : 0 ≤ N := norm_nonneg _
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity
  have hper : ∀ j,
      ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
          (metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖ ≤
        27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ := by
    intro j
    let Λ := DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T
    have hslot := norm_iteratedCovGrad_slotInsertEndoCc_le_of_finrank_eq_three (I := I) (M := M) hDim g j Λ
    have hbase :
        ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 j
            (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ≤
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ := by
      rw [show Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ =
          DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
            (domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1)
              (SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) from by
        simpa only [Λ] using
          DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g T]
      calc
        _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1)
              (SectionDifference.ccTensor02Symm (I := I) (M := M) g T))‖ := by
              simpa only [Nat.zero_add, Nat.reduceAdd] using
                raise_iteratedCovGrad_norm (I := I) (M := M) g 0 j
                  (domDomCongrSection (I := I) g
                    (Equiv.swap (0 : Fin 2) 1)
                    (SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
        _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j
            (SectionDifference.ccTensor02Symm (I := I) (M := M) g T)‖ := by
              exact perm_iteratedCovGrad_norm (I := I) (M := M) g
                (Equiv.swap (0 : Fin 2) 1)
                (SectionDifference.ccTensor02Symm (I := I) (M := M) g T) j
        _ ≤ _ := symm_iteratedCovGrad_norm (I := I) (M := M) g T j
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase (by norm_num))
    simpa only [metricPerturbationCoefficientH2, Λ] using hslot
  have hsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
            (metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖ ≤
        A := by
    calc
      _ ≤ ∑ j ∈ Finset.range 3,
          27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ :=
        Finset.sum_le_sum fun j _ => hper j
      _ = 27 * ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ := by
        rw [Finset.mul_sum]
      _ ≤ 27 * (Cin * N) :=
        mul_le_mul_of_nonneg_left (by
          have h := hin T
          rw [show (((2 : ℕ) : ℝ)) = 2 by norm_num] at h
          simpa only [N, Nat.reduceAdd] using h) (by norm_num)
      _ = A := rfl
  have hsq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
          (metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖ ^ 2) ≤ A ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j
            (metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg
          (fun j _ => norm_nonneg _)
      _ ≤ A ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hsum 2
  have hop := happ
    (metricPerturbationCoefficientH2 (I := I) (M := M) g T) A hA hsq
  calc
    _ ≤ Capp * A := hop
    _ = C * N := by
      dsimp only [A, C]
      ring

noncomputable def perturbCcLin
    (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 →ₗ[ℝ]
      H2.rank4End (I := I) (M := M) g where
  toFun := fun T =>
    appHs (I := I) (M := M) g 4 4 2
      (metricPerturbationCoefficientH2 (I := I) (M := M) g T)
  map_add' := fun T U => by
    apply ContinuousLinearMap.ext
    intro V
    rw [metricPerturbationCoefficientH2_add, appHs_add, add_apply]
  map_smul' := fun a T => by
    apply ContinuousLinearMap.ext
    intro V
    simpa only [RingHom.id_apply, smul_apply,
      metricPerturbationCoefficientH2_smul] using
      appHs_smul (I := I) (M := M) g 4 4 2 a
        (metricPerturbationCoefficientH2 (I := I) (M := M) g T) V

noncomputable def metricPerturbationOperatorH2
    (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g →L[ℝ]
      H2.rank4End (I := I) (M := M) g :=
  LinearMap.extendOfNorm (σ₁₂ := RingHom.id ℝ)
    (perturbCcLin (I := I) (M := M) g)
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))

theorem metricPerturbationOperatorH2_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    metricPerturbationOperatorH2 (I := I) (M := M) g
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T) =
      appHs (I := I) (M := M) g 4 4 2
        (metricPerturbationCoefficientH2 (I := I) (M := M) g T) := by
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  change
    ((perturbCcLin (I := I) (M := M) g).extendOfNorm
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)))
        ((ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) T) =
      perturbCcLin (I := I) (M := M) g T
  apply LinearMap.extendOfNorm_eq hdense
  obtain ⟨C, _, hC⟩ := perturbCc_bound (I := I) (M := M) hDim g
  exact ⟨C, hC⟩

theorem metricPerturbationOperatorH2_norm_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : DifferentialGeometry.Analysis.Spectral.metricH2 (I := I) (M := M) g,
        ‖metricPerturbationOperatorH2 (I := I) (M := M) g T‖ ≤ C * ‖T‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    perturbCc_bound (I := I) (M := M) hDim g
  refine ⟨C, hC, fun T => ?_⟩
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hop : ‖metricPerturbationOperatorH2 (I := I) (M := M) g‖ ≤ C := by
    unfold metricPerturbationOperatorH2
    apply LinearMap.opNorm_extendOfNorm_le hdense hC
    exact hbound
  calc
    _ ≤ ‖metricPerturbationOperatorH2 (I := I) (M := M) g‖ * ‖T‖ :=
      (metricPerturbationOperatorH2 (I := I) (M := M) g).le_opNorm T
    _ ≤ C * ‖T‖ :=
      mul_le_mul_of_nonneg_right hop (norm_nonneg _)

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation

end

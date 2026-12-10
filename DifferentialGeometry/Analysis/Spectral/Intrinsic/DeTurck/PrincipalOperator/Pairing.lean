module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.SmoothCoreIdentification
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.H2
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.MetricPerturbation.InverseH2
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.Application

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Pairing

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.Variational
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

private abbrev rank2H4 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)

abbrev rank2H1 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 ((1 : ℕ) : ℝ)

private abbrev rank4H2 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 4 (2 : ℝ)

abbrev rank4H1 (g : SmoothRiemannianMetric I M) :=
  Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 4 ((1 : ℕ) : ℝ)

abbrev rank4End1 (g : SmoothRiemannianMetric I M) :=
  rank4H1 (I := I) (M := M) g →L[ℝ]
    rank4H1 (I := I) (M := M) g

private abbrev rank4End2 (g : SmoothRiemannianMetric I M) :=
  rank4H2 (I := I) (M := M) g →L[ℝ]
    rank4H2 (I := I) (M := M) g

local instance rank4End1Norm
    (g : SmoothRiemannianMetric I M) :
    NormedAddCommGroup (rank4End1 (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedAddCommGroup

local instance rank4End1Space
    (g : SmoothRiemannianMetric I M) :
    NormedSpace ℝ (rank4End1 (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedSpace

private local instance rank4End2Norm
    (g : SmoothRiemannianMetric I M) :
    NormedAddCommGroup (rank4End2 (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedAddCommGroup

private local instance rank4End2Space
    (g : SmoothRiemannianMetric I M) :
    NormedSpace ℝ (rank4End2 (I := I) (M := M) g) :=
  ContinuousLinearMap.toNormedSpace

omit [BoundarylessManifold I M] in
private theorem incl_core
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    {τ σ : ℝ} (hτσ : τ ≤ σ) (W : SmoothCcTensor g 0 s) :
    Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
        (r := 0) (s := s) hτσ
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s σ W) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s τ W := by
  apply Tensor.SobolevScale.TensorHs.ext
  funext i
  simp only [Tensor.SobolevScale.Embedding.tensorHsInclusion_coeff_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]

noncomputable def secondCovariantDerivativeH3ToH1
    (g : SmoothRiemannianMetric I M) :
    metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      rank4H1 (I := I) (M := M) g := by
  let J : metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2
        (((1 : ℕ) : ℝ) + (2 : ℝ)) :=
    (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
      (by norm_num : (3 : ℝ) =
        ((1 : ℕ) : ℝ) + (2 : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap
  exact (iterCovGradHs (I := I) (M := M) g 2 2 1).comp J

noncomputable def cometricDoubleTraceH1
    (g : SmoothRiemannianMetric I M) :
    rank4H1 (I := I) (M := M) g →L[ℝ]
      rank2H1 (I := I) (M := M) g :=
  appHs (I := I) (M := M) g 4 2 1
    (cometricDoubleTraceField (I := I) g 2)

private theorem hessianH1_core
    (g : SmoothRiemannianMetric I M) (U : SmoothCcTensor g 0 2) :
    secondCovariantDerivativeH3ToH1 (I := I) (M := M) g
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (3 : ℝ) U) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 ((1 : ℕ) : ℝ)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 U) := by
  unfold secondCovariantDerivativeH3ToH1
  rw [ContinuousLinearMap.comp_apply]
  convert iterCovGradHs_apply_ccTensorToHs (I := I) (M := M) g 2 2 1 U using 1
  congr 1

private theorem traceH1_core
    (g : SmoothRiemannianMetric I M) (V : SmoothCcTensor g 0 4) :
    cometricDoubleTraceH1 (I := I) (M := M) g
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 ((1 : ℕ) : ℝ) V) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 ((1 : ℕ) : ℝ)
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
          (cometricDoubleTraceField (I := I) g 2) V) := by
  exact appHs_apply_ccTensorToHs (I := I) (M := M) g 4 2 1
    (cometricDoubleTraceField (I := I) g 2) V

omit [I.Boundaryless] in
private theorem pcoeff_iteratedCovGrad_le
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (i : ℕ) :
    ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 i
        (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖ ≤
      27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ := by
  let Λ := DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.symmRaiseEndo (I := I) (M := M) g T
  have hslot := MetricPerturbation.norm_iteratedCovGrad_slotInsertEndoCc_le_of_finrank_eq_three (I := I) (M := M) hDim g i Λ
  have hbase :
      ‖CovariantGradient.iteratedCovGrad (I := I) g 1 1 i
          (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ≤
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i T‖ := by
    rw [show Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.slotInsertEndoCc (I := I) (M := M) g 0 Λ =
        DifferentialGeometry.Geometry.Operator.Tensor.cometricRaiseSlot0Field (I := I) (M := M) g 0
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)) from by
      simpa only [Λ] using DifferentialGeometry.Geometry.Operator.SymmetricEndomorphism.insert_symmRaise_eq (I := I) (M := M) g T]
    calc
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
            (Equiv.swap (0 : Fin 2) 1)
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))‖ := by
            simpa only [Nat.zero_add, Nat.reduceAdd] using
              MetricPerturbation.raise_iteratedCovGrad_norm (I := I) (M := M) g 0 i
                (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
                  (Equiv.swap (0 : Fin 2) 1)
                  (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T))
      _ = ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 i
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T)‖ :=
        MetricPerturbation.perm_iteratedCovGrad_norm (I := I) (M := M) g
          (Equiv.swap (0 : Fin 2) 1)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g T) i
      _ ≤ _ := MetricPerturbation.symm_iteratedCovGrad_norm (I := I) (M := M) g T i
  exact hslot.trans
    (mul_le_mul_of_nonneg_left hbase (by norm_num))

private theorem pcoeff1_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 2,
      ‖appHs (I := I) (M := M) g 4 4 1
          (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g T)‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖ := by
  classical
  obtain ⟨CinT, hCinT, hinT⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 2 2
  obtain ⟨CinW, hCinW, hinW⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 4 1
  obtain ⟨Cout, hCout, hout⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g 4 1
  obtain ⟨Cmul, hCmul, hmul⟩ :=
    exists_sobolev_norm_comp_le_of_h2_h1 (I := I) (M := M) hDim g 0 4 4
  let C : ℝ := 54 * Cout * Cmul * CinT * CinW
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro T
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 4 ((1 : ℕ) : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 4 (by positivity)
  unfold appHs
  apply LinearMap.opNorm_extendOfNorm_le hdense
    (C := C *
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖)
    (mul_nonneg (by dsimp only [C]; positivity) (norm_nonneg _))
  intro W
  let NT : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T‖
  let NW : ℝ :=
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 ((1 : ℕ) : ℝ) W‖
  let A : ℝ := 27 * CinT * NT
  let B : ℝ := CinW * NW
  let Φ := MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g T
  let Y : SmoothCcTensor g 0 4 :=
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4 Φ W
  have hNT : 0 ≤ NT := norm_nonneg _
  have hNW : 0 ≤ NW := norm_nonneg _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hTsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ≤ CinT * NT := by
    change ∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ≤
      CinT * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 ((2 : ℕ) : ℝ) T‖
    exact hinT T
  have hΦsum :
      ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j Φ‖ ≤ A := by
    calc
      _ ≤ ∑ j ∈ Finset.range 3,
          27 * ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ :=
        Finset.sum_le_sum fun j _ =>
          pcoeff_iteratedCovGrad_le (I := I) (M := M) hDim g T j
      _ = 27 * ∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ := by
        rw [Finset.mul_sum]
      _ ≤ 27 * (CinT * NT) :=
        mul_le_mul_of_nonneg_left hTsum (by norm_num)
      _ = A := by dsimp only [A]; ring
  have hΦsq :
      (∑ j ∈ Finset.range 3,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j Φ‖ ^ 2) ≤ A ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 3,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 4 4 j Φ‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg
          (fun j _ => norm_nonneg _)
      _ ≤ A ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hΦsum 2
  have hWsum :
      ∑ j ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 4 j W‖ ≤ B := by
    simpa only [B, NW, Nat.reduceAdd] using hinW W
  have hWsq :
      (∑ j ∈ Finset.range 2,
        ‖CovariantGradient.iteratedCovGrad (I := I) g 0 4 j W‖ ^ 2) ≤ B ^ 2 := by
    calc
      _ ≤ (∑ j ∈ Finset.range 2,
          ‖CovariantGradient.iteratedCovGrad (I := I) g 0 4 j W‖) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg
          (fun j _ => norm_nonneg _)
      _ ≤ B ^ 2 := pow_le_pow_left₀
        (Finset.sum_nonneg (fun j _ => norm_nonneg _)) hWsum 2
  have hprod := hmul Φ W A B hA hB hΦsq hWsq
  have hYsq :
      ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 4)‖ ^ 2 =
        ‖Y‖ ^ 2 +
          ‖CovariantGradient.covGrad (I := I) (M := M) g 0 4 Y‖ ^ 2 := by
    rw [SmoothCcTensorH1.norm_sq_eq_inner_self (I := I) (M := M),
      tensorH1Inner_def,
      ← H1Compl.norm_sq_eq_inner_self (I := I) (M := M) Y,
      ← tensorL2Inner_covGrad_eq_integral_tensorCovDerivPointwiseInner
        (I := I) (M := M) g 0 4 Y Y,
      ← H1Compl.norm_sq_eq_inner_self (I := I) (M := M)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 4 Y)]
  have hY0 :
      ‖Y‖ ≤ ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 4)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hYsq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hY1 :
      ‖CovariantGradient.covGrad (I := I) (M := M) g 0 4 Y‖ ≤
        ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 4)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hYsq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have houtY :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 ((1 : ℕ) : ℝ) Y‖ ≤
        Cout * (‖Y‖ +
          ‖CovariantGradient.covGrad (I := I) (M := M) g 0 4 Y‖) := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ,
      Nat.zero_add] using hout Y
  change
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 ((1 : ℕ) : ℝ) Y‖ ≤
      (C * NT) * NW
  calc
    _ ≤ Cout * (‖Y‖ +
        ‖CovariantGradient.covGrad (I := I) (M := M) g 0 4 Y‖) := houtY
    _ ≤ Cout * (2 * ‖(⟨Y⟩ : SmoothCcTensorH1 g 0 4)‖) := by
      apply mul_le_mul_of_nonneg_left _ hCout
      rw [two_mul]
      exact add_le_add hY0 hY1
    _ ≤ Cout * (2 * (Cmul * A * B)) := by
      gcongr
      convert hprod using 1
      rfl
    _ = (C * NT) * NW := by
      dsimp only [C, A, B]
      ring

noncomputable def perturbCcLin1
    (g : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 0 2 →ₗ[ℝ]
      rank4End1 (I := I) (M := M) g where
  toFun := fun T =>
    appHs (I := I) (M := M) g 4 4 1
      (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g T)
  map_add' := fun T U => by
    apply ContinuousLinearMap.ext
    intro V
    rw [MetricPerturbation.metricPerturbationCoefficientH2_add, appHs_add, add_apply]
  map_smul' := fun a T => by
    apply ContinuousLinearMap.ext
    intro V
    simpa only [RingHom.id_apply, smul_apply,
      MetricPerturbation.metricPerturbationCoefficientH2_smul] using
      appHs_smul (I := I) (M := M) g 4 4 1 a
        (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g T) V

noncomputable def perturbH1
    (g : SmoothRiemannianMetric I M) :
    metricH2 (I := I) (M := M) g →L[ℝ]
      rank4End1 (I := I) (M := M) g :=
  LinearMap.extendOfNorm (σ₁₂ := RingHom.id ℝ)
    (perturbCcLin1 (I := I) (M := M) g)
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ))

private theorem perturbH1_core
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) :
    perturbH1 (I := I) (M := M) g
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) T) =
      appHs (I := I) (M := M) g 4 4 1
        (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g T) := by
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  change
    ((perturbCcLin1 (I := I) (M := M) g).extendOfNorm
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)))
        ((ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) T) =
      perturbCcLin1 (I := I) (M := M) g T
  apply LinearMap.extendOfNorm_eq hdense
  obtain ⟨C, _, hC⟩ := pcoeff1_bound (I := I) (M := M) hDim g
  exact ⟨C, hC⟩

private theorem perturbH1_norm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ T : metricH2 (I := I) (M := M) g,
        ‖perturbH1 (I := I) (M := M) g T‖ ≤ C * ‖T‖ := by
  obtain ⟨C, hC, hbound⟩ :=
    pcoeff1_bound (I := I) (M := M) hDim g
  refine ⟨C, hC, fun T => ?_⟩
  have hdense : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hop : ‖perturbH1 (I := I) (M := M) g‖ ≤ C := by
    unfold perturbH1
    apply LinearMap.opNorm_extendOfNorm_le hdense hC
    exact hbound
  exact (perturbH1 (I := I) (M := M) g).le_opNorm T |>.trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))

noncomputable def invPerturbH1
    (g : SmoothRiemannianMetric I M)
    (T : metricH2 (I := I) (M := M) g) :
    rank4End1 (I := I) (M := M) g :=
  Ring.inverse (1 + perturbH1 (I := I) (M := M) g T) - 1

private theorem invPerturbH1_norm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ T : metricH2 (I := I) (M := M) g, ‖T‖ ≤ ρ →
        ‖perturbH1 (I := I) (M := M) g T‖ ≤ (1 : ℝ) / 2 ∧
          ‖invPerturbH1 (I := I) (M := M) g T‖ ≤ C * ‖T‖ := by
  obtain ⟨C₀, hC₀, hpert⟩ :=
    perturbH1_norm (I := I) (M := M) hDim g
  let ρ : ℝ := (2 * (C₀ + 1))⁻¹
  let C : ℝ := 2 * C₀
  have hden : 0 < 2 * (C₀ + 1) := by
    positivity
  have hρ : 0 < ρ := by
    dsimp only [ρ]
    positivity
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T hT
  have hCrho : C₀ * ρ ≤ (1 : ℝ) / 2 := by
    dsimp only [ρ]
    rw [mul_inv_le_iff₀ hden]
    linarith only
  have hsmall :
      ‖perturbH1 (I := I) (M := M) g T‖ ≤ (1 : ℝ) / 2 := by
    calc
      _ ≤ C₀ * ‖T‖ := hpert T
      _ ≤ C₀ * ρ := mul_le_mul_of_nonneg_left hT hC₀
      _ ≤ _ := hCrho
  refine ⟨hsmall, ?_⟩
  calc
    ‖invPerturbH1 (I := I) (M := M) g T‖ ≤
        2 * ‖perturbH1 (I := I) (M := M) g T‖ := by
      have hnorm1 :
          ‖(1 : rank4End1 (I := I) (M := M) g)‖ ≤ 1 := by
        change ‖ContinuousLinearMap.id ℝ
          (rank4H1 (I := I) (M := M) g)‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
      exact Analysis.Calculus.norm_inverse_one_add_sub_one_le
        (perturbH1 (I := I) (M := M) g T) hnorm1 hsmall
    _ ≤ 2 * (C₀ * ‖T‖) :=
      mul_le_mul_of_nonneg_left (hpert T) (by norm_num)
    _ = C * ‖T‖ := by
      dsimp only [C]
      ring

noncomputable def lowRegularityPrincipalOperatorH1
    (g : SmoothRiemannianMetric I M)
    (T : metricH2 (I := I) (M := M) g) :
    metricThirdOrderSobolev (I := I) (M := M) g →L[ℝ]
      rank2H1 (I := I) (M := M) g :=
  (cometricDoubleTraceH1 (I := I) (M := M) g).comp
    ((invPerturbH1 (I := I) (M := M) g T).comp
      (secondCovariantDerivativeH3ToH1 (I := I) (M := M) g))

private theorem principalLo_norm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ T : metricH2 (I := I) (M := M) g, ‖T‖ ≤ ρ →
        ‖lowRegularityPrincipalOperatorH1 (I := I) (M := M) g T‖ ≤ C * ‖T‖ := by
  obtain ⟨ρ, Cinv, hρ, hCinv, hinv⟩ :=
    invPerturbH1_norm (I := I) (M := M) hDim g
  let A := cometricDoubleTraceH1 (I := I) (M := M) g
  let D := secondCovariantDerivativeH3ToH1 (I := I) (M := M) g
  let C : ℝ := ‖A‖ * Cinv * ‖D‖
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro T hT
  have hInv := (hinv T hT).2
  calc
    ‖lowRegularityPrincipalOperatorH1 (I := I) (M := M) g T‖ ≤
        ‖A‖ * ‖(invPerturbH1 (I := I) (M := M) g T).comp D‖ := by
      simpa only [lowRegularityPrincipalOperatorH1, A, D] using
        (A.opNorm_comp_le
          ((invPerturbH1 (I := I) (M := M) g T).comp D))
    _ ≤ ‖A‖ * (‖invPerturbH1 (I := I) (M := M) g T‖ * ‖D‖) :=
      mul_le_mul_of_nonneg_left
        ((invPerturbH1 (I := I) (M := M) g T).opNorm_comp_le D)
        (norm_nonneg A)
    _ ≤ ‖A‖ * ((Cinv * ‖T‖) * ‖D‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hInv (norm_nonneg D))
        (norm_nonneg A)
    _ = C * ‖T‖ := by
      dsimp only [C]
      ring

theorem lowRegularityPrincipalOperatorH1_continuousOn
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ContinuousOn (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g)
        {T : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (2 : ℝ) | ‖T‖ ≤ ρ} := by
  obtain ⟨ρ, C, hρ, hC, hinv⟩ :=
    invPerturbH1_norm (I := I) (M := M) hDim g
  refine ⟨ρ, hρ, ?_⟩
  have hsand : Continuous fun B : rank4End1 (I := I) (M := M) g =>
      (cometricDoubleTraceH1 (I := I) (M := M) g).comp
        (B.comp (secondCovariantDerivativeH3ToH1 (I := I) (M := M) g)) := by
    have hin : Continuous fun B : rank4End1 (I := I) (M := M) g =>
        B.comp (secondCovariantDerivativeH3ToH1 (I := I) (M := M) g) :=
      (ContinuousLinearMap.compL ℝ
        (metricThirdOrderSobolev (I := I) (M := M) g)
        (rank4H1 (I := I) (M := M) g)
        (rank4H1 (I := I) (M := M) g)).continuous₂.comp
          (continuous_id.prodMk continuous_const)
    exact (ContinuousLinearMap.compL ℝ
      (metricThirdOrderSobolev (I := I) (M := M) g)
      (rank4H1 (I := I) (M := M) g)
      (rank2H1 (I := I) (M := M) g)).continuous₂.comp
        (continuous_const.prodMk hin)
  intro T hT
  have hhalf : ‖perturbH1 (I := I) (M := M) g T‖ ≤ (1 : ℝ) / 2 :=
    (hinv T hT).1
  have hlt : ‖-perturbH1 (I := I) (M := M) g T‖ < 1 := by
    rw [norm_neg]
    exact hhalf.trans_lt (by norm_num)
  have hbase : ContinuousAt
      (fun S : metricH2 (I := I) (M := M) g =>
        (1 : rank4End1 (I := I) (M := M) g) +
          perturbH1 (I := I) (M := M) g S) T :=
    (continuous_const.add
      (perturbH1 (I := I) (M := M) g).continuous).continuousAt
  have hring := NormedRing.inverse_continuousAt
    (Units.oneSub (-perturbH1 (I := I) (M := M) g T) hlt)
  rw [Units.val_oneSub, sub_neg_eq_add] at hring
  have hstep : ContinuousAt
      (fun S : metricH2 (I := I) (M := M) g =>
        invPerturbH1 (I := I) (M := M) g S) T := by
    refine ContinuousAt.sub ?_ continuousAt_const
    exact ContinuousAt.comp
      (f := fun S : metricH2 (I := I) (M := M) g =>
        (1 : rank4End1 (I := I) (M := M) g) +
          perturbH1 (I := I) (M := M) g S) hring hbase
  exact (ContinuousAt.comp
    (f := fun S : metricH2 (I := I) (M := M) g =>
      invPerturbH1 (I := I) (M := M) g S)
    hsand.continuousAt hstep).continuousWithinAt

private noncomputable def inc43
    (g : SmoothRiemannianMetric I M) :
    rank2H4 (I := I) (M := M) g →L[ℝ]
      metricThirdOrderSobolev (I := I) (M := M) g :=
  Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2) (by norm_num : (3 : ℝ) ≤ (4 : ℝ))

private noncomputable def inc21
    (g : SmoothRiemannianMetric I M) :
    metricH2 (I := I) (M := M) g →L[ℝ]
      rank2H1 (I := I) (M := M) g :=
  Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 2)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ))

private noncomputable def inc421
    (g : SmoothRiemannianMetric I M) :
    rank4H2 (I := I) (M := M) g →L[ℝ]
      rank4H1 (I := I) (M := M) g :=
  Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
    (r := 0) (s := 4)
      (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ))

private theorem hessian_comm
    (g : SmoothRiemannianMetric I M) :
    (inc421 (I := I) (M := M) g).comp
        (secondCovariantDerivativeH4ToH2 (I := I) (M := M) g) =
      (secondCovariantDerivativeH3ToH1 (I := I) (M := M) g).comp
        (inc43 (I := I) (M := M) g) := by
  apply ContinuousLinearMap.ext
  intro U
  let ι := ccToHsLin (I := I) (M := M) g 2 (4 : ℝ)
  have hdense : DenseRange ι :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hfun := hdense.equalizer
    ((inc421 (I := I) (M := M) g).comp
      (secondCovariantDerivativeH4ToH2 (I := I) (M := M) g)).continuous
    ((secondCovariantDerivativeH3ToH1 (I := I) (M := M) g).comp
      (inc43 (I := I) (M := M) g)).continuous (by
        funext W
        simp only [Function.comp_apply, ι, ccToHsLin_apply, inc421, inc43,
          ContinuousLinearMap.comp_apply]
        rw [secondCovariantDerivativeH4ToH2_apply_ccTensorToHs (I := I) (M := M) g W,
          incl_core (I := I) (M := M) g
            (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ)),
          incl_core (I := I) (M := M) g
            (by norm_num : (3 : ℝ) ≤ (4 : ℝ)),
          hessianH1_core (I := I) (M := M) g W])
  exact congrFun hfun U

private theorem trace_comm
    (g : SmoothRiemannianMetric I M) :
    (inc21 (I := I) (M := M) g).comp
        (cometricDoubleTraceH2 (I := I) (M := M) g) =
      (cometricDoubleTraceH1 (I := I) (M := M) g).comp
        (inc421 (I := I) (M := M) g) := by
  apply ContinuousLinearMap.ext
  intro V
  let ι := ccToHsLin (I := I) (M := M) g 4 (2 : ℝ)
  have hdense : DenseRange ι :=
    ccToHsLin_dense (I := I) (M := M) g 4 (by positivity)
  have hfun := hdense.equalizer
    ((inc21 (I := I) (M := M) g).comp
      (cometricDoubleTraceH2 (I := I) (M := M) g)).continuous
    ((cometricDoubleTraceH1 (I := I) (M := M) g).comp
      (inc421 (I := I) (M := M) g)).continuous (by
        funext W
        simp only [Function.comp_apply, ι, ccToHsLin_apply, inc21, inc421,
          ContinuousLinearMap.comp_apply]
        rw [cometricDoubleTraceH2_apply_ccTensorToHs (I := I) (M := M) g W,
          incl_core (I := I) (M := M) g
            (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ)),
          incl_core (I := I) (M := M) g
            (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ)),
          traceH1_core (I := I) (M := M) g W])
  exact congrFun hfun V

private theorem perturb_comm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (T : metricH2 (I := I) (M := M) g) :
    (inc421 (I := I) (M := M) g).comp
        (MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g T) =
      (perturbH1 (I := I) (M := M) g T).comp
        (inc421 (I := I) (M := M) g) := by
  let J := inc421 (I := I) (M := M) g
  let L :
      metricH2 (I := I) (M := M) g →L[ℝ]
        (rank4H2 (I := I) (M := M) g →L[ℝ]
          rank4H1 (I := I) (M := M) g) :=
    ((ContinuousLinearMap.compL ℝ
      (rank4H2 (I := I) (M := M) g)
      (rank4H2 (I := I) (M := M) g)
      (rank4H1 (I := I) (M := M) g)) J).comp
        (MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g)
  let R :
      metricH2 (I := I) (M := M) g →L[ℝ]
        (rank4H2 (I := I) (M := M) g →L[ℝ]
          rank4H1 (I := I) (M := M) g) :=
    ((ContinuousLinearMap.compL ℝ
      (rank4H2 (I := I) (M := M) g)
      (rank4H1 (I := I) (M := M) g)
      (rank4H1 (I := I) (M := M) g)).flip J).comp
        (perturbH1 (I := I) (M := M) g)
  have hdenseT : DenseRange
      (ccToHsLin (I := I) (M := M) g 2 (2 : ℝ)) :=
    ccToHsLin_dense (I := I) (M := M) g 2 (by positivity)
  have hLR : L = R := by
    apply ContinuousLinearMap.ext
    intro S
    have hfun := hdenseT.equalizer L.continuous R.continuous (by
      funext S₀
      apply ContinuousLinearMap.ext
      intro V
      let ι := ccToHsLin (I := I) (M := M) g 4 (2 : ℝ)
      have hdenseV : DenseRange ι :=
        ccToHsLin_dense (I := I) (M := M) g 4 (by positivity)
      have hV := hdenseV.equalizer
        (L (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S₀)).continuous
        (R (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 2 (2 : ℝ) S₀)).continuous (by
          funext W
          have happ2 :
              appHs (I := I) (M := M) g 4 4 2
                  (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g S₀)
                  (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 (2 : ℝ) W) =
                TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 (2 : ℝ)
                  (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
                    (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g S₀) W) := by
            simpa only [Nat.cast_ofNat] using
              appHs_apply_ccTensorToHs (I := I) (M := M) g 4 4 2
                (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g S₀) W
          simp only [Function.comp_apply, ι, ccToHsLin_apply, L, R, J, inc421,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
            ContinuousLinearMap.flip_apply]
          rw [MetricPerturbation.metricPerturbationOperatorH2_apply_smoothCore (I := I) (M := M) hDim g S₀,
            perturbH1_core (I := I) (M := M) hDim g S₀,
            incl_core (I := I) (M := M) g
              (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ)) W]
          calc
            _ = Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
                (r := 0) (s := 4)
                (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ))
                (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 (2 : ℝ)
                  (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
                    (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g S₀) W)) :=
              congrArg
                (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
                  (r := 0) (s := 4)
                  (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ))) happ2
            _ = TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 4 ((1 : ℕ) : ℝ)
                (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 4
                  (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g S₀) W) :=
              incl_core (I := I) (M := M) g
                (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ)) _
            _ = _ := (appHs_apply_ccTensorToHs (I := I) (M := M) g 4 4 1
              (MetricPerturbation.metricPerturbationCoefficientH2 (I := I) (M := M) g S₀) W).symm)
      exact congrFun hV V)
    exact congrFun hfun S
  have hpoint := congrArg (fun Q => Q T) hLR
  simpa only [L, R, J, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply] using hpoint

private theorem inv_intertwine
    {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X →L[ℝ] Y) (A : X →L[ℝ] X) (B : Y →L[ℝ] Y)
    (hBA : B.comp J = J.comp A)
    (hA : IsUnit A) (hB : IsUnit B) :
    (Ring.inverse B).comp J =
      J.comp (Ring.inverse A) := by
  apply ContinuousLinearMap.ext
  intro x
  have hAinv : A * Ring.inverse A = 1 :=
    Ring.mul_inverse_cancel A hA
  have hBinv : Ring.inverse B * B = 1 :=
    Ring.inverse_mul_cancel B hB
  calc
    Ring.inverse B (J x) =
        Ring.inverse B (J ((A * Ring.inverse A) x)) := by
      rw [hAinv, one_apply_eq_self]
    _ = Ring.inverse B
        (B (J (Ring.inverse A x))) := by
      congr 1
      have hx := congrArg
        (fun Q => Q (Ring.inverse A x)) hBA
      change J (A (Ring.inverse A x)) = B (J (Ring.inverse A x))
      exact hx.symm
    _ = J (Ring.inverse A x) := by
      change (Ring.inverse B * B) (J (Ring.inverse A x)) =
        J (Ring.inverse A x)
      rw [hBinv, one_apply_eq_self]

private theorem inverse_comm
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (T : metricH2 (I := I) (M := M) g)
    (h2 : ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g T‖ < 1)
    (h1 : ‖perturbH1 (I := I) (M := M) g T‖ < 1) :
    (inc421 (I := I) (M := M) g).comp
        (MetricPerturbation.inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T) =
      (invPerturbH1 (I := I) (M := M) g T).comp
        (inc421 (I := I) (M := M) g) := by
  let J := inc421 (I := I) (M := M) g
  let A := 1 + MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g T
  let B := 1 + perturbH1 (I := I) (M := M) g T
  have hA : IsUnit A := by
    have hu := isUnit_one_sub_of_norm_lt_one
      (x := -MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g T) (by
        simpa only [norm_neg] using h2)
    simpa only [A, sub_neg_eq_add] using hu
  have hB : IsUnit B := by
    have hu := isUnit_one_sub_of_norm_lt_one
      (x := -perturbH1 (I := I) (M := M) g T) (by
        simpa only [norm_neg] using h1)
    simpa only [B, sub_neg_eq_add] using hu
  have hfull : B.comp J = J.comp A := by
    apply ContinuousLinearMap.ext
    intro V
    have hp := congrArg (fun Q => Q V)
      (perturb_comm (I := I) (M := M) hDim g T)
    simp only [A, B, J, ContinuousLinearMap.comp_apply,
      add_apply, one_apply_eq_self,
      map_add]
    congr 1
    simpa only [ContinuousLinearMap.comp_apply] using hp.symm
  have hi := inv_intertwine J A B hfull hA hB
  apply ContinuousLinearMap.ext
  intro V
  have hp := congrArg (fun Q => Q V) hi
  simp only [ContinuousLinearMap.comp_apply, A, B, J] at hp
  simp only [MetricPerturbation.inverseMetricPerturbationCorrectionH2, invPerturbH1,
    ContinuousLinearMap.comp_apply, sub_apply,
    one_apply_eq_self, map_sub]
  rw [hp]

private theorem principal_comm_small
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M)
    (T : metricH2 (I := I) (M := M) g)
    (h2 : ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g T‖ < 1)
    (h1 : ‖perturbH1 (I := I) (M := M) g T‖ < 1) :
    (inc21 (I := I) (M := M) g).comp
        (lowRegularityPrincipalOperatorH2 (I := I) (M := M) g T) =
      (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g T).comp
        (inc43 (I := I) (M := M) g) := by
  apply ContinuousLinearMap.ext
  intro U
  let X := secondCovariantDerivativeH4ToH2 (I := I) (M := M) g U
  have htrace := congrArg (fun Q => Q
      (MetricPerturbation.inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T X))
    (trace_comm (I := I) (M := M) g)
  have hinv := congrArg (fun Q => Q X)
    (inverse_comm (I := I) (M := M) hDim g T h2 h1)
  have hhess := congrArg (fun Q => Q U)
    (hessian_comm (I := I) (M := M) g)
  simp only [lowRegularityPrincipalOperatorH2, lowRegularityPrincipalOperatorH1,
    ContinuousLinearMap.comp_apply] at htrace hinv hhess ⊢
  calc
    _ = cometricDoubleTraceH1 (I := I) (M := M) g
        (inc421 (I := I) (M := M) g
          (MetricPerturbation.inverseMetricPerturbationCorrectionH2 (I := I) (M := M) g T X)) := htrace
    _ = cometricDoubleTraceH1 (I := I) (M := M) g
        (invPerturbH1 (I := I) (M := M) g T
          (inc421 (I := I) (M := M) g X)) := by rw [hinv]
    _ = cometricDoubleTraceH1 (I := I) (M := M) g
        (invPerturbH1 (I := I) (M := M) g T
          (secondCovariantDerivativeH3ToH1 (I := I) (M := M) g
            (inc43 (I := I) (M := M) g U))) := by rw [hhess]

theorem lowRegularityPrincipalOperators_commute
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ T : metricH2 (I := I) (M := M) g, ‖T‖ ≤ ρ →
        (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
          (r := 0) (s := 2)
          (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ))).comp
            (lowRegularityPrincipalOperatorH2 (I := I) (M := M) g T) =
          (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g T).comp
            (Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g)
              (r := 0) (s := 2)
              (by norm_num : (3 : ℝ) ≤ (4 : ℝ))) := by
  obtain ⟨ρ₂, C₂, hρ₂, _, hhigh⟩ :=
    MetricPerturbation.exists_inverseMetricPerturbationCorrectionH2_norm_bound (I := I) (M := M) hDim g
  obtain ⟨ρ₁, C₁, hρ₁, _, hlow⟩ :=
    invPerturbH1_norm (I := I) (M := M) hDim g
  let ρ := min ρ₂ ρ₁
  have hρ : 0 < ρ := by
    exact lt_min hρ₂ hρ₁
  refine ⟨ρ, hρ, ?_⟩
  intro T hT
  have hT₂ : ‖T‖ ≤ ρ₂ :=
    hT.trans (min_le_left _ _)
  have hT₁ : ‖T‖ ≤ ρ₁ :=
    hT.trans (min_le_right _ _)
  have h2 : ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g T‖ < 1 :=
    (hhigh T hT₂).1.trans_lt (by norm_num)
  have h1 : ‖perturbH1 (I := I) (M := M) g T‖ < 1 :=
    (hlow T hT₁).1.trans_lt (by norm_num)
  change (inc21 (I := I) (M := M) g).comp
      (lowRegularityPrincipalOperatorH2 (I := I) (M := M) g T) =
    (lowRegularityPrincipalOperatorH1 (I := I) (M := M) g T).comp
      (inc43 (I := I) (M := M) g)
  exact principal_comm_small (I := I) (M := M) hDim g T h2 h1

theorem lowRegularityPrincipalOperators_pairing_bound
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) :
    ∃ ρ C₄₂ C₃₁ : ℝ,
      0 < ρ ∧ 0 ≤ C₄₂ ∧ 0 ≤ C₃₁ ∧
      ∀ T : metricH2 (I := I) (M := M) g, ‖T‖ ≤ ρ →
        ‖lowRegularityPrincipalOperatorH2 (I := I) (M := M) g T‖ ≤ C₄₂ * ‖T‖ ∧
          ‖lowRegularityPrincipalOperatorH1 (I := I) (M := M) g T‖ ≤ C₃₁ * ‖T‖ := by
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, hhigh⟩ :=
    lowRegularityPrincipalOperatorH2_norm_bound (I := I) (M := M) hDim g
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, hlow⟩ :=
    principalLo_norm (I := I) (M := M) hDim g
  let ρ := min ρ₂ ρ₁
  refine ⟨ρ, C₂, C₁, lt_min hρ₂ hρ₁, hC₂, hC₁, ?_⟩
  intro T hT
  exact ⟨hhigh T (hT.trans (min_le_left _ _)),
    hlow T (hT.trans (min_le_right _ _))⟩

theorem lowRegularityPrincipalOperatorH1_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3)
    (g₀ : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (g₁ : SmoothRiemannianMetric I M)
        (T : SmoothCcTensor g₀ 0 2),
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T‖ ≤ ρ →
        (∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w =
            g₀.inner y v w +
              ccTensorBilinSymm (I := I) g₀ T y v w) →
        ∀ U : SmoothCcTensor g₀ 0 2,
          lowRegularityPrincipalOperatorH1 (I := I) (M := M) g₀
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T)
              (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U) =
            TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2
              ((1 : ℕ) : ℝ)
              (PrincipalCometric.deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ U) := by
  obtain ⟨ρc, hρc, hcomm⟩ :=
    lowRegularityPrincipalOperators_commute (I := I) (M := M) hDim g₀
  obtain ⟨ρh, _, hρh, _, hhigh⟩ :=
    MetricPerturbation.exists_inverseMetricPerturbationCorrectionH2_norm_bound (I := I) (M := M) hDim g₀
  let ρ := min ρc ρh
  refine ⟨ρ, lt_min hρc hρh, ?_⟩
  intro g₁ T hT htie U
  let Ts :=
    TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ) T
  have hTc : ‖Ts‖ ≤ ρc :=
    hT.trans (min_le_left _ _)
  have hTh : ‖Ts‖ ≤ ρh :=
    hT.trans (min_le_right _ _)
  have hsmall :
      ‖MetricPerturbation.metricPerturbationOperatorH2 (I := I) (M := M) g₀ Ts‖ < 1 :=
    (hhigh Ts hTh).1.trans_lt (by norm_num)
  have hsquare := congrArg
    (fun Q => Q
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U))
    (hcomm Ts hTc)
  have hcore := congrArg
    (fun Q => Q
      (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U))
    (lowRegularityPrincipalOperatorH2_apply_smoothCore (I := I) (M := M)
      hDim g₀ g₁ T htie hsmall)
  have hcore' :
      lowRegularityPrincipalOperatorH2 (I := I) (M := M) g₀ Ts
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U) =
        principalCometricOperatorH2 (I := I) (M := M) g₀ g₁
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U) := by
    simpa only [Ts] using hcore
  have hop :=
    principalCometricOperatorH2_apply_smoothCore (I := I) (M := M) hDim g₀ g₁ U
  simp only [ContinuousLinearMap.comp_apply] at hsquare
  calc
    lowRegularityPrincipalOperatorH1 (I := I) (M := M) g₀ Ts
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (3 : ℝ) U) =
        lowRegularityPrincipalOperatorH1 (I := I) (M := M) g₀ Ts
          (inc43 (I := I) (M := M) g₀
            (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U)) := by
      rw [inc43, incl_core (I := I) (M := M) g₀
        (by norm_num : (3 : ℝ) ≤ (4 : ℝ))]
    _ = inc21 (I := I) (M := M) g₀
        (lowRegularityPrincipalOperatorH2 (I := I) (M := M) g₀ Ts
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U)) := by
      exact hsquare.symm
    _ = inc21 (I := I) (M := M) g₀
        (principalCometricOperatorH2 (I := I) (M := M) g₀ g₁
          (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (4 : ℝ) U)) := by
      rw [hcore']
    _ = inc21 (I := I) (M := M) g₀
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2 (2 : ℝ)
          (PrincipalCometric.deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ U)) := by
      rw [hop]
    _ = TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g₀ 2
        ((1 : ℕ) : ℝ)
        (PrincipalCometric.deTurckPrincipalCometricTerm (I := I) (M := M) g₀ g₁ U) := by
      rw [inc21, incl_core (I := I) (M := M) g₀
        (by norm_num : ((1 : ℕ) : ℝ) ≤ (2 : ℝ))]

end DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Pairing

end

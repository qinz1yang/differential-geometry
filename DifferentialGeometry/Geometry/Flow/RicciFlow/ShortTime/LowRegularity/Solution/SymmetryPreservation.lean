module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Time.LowOrderOperators
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Invariance

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Solution

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M)

omit [BoundarylessManifold I M] in
private lemma l2_ext_coeff {U V : Analysis.Integration.L2.Hilbert.TensorL2 0 2 g}
    (h : ∀ k, Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g) U k =
      Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g) V k) :
    U = V := by
  apply (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
    (hCompact (I := I) (M := M) g)).repr.injective
  ext k
  exact h k

omit [BoundarylessManifold I M] in
private lemma eigenbasis_toL2
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
        (hCompact (I := I) (M := M) g) i =
      SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i) := by
  rw [Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma_apply (I := I) (M := M)
      (hCompact (I := I) (M := M) g) i,
    SmoothCcTensor.toL2_apply (eigenSmooth (I := I) (M := M) g i)]
  exact (Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.eigenvectorSmooth_toL2 (I := I) (M := M) g 0 2 i).symm

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma toL2_ccTensor02Symm (X : SmoothCcTensor g 0 2) :
    SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g X) =
      (1 / 2 : ℝ) • (SmoothCcTensor.toL2 X +
        SmoothCcTensor.toL2
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) X)) := by
  simp only [Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm, Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm]
  rw [map_smul, map_add]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma inner_toL2_swap (A B : SmoothCcTensor g 0 2) :
    ⟪SmoothCcTensor.toL2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) A),
      SmoothCcTensor.toL2 B⟫_ℝ =
    ⟪SmoothCcTensor.toL2 A,
      SmoothCcTensor.toL2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) B)⟫_ℝ := by
  rw [SmoothCcTensor.inner_toL2, SmoothCcTensor.inner_toL2]
  exact inner_domDomCongrSection_swap (I := I) (M := M) g A B

private lemma coeff_toL2_swap (X : SmoothCcTensor g 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1) X)) i =
      ⟪SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
          (eigenSmooth (I := I) (M := M) g i)),
        SmoothCcTensor.toL2 X⟫_ℝ := by
  rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner, eigenbasis_toL2 (I := I) (M := M) g i]
  exact (inner_toL2_swap (I := I) (M := M) g
    (eigenSmooth (I := I) (M := M) g i) X).symm

def eigenBlock (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
  Finset.map ⟨Sigma.mk i.1, sigma_mk_injective⟩ Finset.univ

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem mem_eigenBlock
    {i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2} :
    j ∈ eigenBlock (I := I) (M := M) g i ↔ j.1 = i.1 := by
  classical
  simp only [eigenBlock, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨c, rfl⟩
    rfl
  · intro hj
    obtain ⟨μ, c⟩ := j
    have hμ : μ = i.1 := hj
    subst hμ
    exact ⟨c, rfl⟩

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lambda_of_mem_eigenBlock
    {i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2}
    (hj : j ∈ eigenBlock (I := I) (M := M) g i) :
    TensorEigenIdx.lambda (I := I) (M := M) j =
      TensorEigenIdx.lambda (I := I) (M := M) i :=
  congrArg (fun μ : Tensor.Spectrum.TensorNonzeroResolventEigenvalue (I := I) (M := M) g 0 2 =>
    Scalar.Spectrum.laplacianEigenvalueOf μ.val) ((mem_eigenBlock (I := I) (M := M) g).mp hj)

def symmMat (i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
    (I := I) (M := M) g 0 2) : ℝ :=
  Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
    (SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
      (eigenSmooth (I := I) (M := M) g i))) j

theorem symmMat_eq_zero
    {i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2}
    (hij : j.1 ≠ i.1) : symmMat (I := I) (M := M) g i j = 0 := by
  have hne : j ≠ i := fun h => hij (by rw [h])
  have hdiag : Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
      (SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i)) j = 0 := by
    rw [SmoothCcTensor.toL2_apply,
      tensorL2Coeff_ofCompact_eigenSmooth (I := I) (M := M) g j i, ite_eq_right hne]
  have hswap := tensorL2Coeff_toL2_swap_eigenSmooth_eq_zero_of_fst_ne
    (I := I) (M := M) g i j (fun h => hij h.symm)
  rw [symmMat, toL2_ccTensor02Symm (I := I) (M := M) g, Tensor.SobolevScale.tensorL2Coeff_smul,
    Tensor.SobolevScale.tensorL2Coeff_add, hdiag, hswap]
  ring

omit [BoundarylessManifold I M] in
open scoped Classical in
private lemma coeff_block_sum
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2)
    (c : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ)
    (k : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (∑ j ∈ eigenBlock (I := I) (M := M) g i, c j •
          Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (hCompact (I := I) (M := M) g) j) k =
      (if k ∈ eigenBlock (I := I) (M := M) g i then c k else 0) := by
  classical
  rw [Tensor.SobolevScale.tensorL2Coeff_eq_inner, inner_sum]
  have h_term : ∀ j ∈ eigenBlock (I := I) (M := M) g i,
      ⟪Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
          (hCompact (I := I) (M := M) g) k,
        c j • Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
          (hCompact (I := I) (M := M) g) j⟫_ℝ =
      (if k = j then c j else 0) := by
    intro j _
    rw [inner_smul_right]
    have horth := (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
      (hCompact (I := I) (M := M) g)).orthonormal
    rw [orthonormal_iff_ite] at horth
    rw [horth k j]
    by_cases h : k = j <;> simp [h]
  rw [Finset.sum_congr rfl h_term]
  by_cases hkS : k ∈ eigenBlock (I := I) (M := M) g i
  · rw [Finset.sum_eq_single k]
    · simp [hkS]
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm)]
    · intro h
      exact absurd hkS h
  · rw [ite_eq_right hkS, Finset.sum_eq_zero]
    intro j hj
    rw [ite_eq_right (fun h => hkS (by rw [h]; exact hj))]

theorem toL2_ccTensor02Symm_eigen_eq_sum
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
        (eigenSmooth (I := I) (M := M) g i)) =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M)
            (hCompact (I := I) (M := M) g) j := by
  classical
  refine l2_ext_coeff (I := I) (M := M) g (fun k => ?_)
  rw [coeff_block_sum (I := I) (M := M) g i
    (fun j => symmMat (I := I) (M := M) g i j) k]
  by_cases hk : k ∈ eigenBlock (I := I) (M := M) g i
  · rw [ite_eq_left hk]
    rfl
  · rw [ite_eq_right hk]
    exact symmMat_eq_zero (I := I) (M := M) g
      (fun h => hk ((mem_eigenBlock (I := I) (M := M) g).mpr h))

theorem ccTensor02Symm_toL2_coeff (X : SmoothCcTensor g 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
        (SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g X)) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j *
          Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
            (SmoothCcTensor.toL2 X) j := by
  classical
  have hL : Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) (hCompact (I := I) (M := M) g)
      (SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g X)) i =
      (1 / 2 : ℝ) *
        (⟪SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i),
            SmoothCcTensor.toL2 X⟫_ℝ +
          ⟪SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1) (eigenSmooth (I := I) (M := M) g i)),
            SmoothCcTensor.toL2 X⟫_ℝ) := by
    rw [toL2_ccTensor02Symm (I := I) (M := M) g X, Tensor.SobolevScale.tensorL2Coeff_smul, Tensor.SobolevScale.tensorL2Coeff_add,
      coeff_toL2_swap (I := I) (M := M) g X i, Tensor.SobolevScale.tensorL2Coeff_eq_inner,
      eigenbasis_toL2 (I := I) (M := M) g i]
  have hR : ⟪SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g
          (eigenSmooth (I := I) (M := M) g i)),
        SmoothCcTensor.toL2 X⟫_ℝ =
      (1 / 2 : ℝ) *
        (⟪SmoothCcTensor.toL2 (eigenSmooth (I := I) (M := M) g i),
            SmoothCcTensor.toL2 X⟫_ℝ +
          ⟪SmoothCcTensor.toL2 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
              (Equiv.swap (0 : Fin 2) 1) (eigenSmooth (I := I) (M := M) g i)),
            SmoothCcTensor.toL2 X⟫_ℝ) := by
    rw [toL2_ccTensor02Symm (I := I) (M := M) g (eigenSmooth (I := I) (M := M) g i),
      real_inner_smul_left, inner_add_left]
  rw [hL, ← hR, toL2_ccTensor02Symm_eigen_eq_sum (I := I) (M := M) g i, sum_inner]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [real_inner_smul_left, ← Tensor.SobolevScale.tensorL2Coeff_eq_inner]

theorem symmHs_coeff {σ : ℝ} (hσ : 0 ≤ σ)
    (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    (LowRegularity.Time.symmHs (I := I) (M := M) g hσ u).coeff i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j * u.coeff j := by
  classical
  have hdense : DenseRange (ccToHsLin (I := I) (M := M) g 2 σ) :=
    ccToHsLin_dense (I := I) (M := M) g 2 hσ
  refine hdense.induction_on u (isClosed_eq ?_ ?_) ?_
  · exact (tensorHsCoeffL (I := I) (M := M) (a := σ) i).continuous.comp
      (LowRegularity.Time.symmHs (I := I) (M := M) g hσ).continuous
  · refine continuous_finsetSum _ (fun j _ => ?_)
    exact (tensorHsCoeffL (I := I) (M := M) (a := σ) j).continuous.const_mul _
  · intro X
    rw [LowRegularity.Time.symmHs_apply_ccToHsLin (I := I) (M := M) g hσ X]
    simp only [ccToHsLin_apply, TensorHilbert.CovariantJet.ccTensorToHs_coeff]
    exact ccTensor02Symm_toL2_coeff (I := I) (M := M) g X i

theorem isClosed_symmFixed {σ : ℝ} (hσ : 0 ≤ σ) :
    IsClosed {u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ |
      LowRegularity.Time.symmHs (I := I) (M := M) g hσ u = u} :=
  isClosed_eq (LowRegularity.Time.symmHs (I := I) (M := M) g hσ).continuous continuous_id

theorem symmHs_smoothCc_eq_self {σ : ℝ} (hσ : 0 ≤ σ) (X : SmoothCcTensor g 0 2)
    (hX : Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g X = X) :
    LowRegularity.Time.symmHs (I := I) (M := M) g hσ
        (smoothCcToTensorHs (I := I) (M := M) g σ X) =
      smoothCcToTensorHs (I := I) (M := M) g σ X := by
  have hEq : smoothCcToTensorHs (I := I) (M := M) g σ X =
      ccToHsLin (I := I) (M := M) g 2 σ X := by
    apply Tensor.SobolevScale.TensorHs.ext
    funext i
    rfl
  rw [hEq, LowRegularity.Time.symmHs_apply_ccToHsLin (I := I) (M := M) g hσ X, hX]

def symmTimeL2 {σ : ℝ} (hσ : 0 ≤ σ) (T : ℝ) :
    timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T →L[ℝ]
      timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T :=
  (LowRegularity.Time.symmHs (I := I) (M := M) g hσ).compLpL 2 (timeMeasure T)

theorem symmTimeL2_coeFn {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T) :
    symmTimeL2 (I := I) (M := M) g hσ T F =ᵐ[timeMeasure T]
      fun t => LowRegularity.Time.symmHs (I := I) (M := M) g hσ (F t) :=
  (LowRegularity.Time.symmHs (I := I) (M := M) g hσ).coeFn_compLpL (p := 2) (μ := timeMeasure T) F

theorem symmTimeL2_eq_self_iff {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T) :
    symmTimeL2 (I := I) (M := M) g hσ T F = F ↔
      ∀ᵐ t ∂timeMeasure T, LowRegularity.Time.symmHs (I := I) (M := M) g hσ (F t) = F t := by
  constructor
  · intro h
    filter_upwards [symmTimeL2_coeFn (I := I) (M := M) g hσ F] with t ht
    rw [← ht, h]
  · intro h
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [symmTimeL2_coeFn (I := I) (M := M) g hσ F, h] with t ht hh
    rw [ht, hh]

theorem timeModeCoeff_symmTimeL2 {σ T : ℝ} (hσ : 0 ≤ σ)
    (F : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    timeModeCoeff (I := I) (M := M)
        (symmTimeL2 (I := I) (M := M) g hσ T F) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          timeModeCoeff (I := I) (M := M) F j := by
  let S : ∀ σ : ℝ, 0 ≤ σ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ := fun σ hσ =>
    LowRegularity.Time.symmHs (I := I) (M := M) g (σ := σ) hσ
  let block : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
    eigenBlock (I := I) (M := M) g
  let A : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    symmMat (I := I) (M := M) g
  have hblock : ∀ i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i j hj => lambda_of_mem_eigenBlock (I := I) (M := M) g hj
  have hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j :=
    fun σ hσ u i => symmHs_coeff (I := I) (M := M) g hσ u i
  simpa only [symmTimeL2, timeL2Map] using
    timeModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hS hσ F i

theorem symmHs_homModeCoeff {a T : ℝ} (h2 : (0 : ℝ) ≤ a + 2)
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    homModeCoeff (I := I) (M := M) (a := a) (T := T)
        (LowRegularity.Time.symmHs (I := I) (M := M) g h2 u₀) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ j := by
  let S : ∀ σ : ℝ, 0 ≤ σ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ := fun σ hσ =>
    LowRegularity.Time.symmHs (I := I) (M := M) g (σ := σ) hσ
  let block : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
    eigenBlock (I := I) (M := M) g
  let A : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    symmMat (I := I) (M := M) g
  have hblock : ∀ i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i j hj => lambda_of_mem_eigenBlock (I := I) (M := M) g hj
  have hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j :=
    fun σ hσ u i => symmHs_coeff (I := I) (M := M) g hσ u i
  simpa only using
    homModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS h2 u₀ i
theorem symmHs_solutionModeCoeff {a T : ℝ} (ha : (0 : ℝ) ≤ a) (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 2) :
    solutionModeCoeff (I := I) (M := M) (a := a) hT
        (symmTimeL2 (I := I) (M := M) g ha T f) i =
      ∑ j ∈ eigenBlock (I := I) (M := M) g i,
        symmMat (I := I) (M := M) g i j •
          solutionModeCoeff (I := I) (M := M) (a := a) hT f j := by
  let S : ∀ σ : ℝ, 0 ≤ σ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ := fun σ hσ =>
    LowRegularity.Time.symmHs (I := I) (M := M) g (σ := σ) hσ
  let block : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
    eigenBlock (I := I) (M := M) g
  let A : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    symmMat (I := I) (M := M) g
  have hblock : ∀ i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i j hj => lambda_of_mem_eigenBlock (I := I) (M := M) g hj
  have hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j :=
    fun σ hσ u i => symmHs_coeff (I := I) (M := M) g hσ u i
  simpa only [symmTimeL2, timeL2Map] using
    solutionModeCoeff_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS ha hT f i
theorem symmHs_homField_comm {a T : ℝ} (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 ≤ T)
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) :
    symmTimeL2 (I := I) (M := M) g h2 T
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) =
      maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T
        (LowRegularity.Time.symmHs (I := I) (M := M) g h2 u₀) := by
  let S : ∀ σ : ℝ, 0 ≤ σ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ := fun σ hσ =>
    LowRegularity.Time.symmHs (I := I) (M := M) g (σ := σ) hσ
  let block : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
    eigenBlock (I := I) (M := M) g
  let A : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    symmMat (I := I) (M := M) g
  have hblock : ∀ i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i j hj => lambda_of_mem_eigenBlock (I := I) (M := M) g hj
  have hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j :=
    fun σ hσ u i => symmHs_coeff (I := I) (M := M) g hσ u i
  simpa only [symmTimeL2, timeL2Map] using
    homogeneousSolutionField_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS
      (hCompact (I := I) (M := M) g) h2 hT u₀
theorem symmHs_solutionField_comm {a T : ℝ} (ha : (0 : ℝ) ≤ a)
    (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 ≤ T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    symmTimeL2 (I := I) (M := M) g h2 T
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) =
      maximalRegularitySolutionField (I := I) (M := M) a hT
        (symmTimeL2 (I := I) (M := M) g ha T f) := by
  let S : ∀ σ : ℝ, 0 ≤ σ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ := fun σ hσ =>
    LowRegularity.Time.symmHs (I := I) (M := M) g (σ := σ) hσ
  let block : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
    eigenBlock (I := I) (M := M) g
  let A : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    symmMat (I := I) (M := M) g
  have hblock : ∀ i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i j hj => lambda_of_mem_eigenBlock (I := I) (M := M) g hj
  have hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j :=
    fun σ hσ u i => symmHs_coeff (I := I) (M := M) g hσ u i
  simpa only [symmTimeL2, timeL2Map] using
    solutionField_timeL2Map (I := I) (M := M) (g := g) S block A hblock hS
      (hCompact (I := I) (M := M) g) ha h2 hT f
theorem symmHs_duhamel_comm {a T : ℝ} (ha : (0 : ℝ) ≤ a)
    (h2 : (0 : ℝ) ≤ a + 2) (hT : 0 < T)
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    symmTimeL2 (I := I) (M := M) g h2 T
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (LowRegularity.Time.symmHs (I := I) (M := M) g h2 u₀)
        (symmTimeL2 (I := I) (M := M) g ha T f) := by
  let S : ∀ σ : ℝ, 0 ≤ σ → Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ := fun σ hσ =>
    LowRegularity.Time.symmHs (I := I) (M := M) g (σ := σ) hσ
  let block : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Finset (Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :=
    eigenBlock (I := I) (M := M) g
  let A : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 →
      Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2 → ℝ :=
    symmMat (I := I) (M := M) g
  have hblock : ∀ i j : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2,
      j ∈ block i → TensorEigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i :=
    fun i j hj => lambda_of_mem_eigenBlock (I := I) (M := M) g hj
  have hS : ∀ (σ : ℝ) (hσ : 0 ≤ σ) (u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
      (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2),
      (S σ hσ u).coeff i = ∑ j ∈ block i, A i j * u.coeff j :=
    fun σ hσ u i => symmHs_coeff (I := I) (M := M) g hσ u i
  simpa only [symmTimeL2, timeL2Map] using
    commute_duhamel_of_eigenspace_invariant (I := I) (M := M) (g := g) S block A hblock hS
      (hCompact (I := I) (M := M) g) ha h2 hT u₀ f
theorem duhamel_symm_ae {a T : ℝ} (ha : (0 : ℝ) ≤ a) (h2 : (0 : ℝ) ≤ a + 2)
    (hT : 0 < T)
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    (hu₀ : LowRegularity.Time.symmHs (I := I) (M := M) g h2 u₀ = u₀)
    (hf : ∀ᵐ t ∂timeMeasure T,
      LowRegularity.Time.symmHs (I := I) (M := M) g ha (f t) = f t) :
    ∀ᵐ t ∂timeMeasure T,
      LowRegularity.Time.symmHs (I := I) (M := M) g h2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f t := by
  have hfL : symmTimeL2 (I := I) (M := M) g ha T f = f :=
    (symmTimeL2_eq_self_iff (I := I) (M := M) g ha f).2 hf
  refine (symmTimeL2_eq_self_iff (I := I) (M := M) g h2 _).1 ?_
  rw [symmHs_duhamel_comm (I := I) (M := M) g ha h2 hT u₀ f, hu₀, hfL]

theorem duhamel_solution_symmetric_ae {a T : ℝ} (ha : (0 : ℝ) ≤ a) (h2 : (0 : ℝ) ≤ a + 2)
    (hT : 0 < T)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    (hf : ∀ᵐ t ∂timeMeasure T,
      LowRegularity.Time.symmHs (I := I) (M := M) g ha (f t) = f t) :
    ∀ᵐ t ∂timeMeasure T,
      LowRegularity.Time.symmHs (I := I) (M := M) g h2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) f t) =
        maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) f t :=
  duhamel_symm_ae (I := I) (M := M) g ha h2 hT 0 f (map_zero _) hf

end DifferentialGeometry.RicciFlow.ShortTime.LowRegularity.Solution

end

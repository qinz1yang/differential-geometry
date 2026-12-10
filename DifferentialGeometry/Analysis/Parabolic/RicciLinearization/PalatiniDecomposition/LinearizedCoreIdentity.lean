module

public import DifferentialGeometry.Analysis.Calculus.Manifold.ChartDerivative
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.LieCovariantDerivative
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.BackgroundDifference
import all DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.CovariantDerivativeTerm
import all DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.Tensor0S

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction
open DifferentialGeometry.Geometry.Metric.Contraction
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I y)]
      (x : M) :
    NormedAddCommGroup (DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace r s I y) x

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E


omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (G : SmoothCcTensor g₀ 0 4) (σ : Equiv.Perm (Fin 4)) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2 (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ g₁)
          (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (σ.trans (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) G)))) S =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
          (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S)
          (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ) G := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [OperatorField.Defs.Spectral.operatorFieldApplication_toSection, OperatorField.Defs.Spectral.operatorFieldApplication_toSection]
  apply ContinuousLinearMap.ext
  intro t
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [Sobolev.tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t]
  simp only [map_smul, Tensor0SSpace.toModel_smul, smul_apply,
    smul_eq_mul]
  congr 1
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀ g₁
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
      (σ.trans (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) G) x
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from S.toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) v]
  rw [show ((show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
      (Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁
        (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S)
        (ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g₀ S) σ).toSection x)
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from G.toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) =
    Curvature.curvatureActionMonomialTrace (I := I) (M := M) g₁
      (ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g₀ S) σ x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from G.toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from rfl]
  rw [Curvature.curvatureActionMonomialTrace, Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  refine congrArg₂ (· * ·) rfl ?_
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 4 I x from G.toSection x)
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 G x from rfl]
  refine congrArg _ ?_
  funext i
  rw [Equiv.trans_apply]
  generalize σ i = k
  fin_cases k <;> rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem palatiniLiePairTraceFamily_operatorFieldApplication_eq_familySecondGradient
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (ε : Fin 3 → ℝ) (s : ℝ) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 2 2
        (deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M) g₀ T hδ hδZ q ε s) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
        (deTurckLieCovariantDerivativeDecompositionC2Family (I := I) (M := M) g₀ T hδ hδZ q ε s)
        (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) := by
  rw [deTurckLieCovariantDerivativeDecompositionPairTraceFamily, deTurckLieCovariantDerivativeDecompositionC2Family,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left]
  rw [palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) (q 0),
    palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)
      ((q 0).trans (Equiv.swap (0 : Fin 4) 1)),
    palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) (q 1),
    palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)
      ((q 1).trans (Equiv.swap (0 : Fin 4) 1)),
    palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) (q 2),
    palatiniMonoDecomposition_operatorFieldApplication_eq_pairTrace_operatorFieldApply (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) T (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T)
      ((q 2).trans (Equiv.swap (0 : Fin 4) 1))]

omit [CompactSpace M] [BoundarylessManifold I M]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma linearizedDecompositionMetricPerturbationPath_zero (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ) :
    metricPerturbationPath (I := I) g₀ T 0 hδ hδZ 0 = g₀ := by
  by_cases h : |1 - (0 : ℝ)| * δ + |(0 : ℝ)| * δ < 1
  · refine DifferentialGeometry.SmoothRiemannianMetric.ext_inner (fun b v w => ?_)
    have hmem : (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) := h
    rw [metricPerturbationPath_inner_of_mem (I := I) g₀ T 0 hδ hδZ hmem b v w,
      convexPerturbation_zero]
    have hz : TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2) b v w = 0 := by
      rw [TensorHilbertSobolev.ccTensorBilinSymm_apply, ccTensorBilin_zero, ccTensorBilin_zero]
      ring
    rw [hz, add_zero]
  · rw [metricPerturbationPath, dite_eq_right h]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrKoszulCovec_congr {g g' : SmoothRiemannianMetric I M} (h : g = g')
    (S : SmoothCcTensor g 0 2) (S' : SmoothCcTensor g' 0 2)
    (hs : HEq S S') (x : M) (u ζ : TangentSpace I x) :
    linearizedKoszulCovec (I := I) g S x u ζ = linearizedKoszulCovec (I := I) g' S' x u ζ := by
  subst h
  rw [eq_of_heq hs]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrConnectionDifference_linearization (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) (u ζ : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x u ζ =
      s • DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) x
        (linearizedKoszulCovec (I := I) g₀ T x u ζ) := by
  classical
  have h0_mem : (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt ⟨le_refl (0 : ℝ), zero_le_one⟩
  have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
  have hzero := linearizedDecompositionMetricPerturbationPath_zero (I := I) (M := M) g₀ T hδ hδZ
  have hkey := connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T 0 hδ_lt hδ hδ_lt hδZ
    h0_mem hs_mem x u ζ
  rw [sub_zero] at hkey
  have hvel : HEq (realizedVelocityCc (I := I) g₀ T 0 hδ hδZ 0) T := by
    rw [show realizedVelocityCc (I := I) g₀ T 0 hδ hδZ 0 =
        ccTensorRetagMetric (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ 0)
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - 0)) from rfl]
    rw [sub_zero, DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm_eq_self (I := I) (M := M) g₀ T hTsymm]
    rw [hzero]
    exact HEq.rfl
  have hlkc : linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ 0)
      (realizedVelocityCc (I := I) g₀ T 0 hδ hδZ 0) x u ζ =
      linearizedKoszulCovec (I := I) g₀ T x u ζ :=
    lrKoszulCovec_congr (I := I) (M := M) hzero
      (realizedVelocityCc (I := I) g₀ T 0 hδ hδZ 0) T hvel x u ζ
  rw [hlkc] at hkey
  calc DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x u ζ
      = DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ 0) x u ζ := by rw [hzero]
    _ = s • DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) x
          (linearizedKoszulCovec (I := I) g₀ T x u ζ) := hkey

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrConnectionDifference_inner (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) (u ζ z : TangentSpace I x) :
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x u ζ) z =
      s * linearizedKoszulCovec (I := I) g₀ T x u ζ z := by
  rw [lrConnectionDifference_linearization (I := I) (M := M) g₀ T hδ_lt hδ hδZ hTsymm hs x u ζ,
    map_smul, smul_apply, smul_eq_mul,
    DifferentialGeometry.Geometry.Metric.inner_metricSharp]

def linearizedKoszulTensor (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 3 :=
  (1 / 2 : ℝ) •
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 2)
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)
      + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)
      - Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (1 : Fin 3) 2)
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrKT_unitModel (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (z u ζ : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
          tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x ζ] =
      linearizedKoszulCovec (I := I) g₀ T x u ζ z := by
  rw [linearizedKoszulTensor, Tensor.CovGrad.unitModel_smul, Tensor.CovGrad.unitModel_sub, Tensor.CovGrad.unitModel_add]
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  simp only [ContinuousMultilinearMap.domDomCongr_apply]
  rw [linearizedKoszulCovec_apply]
  have h1 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x ζ] : Fin 3 → E)
      ((Equiv.swap (0 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u,
        tangentSpaceModelContinuousLinearEquiv (I := I) x z] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x ζ] : Fin 3 → E)
      ((finRotate 3) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
        tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
        tangentSpaceModelContinuousLinearEquiv (I := I) x z] := by
    funext i
    fin_cases i <;> rfl
  have h3 : (fun i => (![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
      tangentSpaceModelContinuousLinearEquiv (I := I) x u,
      tangentSpaceModelContinuousLinearEquiv (I := I) x ζ] : Fin 3 → E)
      ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
        tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
        tangentSpaceModelContinuousLinearEquiv (I := I) x u] := by
    funext i
    fin_cases i <;> rfl
  rw [h1, h2, h3]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma lrUnitModel_covGrad_eval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin (n + 1) → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g (n + 1) (CovariantGradient.covGrad (I := I) (M := M) g 0 n W) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
      Tensor0SSpace.toModel
        (show Tensor0SSpace n I x from
          TensorNabla.Tensor0S.tensor0SCovariantDerivative I M n (leviCivitaConnection (I := I) g)
            (fun y : M =>
              (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace n I y from
                W.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (v 0))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (Matrix.vecTail v i)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x = DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x from rfl]
  rw [CovariantGradient.covGrad_toSection_apply_eval (I := I) (M := M) g 0 n W x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))]
  congr 1
  rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g 0 n W x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0))]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [TensorNabla.TensorRS.tensorRSCovariantDerivative_apply (I := I) (M := M) 0 n
    (leviCivitaConnection (I := I) g) W.toSection (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)) x (v 0)]
  rw [show (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g)
      (fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) x (v 0)) = 0 from
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (leviCivitaConnection (I := I) g) x (v 0)]
  rw [map_zero, sub_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma lrCovDerivConnectionDifference_self_zero (g₀ : SmoothRiemannianMetric I M)
    (x : M) (v0 p q : TangentSpace I x) :
    covDerivConnectionDifference (I := I) g₀ g₀
        (smoothExtensionTangent (I := I) x v0)
        (smoothExtensionTangent (I := I) x q)
        (smoothExtensionTangent (I := I) x p) x = 0 := by
  classical
  have hexpand : covDerivConnectionDifference (I := I) g₀ g₀
      (smoothExtensionTangent (I := I) x v0)
      (smoothExtensionTangent (I := I) x q)
      (smoothExtensionTangent (I := I) x p) x =
      (leviCivitaConnection (I := I) g₀).toFun
          (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₀)
            (smoothExtensionTangent (I := I) x q) (smoothExtensionTangent (I := I) x p)) x
          (smoothExtensionTangent (I := I) x v0 x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x (smoothExtensionTangent (I := I) x p x)
            (covApply (leviCivitaConnection (I := I) g₀)
              (smoothExtensionTangent (I := I) x v0)
              (smoothExtensionTangent (I := I) x q) x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ x
            (covApply (leviCivitaConnection (I := I) g₀)
              (smoothExtensionTangent (I := I) x v0)
              (smoothExtensionTangent (I := I) x p) x)
            (smoothExtensionTangent (I := I) x q x) := rfl
  rw [hexpand]
  have hdz : diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) g₀)
      (smoothExtensionTangent (I := I) x q) (smoothExtensionTangent (I := I) x p) =
      (0 : ℝ) • smoothExtensionTangent (I := I) x v0 := by
    funext b
    rw [Pi.smul_apply, zero_smul]
    change DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₀ g₀ b
        (smoothExtensionTangent (I := I) x p b)
        (smoothExtensionTangent (I := I) x q b) = 0
    exact palatiniConnectionDifference_self_apply (I := I) (M := M) g₀ b _ _
  rw [hdz]
  have hσX : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (smoothExtensionTangent (I := I) x v0 b)) x :=
    (ContMDiffSection.mdifferentiable
      (s := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
        (F := E) (V := (TangentSpace I : M → Type _)) x v0).choose)) x
  have hsmul := (leviCivitaConnection (I := I) g₀).isCovariantDerivativeOnUniv.smul_const
    (σ := smoothExtensionTangent (I := I) x v0) (x := x) (0 : ℝ) hσX (Set.mem_univ x)
  rw [hsmul, smul_apply]
  rw [palatiniConnectionDifference_self_apply (I := I) (M := M) g₀ x, palatiniConnectionDifference_self_apply (I := I) (M := M) g₀ x,
    zero_smul]
  simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem lrKernel_inner (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) (v0 v1 p q : TangentSpace I x) :
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x v0 p q) v1 =
      s * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T)) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
            tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q]
        - (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x p q)
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x v1 v0)
        - (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x p v0)
              q) v1
        - (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x p
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x q v0))
            v1 := by
  classical
  by_cases hs0 : s = 0
  · subst hs0
    rw [linearizedDecompositionMetricPerturbationPath_zero (I := I) (M := M) g₀ T hδ hδZ]
    have hker0 : Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) g₀ g₀ x v0 p q = 0 := by
      rw [DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I)
        (M := M) g₀ g₀ g₀ x v0 p q]
      simp only [palatiniConnectionDifference_self_apply (I := I) (M := M) g₀ x, sub_self, add_zero]
    rw [hker0]
    simp only [palatiniConnectionDifference_self_apply (I := I) (M := M) g₀ x, map_zero,
      zero_apply, zero_mul, sub_self]
  · have hs_mem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ) :=
      Icc_subset_metricPerturbationPathDomain hδ_lt hδ_lt hs
    rw [DifferentialGeometry.Analysis.Sobolev.deTurckLieConnectionDifferenceDerivativeCovKernel_backgroundSplit (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x v0 p q]
    rw [lrCovDerivConnectionDifference_self_zero (I := I) (M := M) g₀ x v0 p q, sub_zero]
    set gs := metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s with hgs_def
    set X0 : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x v0 with hX0_def
    set Z1 : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x v1 with hZ1_def
    set Pe : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x p with hPe_def
    set Qe : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x q with hQe_def
    have hX0x : X0 x = v0 := smoothExtensionTangent_eq (I := I) x v0
    have hZ1x : Z1 x = v1 := smoothExtensionTangent_eq (I := I) x v1
    have hPex : Pe x = p := smoothExtensionTangent_eq (I := I) x p
    have hQex : Qe x = q := smoothExtensionTangent_eq (I := I) x q
    set Ψ : Π b : M, TangentSpace I b := fun b =>
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) gs b
        (linearizedKoszulCovec (I := I) g₀ T b (Pe b) (Qe b)) with hΨ_def
    have hpoint : ∀ (b : M) (u ζ : TangentSpace I b),
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b u ζ =
          s • DifferentialGeometry.Geometry.Metric.metricSharp (I := I) gs b
            (linearizedKoszulCovec (I := I) g₀ T b u ζ) :=
      fun b u ζ => lrConnectionDifference_linearization (I := I) (M := M) g₀ T hδ_lt hδ hδZ hTsymm hs b u ζ
    have hinner_cd : ∀ (b : M) (u ζ z : TangentSpace I b),
        gs.inner b (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b u ζ) z =
          s * linearizedKoszulCovec (I := I) g₀ T b u ζ z :=
      fun b u ζ z => lrConnectionDifference_inner (I := I) (M := M) g₀ T hδ_lt hδ hδZ hTsymm hs b u ζ z
    have hconn_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b))) :=
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) gs g₀
        (smoothExtensionTangent_contMDiff (I := I) x p)
        (smoothExtensionTangent_contMDiff (I := I) x q)
    have hΨ_eq : Ψ = fun b : M => s⁻¹ •
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b) := by
      funext b
      rw [hΨ_def]
      rw [hpoint b (Pe b) (Qe b), smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hΨ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (Ψ b)) := by
      have hsmul' := ContMDiff.smul_section
        (f := fun _ : M => s⁻¹)
        (s := fun b : M => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b))
        contMDiff_const hconn_smooth
      refine hsmul'.congr (fun b => ?_)
      refine congrArg (TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b) ?_
      change Ψ b = ((fun _ : M => s⁻¹) • fun b : M =>
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b)) b
      rw [show ((fun _ : M => s⁻¹) • fun b : M =>
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b)) b =
          s⁻¹ • DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b) from rfl]
      exact congrFun hΨ_eq b
    have hσΨ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (Ψ b)) x :=
      (hΨ_smooth x).mdifferentiableAt (by simp)
    have hσZ1 : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (Z1 b)) x :=
      (ContMDiffSection.mdifferentiable
        (s := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
          (F := E) (V := (TangentSpace I : M → Type _)) x v1).choose)) x
    have hexpand : covDerivConnectionDifference (I := I) g₀ gs X0 Qe Pe x =
        (leviCivitaConnection (I := I) g₀).toFun
            (diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) gs) Qe Pe) x (X0 x)
          - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Pe x)
              (covApply (leviCivitaConnection (I := I) g₀) X0 Qe x)
          - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
              (covApply (leviCivitaConnection (I := I) g₀) X0 Pe x) (Qe x) := rfl
    have hdiffSec : diffSec (leviCivitaConnection (I := I) g₀) (leviCivitaConnection (I := I) gs) Qe Pe =
        s • Ψ := by
      funext b
      rw [Pi.smul_apply]
      change DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ b (Pe b) (Qe b) = s • Ψ b
      rw [hΨ_def]
      exact hpoint b (Pe b) (Qe b)
    have hsmul := (leviCivitaConnection (I := I) g₀).isCovariantDerivativeOnUniv.smul_const
      (σ := Ψ) (x := x) s hσΨ (Set.mem_univ x)
    have hE2 : gs.inner x (covDerivConnectionDifference (I := I) g₀ gs X0 Qe Pe x) v1 =
        s * gs.inner x ((leviCivitaConnection (I := I) g₀).toFun Ψ x v0) v1
          - gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p
              (covApply (leviCivitaConnection (I := I) g₀) X0 Qe x)) v1
          - gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
              (covApply (leviCivitaConnection (I := I) g₀) X0 Pe x) q) v1 := by
      rw [hexpand, hdiffSec, hsmul, hX0x, hPex, hQex]
      rw [smul_apply]
      rw [map_sub, map_sub, sub_apply, sub_apply]
      rw [map_smul, smul_apply, smul_eq_mul]
    have hmc : NormedSpace.fromTangentSpace (gs.inner x (Ψ x) (Z1 x))
          (mfderiv I 𝓘(ℝ) (fun b : M => gs.inner b (Ψ b) (Z1 b)) x (X0 x))
        - gs.inner x ((leviCivitaConnection (I := I) gs).toFun Ψ x (X0 x)) (Z1 x)
        - gs.inner x (Ψ x) ((leviCivitaConnection (I := I) gs).toFun Z1 x (X0 x)) = 0 :=
      metricCovDeriv_self_eq_zero (I := I) gs hσΨ hσZ1
    rw [hX0x, hZ1x] at hmc
    have hΨhat : (leviCivitaConnection (I := I) gs).toFun Ψ x v0 =
        (leviCivitaConnection (I := I) g₀).toFun Ψ x v0
          + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Ψ x) v0 := by
      have h := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gs g₀ (σ := Ψ) hσΨ v0
      rw [h]
      abel
    have hZ1hat : (leviCivitaConnection (I := I) gs).toFun Z1 x v0 =
        (leviCivitaConnection (I := I) g₀).toFun Z1 x v0
          + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Z1 x) v0 := by
      have h := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gs g₀ (σ := Z1) hσZ1 v0
      rw [h]
      abel
    rw [hZ1x] at hZ1hat
    have hΨval : Ψ x = DifferentialGeometry.Geometry.Metric.metricSharp (I := I) gs x
        (linearizedKoszulCovec (I := I) g₀ T x p q) := by
      rw [hΨ_def]
      change DifferentialGeometry.Geometry.Metric.metricSharp (I := I) gs x
          (linearizedKoszulCovec (I := I) g₀ T x (Pe x) (Qe x)) = _
      rw [hPex, hQex]
    have hΨinner : ∀ w : TangentSpace I x, gs.inner x (Ψ x) w =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x w,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q] := by
      intro w
      rw [hΨval, DifferentialGeometry.Geometry.Metric.inner_metricSharp,
        lrKT_unitModel (I := I) (M := M) g₀ T x w p q]
    set Z1s : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x v1,
        smoothExtensionTangent_contMDiff (I := I) x v1⟩ with hZ1s_def
    set Ps : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x p,
        smoothExtensionTangent_contMDiff (I := I) x p⟩ with hPs_def
    set Qs : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x q,
        smoothExtensionTangent_contMDiff (I := I) x q⟩ with hQs_def
    set KTsec : Π y : M, Tensor0SSpace 3 I y := fun y : M =>
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
        (linearizedKoszulTensor (I := I) (M := M) g₀ T).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)
      with hKTsec_def
    have hKTsec_toModel : ∀ (y : M) (w : Fin 3 → E),
        Tensor0SSpace.toModel (KTsec y) w =
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) y w := by
      intro y w
      rw [hKTsec_def]
      rw [Tensor.CovGrad.UnitModel.unitModel, show Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) y =
        DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y from rfl]
    have hscal_eq : (fun b : M => gs.inner b (Ψ b) (Z1 b)) =
        DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M KTsec u (Z1s u)) z (Ps z))
            y (Qs y)) := by
      funext b
      have hcurried := ConnectionDifference.curried3_toModel_eval (I := I) (M := M) KTsec Z1s Ps Qs b
      change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M KTsec u (Z1s u)) z (Ps z))
            y (Qs y)) b =
        Tensor0SSpace.toModel (KTsec b)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) b (Z1s b),
            tangentSpaceModelContinuousLinearEquiv (I := I) b (Ps b),
            tangentSpaceModelContinuousLinearEquiv (I := I) b (Qs b)] at hcurried
      rw [hcurried]
      rw [hKTsec_toModel b
        ![tangentSpaceModelContinuousLinearEquiv (I := I) b (Z1s b),
          tangentSpaceModelContinuousLinearEquiv (I := I) b (Ps b),
          tangentSpaceModelContinuousLinearEquiv (I := I) b (Qs b)]]
      change gs.inner b (Ψ b) (Z1 b) =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) b
          ![tangentSpaceModelContinuousLinearEquiv (I := I) b (Z1 b),
            tangentSpaceModelContinuousLinearEquiv (I := I) b (Pe b),
            tangentSpaceModelContinuousLinearEquiv (I := I) b (Qe b)]
      rw [hΨ_def]
      change gs.inner b (DifferentialGeometry.Geometry.Metric.metricSharp (I := I) gs b
          (linearizedKoszulCovec (I := I) g₀ T b (Pe b) (Qe b))) (Z1 b) = _
      rw [DifferentialGeometry.Geometry.Metric.inner_metricSharp,
        lrKT_unitModel (I := I) (M := M) g₀ T b (Z1 b) (Pe b) (Qe b)]
    have hW_mdiff : TensorSectionMDiffAt (I := I) 3 KTsec x := by
      rw [hKTsec_def]
      exact ConnectionDifference.unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 3
        (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
    have hpeel := ConnectionDifference.tensor0SCovariantDerivative_three_toModel (I := I) (M := M) g₀ KTsec hW_mdiff Z1s Ps Qs v0
    have hZ1s_coe : (fun y : M => (Z1s y : TangentSpace I y)) = Z1 := rfl
    have hPs_coe : (fun y : M => (Ps y : TangentSpace I y)) = Pe := rfl
    have hQs_coe : (fun y : M => (Qs y : TangentSpace I y)) = Qe := rfl
    have hZ1sx : (Z1s x : TangentSpace I x) = v1 := smoothExtensionTangent_eq (I := I) x v1
    have hPsx : (Ps x : TangentSpace I x) = p := smoothExtensionTangent_eq (I := I) x p
    have hQsx : (Qs x : TangentSpace I x) = q := smoothExtensionTangent_eq (I := I) x q
    rw [hZ1s_coe, hPs_coe, hQs_coe, hZ1sx, hPsx, hQsx] at hpeel
    have hbridge : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T)) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
          tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
        Tensor0SSpace.toModel
          (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
            KTsec x v0)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q] := by
      have h := lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 3
        (linearizedKoszulTensor (I := I) (M := M) g₀ T) x ![v0, v1, p, q]
      have hmodel :
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((![v0, v1, p, q] : Fin 4 → TangentSpace I x) i)) =
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x q] := by
        funext i
        fin_cases i <;> rfl
      rw [hmodel] at h
      rw [h]
      rw [show (![v0, v1, p, q] : Fin 4 → TangentSpace I x) 0 = v0 from rfl]
      rw [show Matrix.vecTail (![v0, v1, p, q] : Fin 4 → TangentSpace I x) = ![v1, p, q] from by
        funext k
        fin_cases k <;> rfl]
      rw [hKTsec_def]
      congr 1
    have hED : mfderiv I 𝓘(ℝ) (fun b : M => gs.inner b (Ψ b) (Z1 b)) x v0 =
        mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M KTsec u (Z1s u)) z (Ps z))
            y (Qs y))) x v0 := by
      rw [DifferentialGeometry.Analysis.Calculus.Manifold.mvfderiv_apply_scalar, hscal_eq]
      rfl
    have hKW : ∀ (a b c : TangentSpace I x),
        Tensor0SSpace.toModel (KTsec x)
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b,
              tangentSpaceModelContinuousLinearEquiv (I := I) x c] :=
      fun a b c => hKTsec_toModel x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c]
    change Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
          KTsec x v0)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
      mvfderiv (I := I) (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M
          (fun y : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
            (fun z : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M
              (fun u : M => DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.curriedSection I M KTsec u (Z1s u)) z (Ps z))
            y (Qs y))) x v0
        - Tensor0SSpace.toModel (KTsec x)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g₀).toFun Z1 x v0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q]
        - Tensor0SSpace.toModel (KTsec x)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g₀).toFun Pe x v0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x q]
        - Tensor0SSpace.toModel (KTsec x)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g₀).toFun Qe x v0)] at hpeel
    rw [hKW, hKW, hKW] at hpeel
    have hQL3 : gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p
        (covApply (leviCivitaConnection (I := I) g₀) X0 Qe x)) v1 =
        s * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g₀).toFun Qe x v0)] := by
      rw [hinner_cd x p (covApply (leviCivitaConnection (I := I) g₀) X0 Qe x) v1]
      rw [show covApply (leviCivitaConnection (I := I) g₀) X0 Qe x =
        (leviCivitaConnection (I := I) g₀).toFun Qe x (X0 x) from rfl, hX0x]
      rw [← lrKT_unitModel (I := I) (M := M) g₀ T x v1 p
        ((leviCivitaConnection (I := I) g₀).toFun Qe x v0)]
    have hQL2 : gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
        (covApply (leviCivitaConnection (I := I) g₀) X0 Pe x) q) v1 =
        s * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((leviCivitaConnection (I := I) g₀).toFun Pe x v0),
            tangentSpaceModelContinuousLinearEquiv (I := I) x q] := by
      rw [hinner_cd x (covApply (leviCivitaConnection (I := I) g₀) X0 Pe x) q v1]
      rw [show covApply (leviCivitaConnection (I := I) g₀) X0 Pe x =
        (leviCivitaConnection (I := I) g₀).toFun Pe x (X0 x) from rfl, hX0x]
      rw [← lrKT_unitModel (I := I) (M := M) g₀ T x v1
        ((leviCivitaConnection (I := I) g₀).toFun Pe x v0) q]
    have hQ0 : gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p q) v0) v1 =
        s * gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Ψ x) v0) v1 := by
      have hcdpq : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p q = s • Ψ x := by
        rw [hΨval]
        exact hpoint x p q
      rw [hcdpq]
      rw [show DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (s • Ψ x) v0 =
          s • DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Ψ x) v0 from by
        rw [map_smul, smul_apply]]
      rw [map_smul, smul_apply, smul_eq_mul]
    have hQ1 : gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p q)
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x v1 v0) =
        s * gs.inner x (Ψ x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x v1 v0) := by
      rw [hinner_cd x p q (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x v1 v0)]
      rw [hΨval, DifferentialGeometry.Geometry.Metric.inner_metricSharp]
    have hΨZ1hat : gs.inner x (Ψ x) ((leviCivitaConnection (I := I) gs).toFun Z1 x v0) =
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                ((leviCivitaConnection (I := I) g₀).toFun Z1 x v0),
              tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x q]
          + gs.inner x (Ψ x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x v1 v0) := by
      rw [hZ1hat, map_add]
      rw [hΨinner ((leviCivitaConnection (I := I) g₀).toFun Z1 x v0)]
    have hmc' : NormedSpace.fromTangentSpace (gs.inner x (Ψ x) (Z1 x))
        (mfderiv I 𝓘(ℝ) (fun b : M => gs.inner b (Ψ b) (Z1 b)) x v0) =
        gs.inner x ((leviCivitaConnection (I := I) g₀).toFun Ψ x v0) v1
          + gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Ψ x) v0) v1
          + (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g₀).toFun Z1 x v0),
                tangentSpaceModelContinuousLinearEquiv (I := I) x p,
                tangentSpaceModelContinuousLinearEquiv (I := I) x q]
            + gs.inner x (Ψ x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x v1 v0)) := by
      have h1 : gs.inner x ((leviCivitaConnection (I := I) gs).toFun Ψ x v0) v1 =
          gs.inner x ((leviCivitaConnection (I := I) g₀).toFun Ψ x v0) v1
            + gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Ψ x) v0) v1 := by
        rw [hΨhat, map_add, add_apply]
      rw [← hΨZ1hat, ← h1]
      rw [hZ1x]
      linarith [hmc]
    have hpeel' : Tensor0SSpace.toModel
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
          KTsec x v0)
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x p,
            tangentSpaceModelContinuousLinearEquiv (I := I) x q] =
        NormedSpace.fromTangentSpace (gs.inner x (Ψ x) (Z1 x))
          (mfderiv I 𝓘(ℝ) (fun b : M => gs.inner b (Ψ b) (Z1 b)) x v0)
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g₀).toFun Z1 x v0),
                tangentSpaceModelContinuousLinearEquiv (I := I) x p,
                tangentSpaceModelContinuousLinearEquiv (I := I) x q]
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g₀).toFun Pe x v0),
                tangentSpaceModelContinuousLinearEquiv (I := I) x q]
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x p,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g₀).toFun Qe x v0)] := by
      rw [hED]
      exact hpeel
    have hE3 : s * gs.inner x ((leviCivitaConnection (I := I) g₀).toFun Ψ x v0) v1 =
        s * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T)) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x q]
          + s * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g₀).toFun Pe x v0),
                tangentSpaceModelContinuousLinearEquiv (I := I) x q]
          + s * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x p,
                tangentSpaceModelContinuousLinearEquiv (I := I) x
                  ((leviCivitaConnection (I := I) g₀).toFun Qe x v0)]
          - s * gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x (Ψ x) v0) v1
          - s * gs.inner x (Ψ x) (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x v1 v0) := by
      rw [hbridge, hpeel', hmc']
      ring
    rw [show (gs.inner x) (covDerivConnectionDifference (I := I) g₀ gs X0 Qe Pe x
        + DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p q) v0
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p v0) q
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x q v0)) v1 =
        gs.inner x (covDerivConnectionDifference (I := I) g₀ gs X0 Qe Pe x) v1
          + gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p q) v0) v1
          - gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p v0) q) v1
          - gs.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x p
              (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gs g₀ x q v0)) v1 from by
      rw [map_sub, map_sub, map_add]
      simp only [sub_apply, add_apply]]
    rw [hE2, hQL3, hQL2, hQ0, hQ1]
    linear_combination hE3

def connectionDifferenceMetricLoweredTensor (g₀ gm : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 3 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 3
    (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g₀ 2 (metricComparisonEndomorphismField (I := I) (M := M) gm g₀))
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3) (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gm))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrOmegaHat_unitModel_apply (g₀ gm : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 3 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 1) (m 2)) (m 0) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm).toSection x
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 3 0 x
        (metricComparisonEndomorphismField (I := I) (M := M) gm g₀ x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gm)).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
    rw [connectionDifferenceMetricLoweredTensor, OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
            (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gm)).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (finRotate 3)
          (Tensor.CovGrad.ConnectionDifference.metricLoweredConnectionDifferenceCoefficient (I := I) g₀ gm)) x from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [show (fun i : Fin 3 =>
      Function.update
        (fun k : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m k)) 0
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (metricComparisonEndomorphismField (I := I) (M := M) gm g₀ x (m 0)))
        ((finRotate 3) i)) =
    (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![m 1, m 2,
      (show TangentSpace I x from
        Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) gm g₀ x (m 0))] :
      Fin 3 → TangentSpace I x) i)) from by
    funext i
    fin_cases i
    · change Function.update
          (fun k : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m k)) 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (metricComparisonEndomorphismField (I := I) (M := M) gm g₀ x (m 0)))
          ((finRotate 3) 0) = tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)
      rw [show (finRotate 3) (0 : Fin 3) = 1 from by decide]
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    · change Function.update
          (fun k : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m k)) 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (metricComparisonEndomorphismField (I := I) (M := M) gm g₀ x (m 0)))
          ((finRotate 3) 1) = tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2)
      rw [show (finRotate 3) (1 : Fin 3) = 2 from by decide]
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    · change Function.update
          (fun k : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x (m k)) 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (metricComparisonEndomorphismField (I := I) (M := M) gm g₀ x (m 0)))
          ((finRotate 3) 2) = tangentSpaceModelContinuousLinearEquiv (I := I) x
            (Analysis.Sobolev.TensorHilbert.metricComparisonEndomorphism (I := I) gm g₀ x (m 0))
      rw [show (finRotate 3) (2 : Fin 3) = 0 from by decide]
      rw [Function.update_self]
      rfl]
  rw [palatiniConnectionDifferenceLoweredCc_unitModel_apply (I := I) (M := M) g₀ gm x]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  exact metricComparisonEndomorphism_inner (I := I) (M := M) g₀ gm x
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 1) (m 2)) (m 0)

def connectionDifferenceQuadraticPairedTensor (g₀ gm : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm))
    (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm)

def connectionDifferenceQuadraticComposedTensor (g₀ gm : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 4
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 2 (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm))
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 1)
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma lrTermSlotTuple (g₀ gm : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → TangentSpace I x) :
    Function.update
        (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Matrix.vecTail m i)) 0
        (tangentLinearMapToModel
          ((deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm x) (m 0))
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (Matrix.vecTail m 0))) =
      (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![(show TangentSpace I x from
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1)), m 2, m 3] :
          Fin 3 → TangentSpace I x) i)) := by
  rw [tangentLinearMapToModel_apply, ContinuousLinearEquiv.symm_apply_apply]
  funext k
  fin_cases k
  · change Function.update
        (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Matrix.vecTail m i)) 0
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1))) 0 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1))
    rw [Function.update_self]
  · change Function.update
        (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Matrix.vecTail m i)) 0 _ 1 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2)
    rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    rfl
  · change Function.update
        (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Matrix.vecTail m i)) 0 _ 2 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)
    rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
    rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrQB_unitModel_apply (g₀ gm : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ gm) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 2) (m 3))
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1)) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ gm).toSection x
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      bilinearSlotInsertCLM (I := I) (M := M) 2 x (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
    rw [connectionDifferenceQuadraticPairedTensor, OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [Tensor0SSpace.toModel_apply_tangent]
  rw [termSlotFib_apply_eval (I := I) (M := M) 2 x
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) m]
  rw [← Tensor0SSpace.toModel_apply_tangent]
  rw [slotInsertEndoFib_apply_eval]
  rw [lrTermSlotTuple (I := I) (M := M) g₀ gm x m]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm) x from rfl]
  rw [lrOmegaHat_unitModel_apply (I := I) (M := M) g₀ gm x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrQA_unitModel_apply (g₀ gm : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ gm) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1)) (m 3)) (m 2) := by
  rw [Tensor.CovGrad.UnitModel.unitModel]
  rw [show (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ gm).toSection x
        (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
      bilinearSlotInsertCLM (I := I) (M := M) 2 x (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 1)
            (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm)).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) from by
    rw [connectionDifferenceQuadraticComposedTensor, OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [Tensor0SSpace.toModel_apply_tangent]
  rw [termSlotFib_apply_eval (I := I) (M := M) 2 x
    (deTurckLieConnectionDifferenceDerivativeConnTermPt (I := I) (M := M) g₀ gm x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 1)
        (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm)).toSection x)
      (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) m]
  rw [← Tensor0SSpace.toModel_apply_tangent]
  rw [slotInsertEndoFib_apply_eval]
  rw [lrTermSlotTuple (I := I) (M := M) g₀ gm x m]
  rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 1)
            (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm)).toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 3) 1)
          (connectionDifferenceMetricLoweredTensor (I := I) (M := M) g₀ gm)) x from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
  rw [show (fun i : Fin 3 =>
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![(show TangentSpace I x from
          DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1)), m 2, m 3] :
          Fin 3 → TangentSpace I x) ((Equiv.swap (0 : Fin 3) 1) i))) =
    (fun i : Fin 3 => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![m 2, (show TangentSpace I x from
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1)), m 3] :
        Fin 3 → TangentSpace I x) i)) from by
    funext i
    fin_cases i <;> rfl]
  rw [lrOmegaHat_unitModel_apply (I := I) (M := M) g₀ gm x]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]

def lrPermB : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![3, 0, 1, 2] : Fin 4 → Fin 4) i,
   fun i => (![1, 2, 3, 0] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

def lrPermC : Equiv.Perm (Fin 4) :=
  ⟨fun i => (![3, 1, 0, 2] : Fin 4 → Fin 4) i,
   fun i => (![2, 1, 3, 0] : Fin 4 → Fin 4) i,
   by decide, by decide⟩

def connectionDifferenceQuadraticCurvatureTerm (g₀ gm : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 1)
    (connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ gm)
    + connectionDifferenceQuadraticPairedTensor (I := I) (M := M) g₀ gm
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ bilinearSlotInsertionCoefficientReindexPermFour
      (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ gm)
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 4) 2)
      (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ gm)
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ lrPermB
      (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ gm)
    + Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ lrPermC
      (connectionDifferenceQuadraticComposedTensor (I := I) (M := M) g₀ gm)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrQuadF_unitModel_apply (g₀ gm : SmoothRiemannianMetric I M)
    (x : M) (m : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ gm) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] =
      gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 2) (m 3))
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 1) (m 0))
        + gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 2) (m 3))
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 0) (m 1))
        + gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 2) (m 0)) (m 3)) (m 1)
        + gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 2) (m 1)) (m 3)) (m 0)
        + gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 3) (m 0)) (m 2)) (m 1)
        + gm.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x
            (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gm g₀ x (m 3) (m 1)) (m 2)) (m 0) := by
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] : Fin 4 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [connectionDifferenceQuadraticCurvatureTerm]
  rw [Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_add, Tensor.CovGrad.unitModel_add]
  simp only [add_apply]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  simp only [ContinuousMultilinearMap.domDomCongr_apply]
  rw [lrQB_unitModel_apply (I := I) (M := M) g₀ gm x
      (fun i => m ((Equiv.swap (0 : Fin 4) 1) i)),
    lrQB_unitModel_apply (I := I) (M := M) g₀ gm x m,
    lrQA_unitModel_apply (I := I) (M := M) g₀ gm x (fun i => m (bilinearSlotInsertionCoefficientReindexPermFour i)),
    lrQA_unitModel_apply (I := I) (M := M) g₀ gm x
      (fun i => m ((Equiv.swap (0 : Fin 4) 2) i)),
    lrQA_unitModel_apply (I := I) (M := M) g₀ gm x (fun i => m (lrPermB i)),
    lrQA_unitModel_apply (I := I) (M := M) g₀ gm x (fun i => m (lrPermC i))]
  have hswap01 : ∀ k : Fin 4, m ((Equiv.swap (0 : Fin 4) 1) k) =
      (![m 1, m 0, m 2, m 3] : Fin 4 → TangentSpace I x) k := by
    intro k
    fin_cases k <;> rfl
  have hswap02 : ∀ k : Fin 4, m ((Equiv.swap (0 : Fin 4) 2) k) =
      (![m 2, m 1, m 0, m 3] : Fin 4 → TangentSpace I x) k := by
    intro k
    fin_cases k <;> rfl
  have hA : ∀ k : Fin 4, m (bilinearSlotInsertionCoefficientReindexPermFour k) =
      (![m 2, m 0, m 1, m 3] : Fin 4 → TangentSpace I x) k := by
    intro k
    fin_cases k <;> rfl
  have hB : ∀ k : Fin 4, m (lrPermB k) =
      (![m 3, m 0, m 1, m 2] : Fin 4 → TangentSpace I x) k := by
    intro k
    fin_cases k <;> rfl
  have hC : ∀ k : Fin 4, m (lrPermC k) =
      (![m 3, m 1, m 0, m 2] : Fin 4 → TangentSpace I x) k := by
    intro k
    fin_cases k <;> rfl
  rw [hswap01 0, hswap01 1, hswap01 2, hswap01 3, hswap02 0, hswap02 1, hswap02 2,
    hswap02 3, hA 0, hA 1, hA 2, hA 3, hB 0, hB 1, hB 2, hB 3, hC 0, hC 1, hC 2, hC 3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]

def lrSigmaW1 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![0, 5, 2, 1, 3, 4] : Fin 6 → Fin 6) i,
   fun i => (![0, 3, 2, 4, 5, 1] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def lrSigmaW2 : Equiv.Perm (Fin 6) :=
  ⟨fun i => (![4, 0, 2, 1, 3, 5] : Fin 6 → Fin 6) i,
   fun i => (![1, 3, 2, 4, 0, 5] : Fin 6 → Fin 6) i,
   by decide, by decide⟩

def riemannLoweredContractionA (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 lrSigmaW1
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))

def riemannLoweredContractionB (g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 4 (cometricDoubleTraceField (I := I) g₀ 4)
    (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 lrSigmaW2
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)))

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrRiemW1_toModel (g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (m : Fin 4 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannLoweredContractionA (I := I) (M := M) g₀).toSection x) D)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x e x),
              tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] *
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2))
            (smoothOrthoFrame (I := I) g₀ x e x) := by
  classical
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 lrSigmaW1
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) D with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel D ![w 0, w 5] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x ![w 2, w 1, w 3, w 4] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 lrSigmaW1
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr lrSigmaW1
            ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x)) D) from by
      rw [Tensor.rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) lrSigmaW1
      ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtendIter_two_toModel (I := I) (M := M) g₀
      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x D
      (fun i => w (lrSigmaW1 i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k
      · change w (lrSigmaW1 0) = w 0
        rw [show lrSigmaW1 (0 : Fin 6) = 0 from by decide]
      · change w (lrSigmaW1 1) = w 5
        rw [show lrSigmaW1 (1 : Fin 6) = 5 from by decide]
    · refine congrArg _ ?_
      funext k
      fin_cases k
      · change w (lrSigmaW1 2) = w 2
        rw [show lrSigmaW1 (2 : Fin 6) = 2 from by decide]
      · change w (lrSigmaW1 3) = w 1
        rw [show lrSigmaW1 (3 : Fin 6) = 1 from by decide]
      · change w (lrSigmaW1 4) = w 3
        rw [show lrSigmaW1 (4 : Fin 6) = 3 from by decide]
      · change w (lrSigmaW1 5) = w 4
        rw [show lrSigmaW1 (5 : Fin 6) = 4 from by decide]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
      (riemannLoweredContractionA (I := I) (M := M) g₀).toSection x) D) =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ 4 x Y from by
    rw [hY_def, riemannLoweredContractionA]
    rw [OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₀ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (CometricDoubleTrace.cometricLmodel (I := I) g₀ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y)
    (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  change Tensor0SSpace.toModel D
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₀ x e x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] *
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x e x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2)] = _
  rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
    ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₀ x e x),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2)]]
  rfl

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrRiemW2_toModel (g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (m : Fin 4 → TangentSpace I x) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannLoweredContractionB (I := I) (M := M) g₀).toSection x) D)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      ∑ e : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2),
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₀ x e x)] *
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3))
            (smoothOrthoFrame (I := I) g₀ x e x) := by
  classical
  set Y : Tensor0SSpace 6 I x :=
    (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 lrSigmaW2
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) D with hY_def
  have hYval : ∀ w : Fin 6 → E,
      Tensor0SSpace.toModel Y w =
        Tensor0SSpace.toModel D ![w 4, w 0] *
          Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x ![w 2, w 1, w 3, w 5] := by
    intro w
    rw [hY_def]
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 lrSigmaW2
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀))).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 6 I x from
          tensorRSDomDomCongr lrSigmaW2
            ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
              (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x)) D) from by
      rw [Tensor.rsDomDomCongrSection_toSection]]
    rw [toModel_rsDomDomCongr_apply (I := I) (M := M) lrSigmaW2
      ((Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀)).toSection x) D]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtendIter_two_toModel (I := I) (M := M) g₀
      (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x D
      (fun i => w (lrSigmaW2 i))]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine congrArg _ ?_
      funext k
      fin_cases k
      · change w (lrSigmaW2 0) = w 4
        rw [show lrSigmaW2 (0 : Fin 6) = 4 from by decide]
      · change w (lrSigmaW2 1) = w 0
        rw [show lrSigmaW2 (1 : Fin 6) = 0 from by decide]
    · refine congrArg _ ?_
      funext k
      fin_cases k
      · change w (lrSigmaW2 2) = w 2
        rw [show lrSigmaW2 (2 : Fin 6) = 2 from by decide]
      · change w (lrSigmaW2 3) = w 1
        rw [show lrSigmaW2 (3 : Fin 6) = 1 from by decide]
      · change w (lrSigmaW2 4) = w 3
        rw [show lrSigmaW2 (4 : Fin 6) = 3 from by decide]
      · change w (lrSigmaW2 5) = w 5
        rw [show lrSigmaW2 (5 : Fin 6) = 5 from by decide]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
      (riemannLoweredContractionB (I := I) (M := M) g₀).toSection x) D) =
      CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₀ 4 x Y from by
    rw [hY_def, riemannLoweredContractionB]
    rw [OperatorField.operatorFieldComposition_toSection]
    rfl]
  rw [cometricDoubleTraceFib_toModel (I := I) g₀ 4 x Y]
  rw [modelDoubleTrace_apply (E := E) 4 (CometricDoubleTrace.cometricLmodel (I := I) g₀ x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) g₀ x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel Y)
    (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (m j))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hYval]
  change Tensor0SSpace.toModel D
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2),
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) g₀ x e x)] *
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (smoothOrthoFrame (I := I) g₀ x e x),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] = _
  rw [riemannLoweredCc_unitModel_apply (I := I) (M := M) g₀ g₀ g₀ x
    ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (smoothOrthoFrame (I := I) g₀ x e x),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)]]
  rfl

def riemannCurvatureCoefficientField (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 4 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4 (riemannLoweredContractionA (I := I) (M := M) g₀) T
    + OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
      (riemannLoweredContractionB (I := I) (M := M) g₀) T

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma lrCurvF_unitModel_apply (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (riemannCurvatureCoefficientField (I := I) (M := M) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] =
      smoothCcTensorBilinForm (I := I) g₀ T x
          (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2)) (m 3)
        + smoothCcTensorBilinForm (I := I) g₀ T x (m 2)
            (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3)) := by
  classical
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 2),
      tangentSpaceModelContinuousLinearEquiv (I := I) x (m 3)] : Fin 4 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [riemannCurvatureCoefficientField, Tensor.CovGrad.unitModel_add]
  simp only [add_apply]
  have hTu : ∀ (a b : TangentSpace I x),
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from T.toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
              tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
        smoothCcTensorBilinForm (I := I) g₀ T x a b := by
    intro a b
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from T.toSection x)
          (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T x from rfl]
    have hab := CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ T x a b
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b] =
      smoothCcTensorBilinForm (I := I) g₀ T x a b at hab
    exact hab
  have h1 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
        (riemannLoweredContractionA (I := I) (M := M) g₀) T) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      smoothCcTensorBilinForm (I := I) g₀ T x
        (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2)) (m 3) := by
    rw [Tensor.CovGrad.UnitModel.unitModel]
    rw [show (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
      (riemannLoweredContractionA (I := I) (M := M) g₀)
          T).toSection x (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannLoweredContractionA (I := I) (M := M) g₀).toSection x)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from T.toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) from by
      rw [OperatorField.operatorFieldComposition_toSection]
      rfl]
    rw [lrRiemW1_toModel (I := I) (M := M) g₀ x _ m]
    have hexp : riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2) =
        ∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2))
            (smoothOrthoFrame (I := I) g₀ x e x) • smoothOrthoFrame (I := I) g₀ x e x := by
      have hrep := smoothOrthoFrame_parseval_expand (I := I) (M := M) g₀ x
        (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2))
      conv_lhs => rw [hrep]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      exact g₀.symm x (smoothOrthoFrame (I := I) g₀ x e x)
        (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2))
    conv_rhs => rw [hexp]
    rw [show smoothCcTensorBilinForm (I := I) g₀ T x
        (∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2))
            (smoothOrthoFrame (I := I) g₀ x e x) • smoothOrthoFrame (I := I) g₀ x e x)
        (m 3) =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 2))
            (smoothOrthoFrame (I := I) g₀ x e x) *
          smoothCcTensorBilinForm (I := I) g₀ T x (smoothOrthoFrame (I := I) g₀ x e x) (m 3) from by
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_apply, smul_eq_mul]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hTu (smoothOrthoFrame (I := I) g₀ x e x) (m 3)]
    ring
  have h2 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
        (riemannLoweredContractionB (I := I) (M := M) g₀) T) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      smoothCcTensorBilinForm (I := I) g₀ T x (m 2)
        (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3)) := by
    rw [Tensor.CovGrad.UnitModel.unitModel]
    rw [show (OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 0 2 4
      (riemannLoweredContractionB (I := I) (M := M) g₀)
          T).toSection x (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
          (riemannLoweredContractionB (I := I) (M := M) g₀).toSection x)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from T.toSection x)
            (Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x))) from by
      rw [OperatorField.operatorFieldComposition_toSection]
      rfl]
    rw [lrRiemW2_toModel (I := I) (M := M) g₀ x _ m]
    have hexp : riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3) =
        ∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3))
            (smoothOrthoFrame (I := I) g₀ x e x) • smoothOrthoFrame (I := I) g₀ x e x := by
      have hrep := smoothOrthoFrame_parseval_expand (I := I) (M := M) g₀ x
        (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3))
      conv_lhs => rw [hrep]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      exact g₀.symm x (smoothOrthoFrame (I := I) g₀ x e x)
        (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3))
    conv_rhs => rw [hexp]
    rw [show smoothCcTensorBilinForm (I := I) g₀ T x (m 2)
        (∑ e : Fin (Module.finrank ℝ E),
          g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3))
            (smoothOrthoFrame (I := I) g₀ x e x) • smoothOrthoFrame (I := I) g₀ x e x) =
      ∑ e : Fin (Module.finrank ℝ E),
        g₀.inner x (riemannOp (leviCivitaConnection (I := I) g₀) x (m 0) (m 1) (m 3))
            (smoothOrthoFrame (I := I) g₀ x e x) *
          smoothCcTensorBilinForm (I := I) g₀ T x (m 2) (smoothOrthoFrame (I := I) g₀ x e x) from by
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_smul, smul_eq_mul]]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hTu (m 2) (smoothOrthoFrame (I := I) g₀ x e x)]
    ring
  rw [h1, h2]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma lrRIC (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (x : M) (a b c d : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x d]
      - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x b,
            tangentSpaceModelContinuousLinearEquiv (I := I) x a,
            tangentSpaceModelContinuousLinearEquiv (I := I) x c,
            tangentSpaceModelContinuousLinearEquiv (I := I) x d] =
    -(smoothCcTensorBilinForm (I := I) g₀ T x (riemannOp (leviCivitaConnection (I := I) g₀) x a b c) d
      + smoothCcTensorBilinForm (I := I) g₀ T x c
        (riemannOp (leviCivitaConnection (I := I) g₀) x a b d)) := by
  classical
  set X : Π b' : M, TangentSpace I b' := smoothExtensionTangent (I := I) x a with hX_def
  set Y : Π b' : M, TangentSpace I b' := smoothExtensionTangent (I := I) x b with hY_def
  have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) :=
    smoothExtensionTangent_contMDiff (I := I) x a
  have hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) :=
    smoothExtensionTangent_contMDiff (I := I) x b
  have hXx : X x = a := smoothExtensionTangent_eq (I := I) x a
  have hYx : Y x = b := smoothExtensionTangent_eq (I := I) x b
  rw [← hXx, ← hYx]
  have hiteratedCovGrad : CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T =
      CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (2 + 1) (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) := rfl
  have hconsXY : (![X x, Y x, c, d] : Fin 4 → TangentSpace I x) =
      Fin.cons (X x) (Fin.cons (Y x) ![c, d]) := by
    funext i
    fin_cases i <;> rfl
  have hconsYX : (![Y x, X x, c, d] : Fin 4 → TangentSpace I x) =
      Fin.cons (Y x) (Fin.cons (X x) ![c, d]) := by
    funext i
    fin_cases i <;> rfl
  have hXY := tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval (I := I) (M := M)
    g₀ 2 T hX hY x ![c, d]
  have hYX := tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval (I := I) (M := M)
    g₀ 2 T hY hX x ![c, d]
  have hUM : ∀ v : Fin 4 → E,
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x v =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ]
            Tensor0SSpace (2 + 1 + 1) I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 (2 + 1)
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v := by
    intro v
    rw [Tensor.CovGrad.UnitModel.unitModel, hiteratedCovGrad]
    rfl
  have hmodelXY :
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x (X x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x c,
        tangentSpaceModelContinuousLinearEquiv (I := I) x d] : Fin 4 → E) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![X x, Y x, c, d] : Fin 4 → TangentSpace I x) i)) := by
    funext i
    fin_cases i <;> rfl
  have hmodelYX :
      (![tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (X x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x c,
        tangentSpaceModelContinuousLinearEquiv (I := I) x d] : Fin 4 → E) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((![Y x, X x, c, d] : Fin 4 → TangentSpace I x) i)) := by
    funext i
    fin_cases i <;> rfl
  rw [hUM, hUM, hmodelXY, hmodelYX,
    Tensor0SSpace.toModel_apply_tangent, Tensor0SSpace.toModel_apply_tangent,
    hconsXY, hconsYX, hXY, hYX]
  have hdiff : Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => T.toSection y) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x d]
      - Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => T.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
            tangentSpaceModelContinuousLinearEquiv (I := I) x d]
      = Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          riemannOp (tensorCov (I := I) g₀ 0 2) x (X x) (Y x)
            ((T.toSection x : TensorRSSpace 0 2 I x)))
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
            tangentSpaceModelContinuousLinearEquiv (I := I) x d] := by
    rw [← tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g₀ 0 2 hX hY
      T.toSection.contMDiff]
    rw [show (show Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SSpace 2 I x from
        (tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => T.toSection y) x -
          tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => T.toSection y) x)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => T.toSection y) x) -
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => T.toSection y) x) from rfl]
    rw [sub_apply, Tensor0SSpace.toModel_sub, sub_apply]
  change Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorSecondCovDeriv (I := I) g₀ 0 2 X Y (fun y : M => T.toSection y) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x d]
      - Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          tensorSecondCovDeriv (I := I) g₀ 0 2 Y X (fun y : M => T.toSection y) x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x c,
            tangentSpaceModelContinuousLinearEquiv (I := I) x d] = _
  rw [hdiff]
  rw [show ((T.toSection x : TensorRSSpace 0 2 I x)) =
      unitScalarRSLift (I := I) (M := M) x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          T.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) from
    ResidualCoefficient.toSection_eq_unitScalarRSLift_apply_unitZeroSec (I := I) (M := M) g₀ T x]
  rw [riemannOp_tensorCov_unitScalarRSLift_unitEval (I := I) (M := M) g₀ 2 x (X x) (Y x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      T.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))]
  set Xb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨fun b' => X b', hX⟩ with hXb_def
  set Yb : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := ⟨fun b' => Y b', hY⟩ with hYb_def
  set AP : Π y : M, Tensor0SSpace 2 I y := fun y =>
    (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from
      T.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) with hAP_def
  have hAP_smooth : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun y : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) y (AP y)) := by
    exact ContMDiff.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (F₁ := Tensor0SModel 0 ℝ E) (F₂ := Tensor0SModel 2 ℝ E)
      (E₁ := fun z : M => Tensor0SSpace 0 I z)
      (E₂ := fun z : M => Tensor0SSpace 2 I z)
      (IM := I) (IB := I) (b := id)
      (ϕ := fun y : M =>
        (show Tensor0SSpace 0 I y →L[ℝ]
            Tensor0SSpace 2 I y from T.toSection y))
      (v := fun y : M => DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)
      T.toSection.contMDiff (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff
  have hop : riemannOp (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2
        (leviCivitaConnection (I := I) g₀)) x (X x) (Y x) (AP x) =
      riemannSec (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀))
        (fun b' => Xb b') (fun b' => Yb b') AP x :=
    riemannOp_apply_smooth
      (cov := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀))
      hX hY hAP_smooth
  rw [show ((show Tensor0SSpace 0 I x →L[ℝ]
        Tensor0SSpace 2 I x from T.toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) = AP x from rfl]
  rw [hop]
  change Tensor0SSpace.eval
      (riemannSec (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2
        (leviCivitaConnection (I := I) g₀)) (fun b' => Xb b') (fun b' => Yb b') AP x)
      ![c, d] = _
  have hsec := riemannSec_tensor0SCov_apply_eval (I := I) (M := M) g₀ 2 Xb Yb AP hAP_smooth x ![c, d]
  rw [hsec]
  rw [Fin.sum_univ_two]
  rw [show (![c, d] : Fin 2 → TangentSpace I x) 0 = c from rfl,
    show (![c, d] : Fin 2 → TangentSpace I x) 1 = d from rfl,
    ResidualCoefficient.update_fin_two_zero, ResidualCoefficient.update_fin_two_one]
  have hbase : ∀ u : TangentSpace I x,
      baseSlotCurv (I := I) g₀ Xb Yb x u =
        riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) u := by
    intro u
    rw [baseSlotCurv]
    have hu := riemannOp_apply_smooth (cov := leviCivitaConnection (I := I) g₀)
      (X := fun b' => Xb b') (Y := fun b' => Yb b')
      (Z := fun b' => smoothExtensionTangent (I := I) x u b') (x := x)
      hX hY (smoothExtensionTangent_contMDiff (I := I) x u)
    beta_reduce at hu
    rw [smoothExtensionTangent_eq (I := I) x u] at hu
    exact hu.symm
  rw [hbase c, hbase d]
  have hAPtoModel : ∀ (m : Fin 2 → TangentSpace I x),
      Tensor0SSpace.toModel (AP x)
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
        smoothCcTensorBilinForm (I := I) g₀ T x (m 0) (m 1) := by
    intro m
    rw [hAP_def]
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) = _
    have h := CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ T x (m 0) (m 1)
    change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)] = _ at h
    rw [show (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i)) =
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (m 0),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (m 1)] from by
      funext i
      fin_cases i <;> rfl]
    exact h
  have hAPeval : ∀ (m : Fin 2 → TangentSpace I x),
      Tensor0SSpace.eval (AP x) m =
        smoothCcTensorBilinForm (I := I) g₀ T x (m 0) (m 1) := by
    intro m
    rw [← Tensor0SSpace.toModel_apply_tangent]
    exact hAPtoModel m
  rw [hAPeval ![riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) c, d],
    hAPeval ![c, riemannOp (leviCivitaConnection (I := I) g₀) x (X x) (Y x) d]]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lrUnitEval_ddc_rel (g₀ : SmoothRiemannianMetric I M) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (W : SmoothCcTensor g₀ 0 n) (y : M) :
    (show Tensor0SSpace n I y from
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace n I y from
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
    ContinuousMultilinearMap.domDomCongr σ
      (show ContinuousMultilinearMap ℝ (fun _ : Fin n => TangentSpace I y) ℝ from
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace n I y from W.toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  have h : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ n (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W) y =
      ContinuousMultilinearMap.domDomCongr σ
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ n W y) := by
    rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel]
  rw [Tensor.CovGrad.UnitModel.unitModel, Tensor.CovGrad.UnitModel.unitModel] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrCovGrad_ddc_unitModel (g₀ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (W : SmoothCcTensor g₀ 0 3) (x : M)
    (w : Fin 4 → TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W)) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (w i)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 W) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (w 0) (fun j => Matrix.vecTail w (σ j)) :
            Fin 4 → TangentSpace I x) i)) := by
  rw [lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 3
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W) x w]
  rw [lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 3 W x
    (Fin.cons (w 0) (fun j => Matrix.vecTail w (σ j)))]
  have hW := ConnectionDifference.unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 3 W x
  have hW' := ConnectionDifference.unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 3
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W) x
  have hstep := Tensor.CovGrad.Permutation.tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 2 g₀ σ
    (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from W.toSection y)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
    (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W).toSection y)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))
    x (w 0) hW hW'
    (fun y => lrUnitEval_ddc_rel (I := I) (M := M) g₀ 3 σ W y)
  rw [show (show Tensor0SSpace 3 I x from
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
        (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ W).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (w 0)) =
    ContinuousMultilinearMap.domDomCongr σ
      (show Tensor0SSpace 3 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
          (fun y : M => (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
            W.toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) x (w 0)) from hstep]
  rw [show (Fin.cons (w 0) (fun j => Matrix.vecTail w (σ j)) :
    Fin 4 → TangentSpace I x) 0 = w 0 from rfl]
  rw [show Matrix.vecTail (Fin.cons (w 0) (fun j => Matrix.vecTail w (σ j)) :
      Fin 4 → TangentSpace I x) = (fun j => Matrix.vecTail w (σ j)) from
    Matrix.tail_cons _ _]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma lrTsec_rel (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (y : M) :
    (show Tensor0SSpace 2 I y from
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from T.toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
    ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 2 I y from T.toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  have h : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T y =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 2 T y) := by
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hveta : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
    have hveta2 : (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] :=
      funext fun i => by fin_cases i <;> rfl
    rw [hveta2]
    conv_lhs => rw [hveta]
    rw [CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ T y (v 0) (v 1),
      CovariantJetDecomposition.unitModel_eq_ccTensorBilin_local (I := I) (M := M) g₀ T y (v 1) (v 0)]
    exact hTsymm y (v 0) (v 1)
  rw [Tensor.CovGrad.UnitModel.unitModel] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrCovGradT_argswap (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (y : M) (w : Fin 3 → TangentSpace I y) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) y
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) y (w i)) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) y
        ![tangentSpaceModelContinuousLinearEquiv (I := I) y (w 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) y (w 2),
          tangentSpaceModelContinuousLinearEquiv (I := I) y (w 1)] := by
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) y (w 0),
      tangentSpaceModelContinuousLinearEquiv (I := I) y (w 2),
      tangentSpaceModelContinuousLinearEquiv (I := I) y (w 1)] : Fin 3 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) y
      ((![w 0, w 2, w 1] : Fin 3 → TangentSpace I y) i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 2 T y w,
    lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 2 T y ![w 0, w 2, w 1]]
  have hW := ConnectionDifference.unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 2 T y
  have hstep := Tensor.CovGrad.Permutation.tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 1 g₀
    (Equiv.swap (0 : Fin 2) 1)
    (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from T.toSection z)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z))
    (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from T.toSection z)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z))
    y (w 0) hW hW
    (fun z => lrTsec_rel (I := I) (M := M) g₀ T hTsymm z)
  conv_lhs => rw [show (show Tensor0SSpace 2 I y from
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
        (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
          T.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y (w 0)) =
    ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      (show Tensor0SSpace 2 I y from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
          (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
            T.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y (w 0)) from hstep]
  rw [show (![w 0, w 2, w 1] : Fin 3 → TangentSpace I y) 0 = w 0 from rfl]
  rw [show Matrix.vecTail (![w 0, w 2, w 1] : Fin 3 → TangentSpace I y) = ![w 2, w 1] from by
    funext k
    fin_cases k <;> rfl]
  rw [show Tensor0SSpace.toModel
      (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (show Tensor0SSpace 2 I y from
          TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
            (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
              T.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y (w 0)))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) y (Matrix.vecTail w i)) =
    Tensor0SSpace.toModel
      (show Tensor0SSpace 2 I y from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 2 (leviCivitaConnection (I := I) g₀)
          (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 2 I z from
            T.toSection z) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) y (w 0))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) y
        (Matrix.vecTail w ((Equiv.swap (0 : Fin 2) 1) i))) from rfl]
  refine congrArg _ ?_
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrCgTsec_rel (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
        (y : M) :
    (show Tensor0SSpace 3 I y from
      (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
    ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 3) 2)
      (show ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace I y) ℝ from
        (show Tensor0SSpace 0 I y →L[ℝ] Tensor0SSpace 3 I y from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) := by
  have h : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) y =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 3) 2)
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) y) := by
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hveta : v = ![v 0, v 1, v 2] := funext fun i => by fin_cases i <;> rfl
    have hveta2 : (fun i => v ((Equiv.swap (1 : Fin 3) 2) i)) = ![v 0, v 2, v 1] :=
      funext fun i => by fin_cases i <;> rfl
    rw [hveta2]
    conv_lhs => rw [hveta]
    have hs := lrCovGradT_argswap (I := I) (M := M) g₀ T hTsymm y
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) y).symm (v i))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hs
    rw [hveta] at hs
    exact hs
  rw [Tensor.CovGrad.UnitModel.unitModel] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma lrICG2_argswap (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (x : M) (a b c d : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c,
          tangentSpaceModelContinuousLinearEquiv (I := I) x d] =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x d,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c] := by
  have hUM : ∀ v : Fin 4 → E,
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)) x
        v :=
    fun v => rfl
  rw [hUM, hUM]
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)) x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![a, b, c, d] : Fin 4 → TangentSpace I x) i)) =
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)) x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![a, b, d, c] : Fin 4 → TangentSpace I x) i))
  rw [lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 3
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x ![a, b, c, d]]
  rw [lrUnitModel_covGrad_eval (I := I) (M := M) g₀ 3
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x ![a, b, d, c]]
  have hW := ConnectionDifference.unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 3
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x
  have hstep := Tensor.CovGrad.Permutation.tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 2 g₀
    (Equiv.swap (1 : Fin 3) 2)
    (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z from
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection z)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z))
    (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z from
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection z)
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z))
    x ((![a, b, c, d] : Fin 4 → TangentSpace I x) 0) hW hW
    (fun z => lrCgTsec_rel (I := I) (M := M) g₀ T hTsymm z)
  conv_lhs => rw [show (show Tensor0SSpace 3 I x from
      TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
        (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection z)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) x
        ((![a, b, c, d] : Fin 4 → TangentSpace I x) 0)) =
    ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 3) 2)
      (show Tensor0SSpace 3 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
          (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection z)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) x
          ((![a, b, c, d] : Fin 4 → TangentSpace I x) 0)) from hstep]
  rw [show ((![a, b, d, c] : Fin 4 → TangentSpace I x) 0) =
    ((![a, b, c, d] : Fin 4 → TangentSpace I x) 0) from rfl]
  rw [show Tensor0SSpace.toModel
      (ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 3) 2)
        (show Tensor0SSpace 3 I x from
          TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
            (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z from
              (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection z)
              (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) x
            ((![a, b, c, d] : Fin 4 → TangentSpace I x) 0)))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (Matrix.vecTail (![a, b, c, d] : Fin 4 → TangentSpace I x) i)) =
    Tensor0SSpace.toModel
      (show Tensor0SSpace 3 I x from
        TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀)
          (fun z : M => (show Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace 3 I z from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T).toSection z)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) z)) x
          ((![a, b, c, d] : Fin 4 → TangentSpace I x) 0))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (Matrix.vecTail (![a, b, c, d] : Fin 4 → TangentSpace I x)
          ((Equiv.swap (1 : Fin 3) 2) i))) from rfl]
  refine congrArg _ ?_
  funext i
  fin_cases i <;> rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma lrCovGradKT_unitModel (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (w0 w1 w2 w3 : TangentSpace I x) :
    Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (linearizedKoszulTensor (I := I) (M := M) g₀ T)) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w1,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w2,
          tangentSpaceModelContinuousLinearEquiv (I := I) x w3] =
      (1 / 2 : ℝ) *
        (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x w3,
              tangentSpaceModelContinuousLinearEquiv (I := I) x w2,
              tangentSpaceModelContinuousLinearEquiv (I := I) x w1]
          + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
                tangentSpaceModelContinuousLinearEquiv (I := I) x w2,
                tangentSpaceModelContinuousLinearEquiv (I := I) x w3,
                tangentSpaceModelContinuousLinearEquiv (I := I) x w1]
          - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
                tangentSpaceModelContinuousLinearEquiv (I := I) x w1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x w3,
                tangentSpaceModelContinuousLinearEquiv (I := I) x w2]) := by
  have hUM : ∀ v : Fin 4 → E,
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x v =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3 (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T)) x
        v :=
    fun v => rfl
  rw [hUM, hUM, hUM]
  rw [linearizedKoszulTensor, CovariantGradient.covGrad_smul, covGrad_sub, CovariantGradient.covGrad_add]
  rw [Tensor.CovGrad.unitModel_smul]
  rw [smul_apply, smul_eq_mul]
  rw [Tensor.CovGrad.unitModel_sub, sub_apply, Tensor.CovGrad.unitModel_add, add_apply]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w1,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w2,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w3] : Fin 4 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![w0, w1, w2, w3] : Fin 4 → TangentSpace I x) i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [lrCovGrad_ddc_unitModel (I := I) (M := M) g₀ (Equiv.swap (0 : Fin 3) 2)
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x ![w0, w1, w2, w3],
    lrCovGrad_ddc_unitModel (I := I) (M := M) g₀ (finRotate 3)
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x ![w0, w1, w2, w3],
    lrCovGrad_ddc_unitModel (I := I) (M := M) g₀ (Equiv.swap (1 : Fin 3) 2)
      (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 T) x ![w0, w1, w2, w3]]
  rw [show (Fin.cons ((![w0, w1, w2, w3] : Fin 4 → TangentSpace I x) 0)
      (fun j => Matrix.vecTail (![w0, w1, w2, w3] : Fin 4 → TangentSpace I x)
        ((Equiv.swap (0 : Fin 3) 2) j)) : Fin 4 → TangentSpace I x) =
    ![w0, w3, w2, w1] from by
    funext k
    fin_cases k <;> rfl]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w3,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w2,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w1] : Fin 4 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![w0, w3, w2, w1] : Fin 4 → TangentSpace I x) i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w2,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w3,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w1] : Fin 4 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![w0, w2, w3, w1] : Fin 4 → TangentSpace I x) i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x w0,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w1,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w3,
      tangentSpaceModelContinuousLinearEquiv (I := I) x w2] : Fin 4 → E) =
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((![w0, w1, w3, w2] : Fin 4 → TangentSpace I x) i)) from by
      funext i
      fin_cases i <;> rfl]
  rw [show (Fin.cons ((![w0, w1, w2, w3] : Fin 4 → TangentSpace I x) 0)
      (fun j => Matrix.vecTail (![w0, w1, w2, w3] : Fin 4 → TangentSpace I x)
        ((finRotate 3) j)) : Fin 4 → TangentSpace I x) =
    ![w0, w2, w3, w1] from by
    funext k
    fin_cases k <;> rfl]
  rw [show (Fin.cons ((![w0, w1, w2, w3] : Fin 4 → TangentSpace I x) 0)
      (fun j => Matrix.vecTail (![w0, w1, w2, w3] : Fin 4 → TangentSpace I x)
        ((Equiv.swap (1 : Fin 3) 2) j)) : Fin 4 → TangentSpace I x) =
    ![w0, w1, w3, w2] from by
    funext k
    fin_cases k <;> rfl]

def deTurckLieCovariantDerivativeRemainderTensor
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (s : ℝ) : SmoothCcTensor g₀ 0 4 :=
  (-(s / 2) : ℝ) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ T
    - connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem deTurckLieCovariantDerivativeRemainderTensor_eq
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (s : ℝ) :
    deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδ hδZ s =
      (-(s / 2) : ℝ) • riemannCurvatureCoefficientField (I := I) (M := M) g₀ T
        - connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) :=
  rfl

omit [SigmaCompactSpace M] in
private theorem lrSummand (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) (v0 v1 pf qf : TangentSpace I x) :
    ((metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
        (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x v0 pf qf) v1
      + (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s).inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x v1 pf qf) v0)
      + s * ((1 / 2 : ℝ) *
          (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
                tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
                tangentSpaceModelContinuousLinearEquiv (I := I) x qf]
            + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x qf,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x pf])
        - (1 / 2 : ℝ) *
          (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
                tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
                tangentSpaceModelContinuousLinearEquiv (I := I) x qf,
                tangentSpaceModelContinuousLinearEquiv (I := I) x v1]
            + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x qf,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x v1])
        - (1 / 2 : ℝ) *
          (Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
                tangentSpaceModelContinuousLinearEquiv (I := I) x qf,
                tangentSpaceModelContinuousLinearEquiv (I := I) x v0]
            + Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T) x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x qf,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
                  tangentSpaceModelContinuousLinearEquiv (I := I) x v0])) =
      Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδ hδZ s) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
          tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
          tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
          tangentSpaceModelContinuousLinearEquiv (I := I) x qf] := by
  classical
  have hR4 : Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδ hδZ s) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
        tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
        tangentSpaceModelContinuousLinearEquiv (I := I) x qf] =
      (-(s / 2) : ℝ) * Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
        (riemannCurvatureCoefficientField (I := I) (M := M) g₀ T) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
            tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
            tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
            tangentSpaceModelContinuousLinearEquiv (I := I) x qf]
        - Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
            (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
              tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
              tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
              tangentSpaceModelContinuousLinearEquiv (I := I) x qf] := by
    rw [deTurckLieCovariantDerivativeRemainderTensor, Tensor.CovGrad.unitModel_sub, sub_apply, Tensor.CovGrad.unitModel_smul,
      smul_apply, smul_eq_mul]
  have hquad := lrQuadF_unitModel_apply (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) x ![v0, v1, pf, qf]
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (connectionDifferenceQuadraticCurvatureTerm (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s)) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
        tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
        tangentSpaceModelContinuousLinearEquiv (I := I) x qf] = _ at hquad
  have hcurv := lrCurvF_unitModel_apply (I := I) (M := M) g₀ T x ![v0, v1, pf, qf]
  change Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
      (riemannCurvatureCoefficientField (I := I) (M := M) g₀ T) x
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x v0,
        tangentSpaceModelContinuousLinearEquiv (I := I) x v1,
        tangentSpaceModelContinuousLinearEquiv (I := I) x pf,
        tangentSpaceModelContinuousLinearEquiv (I := I) x qf] = _ at hcurv
  rw [hR4, hquad, hcurv]
  rw [lrKernel_inner (I := I) (M := M) g₀ T hδ_lt hδ hδZ hTsymm hs x v0 v1 pf qf,
    lrKernel_inner (I := I) (M := M) g₀ T hδ_lt hδ hδZ hTsymm hs x v1 v0 pf qf]
  rw [lrCovGradKT_unitModel (I := I) (M := M) g₀ T x v0 v1 pf qf,
    lrCovGradKT_unitModel (I := I) (M := M) g₀ T x v1 v0 pf qf]
  have hswap := lrICG2_argswap (I := I) (M := M) g₀ T hTsymm x v1 v0 pf qf
  have hric := lrRIC (I := I) (M := M) g₀ T x v0 v1 pf qf
  have hcs1 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x pf
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x qf v0) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x qf v0)
        pf :=
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x pf
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x qf v0)
  have hcs2 : DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x pf
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x qf v1) =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x qf v1)
        pf :=
    DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x pf
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x qf v1)
  rw [hcs1, hcs2]
  have hqswap : ∀ u w z : TangentSpace I x,
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x u w =
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x w u :=
    fun u w _ => DifferentialGeometry.Geometry.Metric.DeTurck.ConnectionDifference.connectionDifference_symm (I := I)
      (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ x u w
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  linear_combination (s / 2) * hric + (s / 2) * hswap

private lemma lrPairTraceSummand (s d a u₁ u₂ u₃ u₄ u₅ u₆ r : ℝ)
    (h : a + s * ((1 / 2 : ℝ) * (u₅ + u₆) - (1 / 2 : ℝ) * (u₁ + u₂) -
      (1 / 2 : ℝ) * (u₃ + u₄)) = r) :
    d * r = a * d + s * ((-1 : ℝ) * ((1 / 2 : ℝ) * (d * u₁ + d * u₂)) +
      ((-1 : ℝ) * ((1 / 2 : ℝ) * (d * u₃ + d * u₄)) +
        (1 : ℝ) * ((1 / 2 : ℝ) * (d * u₅ + d * u₆)))) := by
  rw [← h]
  ring

omit [SigmaCompactSpace M] in
theorem lrTerm_sub_family_eq_pairTrace (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀
      - deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M) g₀ T hδ hδZ
        ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
          Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1,
          Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
        ![(-1 : ℝ), -1, 1] s =
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδ hδZ s))) := by
  classical
  let gm := metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s
  let J := CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 T
  let R := deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδ hδZ s
  let trace (X : SmoothCcTensor g₀ 0 4) : SmoothCcTensor g₀ 2 2 :=
    OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
      (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀ gm)
      (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 TensorHilbert.DeTurckLie.Kernel.pairTraceSlotPermutation
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2 X))
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  let frame := smoothOrthoFrame (I := I) gm x
  apply ContinuousLinearMap.ext
  intro D
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  let weight (a b : Fin (Module.finrank ℝ E)) : ℝ :=
    Tensor0SSpace.toModel D ![(frame a x : E), (frame b x : E)]
  let second := Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 J x
  let remainder := Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4 R x
  have hsmul_desc : ∀ (c : ℝ) (F : SmoothCcTensor g₀ 2 2),
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          ((c • F).toSection x)) D) v =
      c * Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (F.toSection x)) D) v := by
    intro c F
    rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((c • F).toSection x)) =
        c • (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          (F.toSection x)) from by
      rw [show (c • F).toSection x = c • F.toSection x from by
        rw [SmoothCcTensor.toSection_smul]; rfl]
      ]
    rw [smul_apply, Tensor0SSpace.toModel_smul,
      smul_apply, smul_eq_mul]
  have hadd_desc : ∀ (F G : SmoothCcTensor g₀ 2 2),
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          ((F + G).toSection x)) D) v =
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
            (F.toSection x)) D) v
        + Tensor0SSpace.toModel
            ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
              (G.toSection x)) D) v := by
    intro F G
    rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((F + G).toSection x)) =
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from (F.toSection x))
          + (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from (G.toSection x)) from by
      rw [show (F + G).toSection x = F.toSection x + G.toSection x from by
        rw [SmoothCcTensor.toSection_add]; rfl]
      ]
    rw [add_apply, Tensor0SSpace.toModel_add, add_apply]
  have hsub_desc : ∀ (F G : SmoothCcTensor g₀ 2 2),
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
          ((F - G).toSection x)) D) v =
      Tensor0SSpace.toModel
          ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
            (F.toSection x)) D) v
        - Tensor0SSpace.toModel
            ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
              (G.toSection x)) D) v := by
    intro F G
    rw [show (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((F - G).toSection x)) =
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from (F.toSection x))
          - (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from (G.toSection x)) from by
      rw [show (F - G).toSection x = F.toSection x - G.toSection x from by
        rw [SmoothCcTensor.toSection_sub]; rfl]
      ]
    rw [sub_apply, Tensor0SSpace.toModel_sub, sub_apply]
  have hARM : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
          gm g₀).toSection x)) D) v =
      (-1 : ℝ) * ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (gm.inner x
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 0)
              (frame a x)
              (frame b x))
            (v 1) +
          gm.inner x
            (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 1)
              (frame a x)
              (frame b x))
            (v 0)) *
          weight a b := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        ((deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
          gm g₀).toSection x)) D) =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) gm g₀ x D from rfl]
    rw [show (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) gm g₀ x :
        Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x) =
      Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivBiContrFibFixedFrame (I := I) gm g₀
        (frame) x from rfl]
    exact Tensor.CovGrad.RicciDeTurck.SectionDifference.deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel (I := I)
      gm g₀
      (frame) x D v
  have hfield : deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M) g₀ T hδ hδZ
      ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
        Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1,
        Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
      ![(-1 : ℝ), -1, 1] s =
      s • ((-1 : ℝ) • ((1 / 2 : ℝ) •
          (trace (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                    ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                    (J))
            + trace (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                    (((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
                        (Equiv.swap (0 : Fin 4) 1)).trans
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                    (J))))
        + (-1 : ℝ) • ((1 / 2 : ℝ) •
          (trace (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                    ((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                        Equiv.swap (0 : Fin 4) 1).trans
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                    (J))
            + trace (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                    (((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                          Equiv.swap (0 : Fin 4) 1).trans
                        (Equiv.swap (0 : Fin 4) 1)).trans
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                    (J))))
        + (1 : ℝ) • ((1 / 2 : ℝ) •
          (trace (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                    ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                    (J))
            + trace (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                    (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
                        (Equiv.swap (0 : Fin 4) 1)).trans
                      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                    (J))))) := by
    rw [deTurckLieCovariantDerivativeDecompositionPairTraceFamily, Fin.sum_univ_three]
    rfl
  rw [hfield]
  simp only [hsub_desc, hsmul_desc, hadd_desc]
  rw [hARM]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
      gm
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
        ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
        (J)) x D v,
    palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
      gm
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
        (((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
            (Equiv.swap (0 : Fin 4) 1)).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
        (J)) x D v,
    palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
      gm
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
        ((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
            Equiv.swap (0 : Fin 4) 1).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
        (J)) x D v,
    palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
      gm
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
        (((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
              Equiv.swap (0 : Fin 4) 1).trans
            (Equiv.swap (0 : Fin 4) 1)).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
        (J)) x D v,
    palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
      gm
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
        ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
        (J)) x D v,
    palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
      gm
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
        (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
            (Equiv.swap (0 : Fin 4) 1)).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
        (J)) x D v]
  rw [palatiniPairTraceOp_apply_toModel (I := I) (M := M) g₀
    gm
    (R) x D v]
  rw [show (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      (gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 0)
            (frame a x)
            (frame b x))
          (v 1) +
        gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 1)
            (frame a x)
            (frame b x))
          (v 0)) *
        weight a b) =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
      (gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 0)
            (frame a x)
            (frame b x))
          (v 1) +
        gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 1)
            (frame a x)
            (frame b x))
          (v 0)) *
        weight a b
    from Finset.sum_comm]
  have hpoint : ∀ (b : Fin (Module.finrank ℝ E)) (a : Fin (Module.finrank ℝ E)),
      weight a b *
        remainder
          ![v 0, v 1,
            (frame a x : E),
            (frame b x : E)] =
      (gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 0)
            (frame a x)
            (frame b x))
          (v 1) +
        gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 1)
            (frame a x)
            (frame b x))
          (v 0)) *
        weight a b
      + s * ((-1 : ℝ) * ((1 / 2 : ℝ) *
          (weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]
          + weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
                    (Equiv.swap (0 : Fin 4) 1)).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]))
        + ((-1 : ℝ) * ((1 / 2 : ℝ) *
          (weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                ((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                    Equiv.swap (0 : Fin 4) 1).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]
          + weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                      Equiv.swap (0 : Fin 4) 1).trans
                    (Equiv.swap (0 : Fin 4) 1)).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]))
        + (1 : ℝ) * ((1 / 2 : ℝ) *
          (weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]
          + weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
                    (Equiv.swap (0 : Fin 4) 1)).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x :
                  E)])))) := by
    intro b a
    have hddc : ∀ (σ : Equiv.Perm (Fin 4)) (m : Fin 4 → E),
        Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
          (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀ σ (J)) x
          m =
        second
          (fun i => m (σ i)) := by
      intro σ m
      rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel, ContinuousMultilinearMap.domDomCongr_apply]
    rw [hddc, hddc, hddc, hddc, hddc, hddc]
    rw [show (fun i => (![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] :
        Fin 4 → E)
        (((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) i)) =
      ![v 0,
        (frame a x : E),
        (frame b x : E),
        v 1] from by
      funext i
      fin_cases i <;> rfl]
    rw [show (fun i => (![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] :
        Fin 4 → E)
        ((((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
            (Equiv.swap (0 : Fin 4) 1)).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) i)) =
      ![v 0,
        (frame b x : E),
        (frame a x : E),
        v 1] from by
      funext i
      fin_cases i <;> rfl]
    rw [show (fun i => (![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] :
        Fin 4 → E)
        (((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
            Equiv.swap (0 : Fin 4) 1).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) i)) =
      ![v 1,
        (frame a x : E),
        (frame b x : E),
        v 0] from by
      funext i
      fin_cases i <;> rfl]
    rw [show (fun i => (![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] :
        Fin 4 → E)
        ((((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
              Equiv.swap (0 : Fin 4) 1).trans
            (Equiv.swap (0 : Fin 4) 1)).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) i)) =
      ![v 1,
        (frame b x : E),
        (frame a x : E),
        v 0] from by
      funext i
      fin_cases i <;> rfl]
    rw [show (fun i => (![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] :
        Fin 4 → E)
        (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) i)) =
      ![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] from by
      funext i
      fin_cases i <;> rfl]
    rw [show (fun i => (![v 0, v 1,
        (frame a x : E),
        (frame b x : E)] :
        Fin 4 → E)
        ((((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
            (Equiv.swap (0 : Fin 4) 1)).trans
          (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) i)) =
      ![v 0, v 1,
        (frame b x : E),
        (frame a x : E)] from by
      funext i
      fin_cases i <;> rfl]
    have hsummand := lrSummand (I := I) (M := M) g₀ T hδ_lt hδ hδZ hTsymm hs x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))
      (frame a x)
      (frame b x)
    simp only [ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceModelContinuousLinearEquiv_apply] at hsummand
    simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply] at hsummand
    exact lrPairTraceSummand s (weight a b) _ _ _ _ _ _ _ _ hsummand
  simp only [tangentSpaceModelContinuousLinearEquiv_apply]
  rw [show (∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
      weight a b *
        remainder
          ![v 0, v 1,
            (frame a x : E),
            (frame b x : E)]) =
      ∑ b : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        ((gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 0)
            (frame a x)
            (frame b x))
          (v 1) +
        gm.inner x
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.connectionDifferenceCovDerivOp (I := I) gm g₀ x (v 1)
            (frame a x)
            (frame b x))
          (v 0)) *
        weight a b
      + s * ((-1 : ℝ) * ((1 / 2 : ℝ) *
          (weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                ((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]
          + weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2).trans
                    (Equiv.swap (0 : Fin 4) 1)).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]))
        + ((-1 : ℝ) * ((1 / 2 : ℝ) *
          (weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                ((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                    Equiv.swap (0 : Fin 4) 1).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]
          + weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (((Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
                      Equiv.swap (0 : Fin 4) 1).trans
                    (Equiv.swap (0 : Fin 4) 1)).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]))
        + (1 : ℝ) * ((1 / 2 : ℝ) *
          (weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)]
          + weight a b *
            Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g₀ 4
              (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g₀
                (((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3).trans
                    (Equiv.swap (0 : Fin 4) 1)).trans
                  (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3))
                (J)) x
              ![v 0, v 1,
                (frame a x : E),
                (frame b x : E)])))))
    from Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => hpoint b a]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [neg_mul, one_mul, neg_add, sub_eq_add_neg, add_assoc]
  rfl

omit [SigmaCompactSpace M] in
theorem lieCov_residual (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδZ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀
      (TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w =
        smoothCcTensorBilinForm (I := I) g₀ T x w v)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    deTurckLieConnectionDifferenceDerivCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s) g₀ -
      deTurckLieCovariantDerivativeDecompositionPairTraceFamily (I := I) (M := M)
        g₀ T hδ hδZ
          ![Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2,
            Equiv.swap (2 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 *
              Equiv.swap (0 : Fin 4) 1,
            Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3]
          ![(-1 : ℝ), -1, 1] s =
      (-1 : ℝ) • OperatorField.ccOperatorFieldComp (I := I) (M := M) g₀ 2 6 2
        (cometricDoublePairTraceCoefficient (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T 0 hδ hδZ s))
        (Tensor.rsDomDomCongrSection (I := I) (M := M) g₀ 2 6 deTurckLieCovariantDerivativePairTracePermutation
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g₀ 0 4 2
            (deTurckLieCovariantDerivativeRemainderTensor (I := I) (M := M) g₀ T hδ hδZ s))) := by
  simpa only [cometricDoublePairTraceCoefficient, deTurckLieCovariantDerivativePairTracePermutation, deTurckLieCovariantDerivativeRemainderTensor] using
    lrTerm_sub_family_eq_pairTrace (I := I) (M := M)
      g₀ T hδ_lt hδ hδZ hTsymm hs




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end

module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Bridge.Cross
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightLimit
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.CovariantComponentBound

@[expose] public section

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.CovChartMetricGramInv
open DifferentialGeometry.Analysis.Elliptic.Operator

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentRaw_prependCovGradSlot
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin (s + 1) → Fin (Module.finrank ℝ E))
    {b : M} (hb : b ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r (s + 1)
        (CovGrad.Bridge.prependCovGradSlot (I := I) (M := M) g r s ζ S) α Idx Jdx b =
      mvfderiv (I := I) (ζ : M → ℝ) b
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (Jdx 0) b) *
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx
          (Matrix.vecTail Jdx) b := by
  classical
  let : TopologicalSpace (TotalSpace (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y)) := tensor0SBundleTopology r
  let : TopologicalSpace (TotalSpace (Tensor0SModel (s + 1) ℝ E)
      (fun y : M => Tensor0SSpace (s + 1) I y)) := tensor0SBundleTopology (s + 1)
  let : TopologicalSpace (TotalSpace (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y)) :=
    tensorRSBundleTopology r (s + 1)
  let : FiberBundle (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y) :=
    tensorRSBundleFiber r (s + 1)
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hb
  have hb_baseS1 : b ∈ (trivializationAt (TensorRSModel r (s + 1) ℝ E)
      (fun y : M => TensorRSSpace r (s + 1) I y) α).baseSet := by
    change b ∈ ((trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel (s + 1) ℝ E)
        (fun y : M => Tensor0SSpace (s + 1) I y) α).baseSet)
    exact ⟨hb_base, hb_base⟩
  set Φ : TangentSpace I b →L[ℝ] TensorRSSpace r s I b :=
    (mvfderiv (I := I) (ζ : M → ℝ) b).smulRight (S.toSection b) with hΦ_def
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
  unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj
  rw [CovGrad.Bridge.prependCovGradSlot_toSection_apply (I := I) (M := M) g r s ζ S b]
  rw [show ((mvfderiv (I := I) (ζ : M → ℝ) b).smulRight (S.toSection b)) = Φ
    from rfl]
  rw [Bundle.Trivialization.continuousLinearMapAt_apply,
    (trivializationAt (TensorRSModel r (s + 1) ℝ E)
        (fun y : M => TensorRSSpace r (s + 1) I y) α).coe_linearMapAt_of_mem
      (R := ℝ) hb_baseS1]
  beta_reduce
  rw [Reindexing.covGradBundleEquiv_trivializationAt_eq (I := I) (M := M) r s α hb_base Φ]
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentProjection_apply,
    Reindexing.covGradModelEquiv_apply (E := E) r s]
  rw [hom_trivializationAt,
    Bundle.Trivialization.continuousLinearMap_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have hsymmL : (trivializationAt E (TangentSpace I) α).symmL ℝ b
      ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (Jdx 0)) =
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (Jdx 0) b := rfl
  rw [hsymmL]
  rw [hΦ_def, ContinuousLinearMap.smulRight_apply]
  rw [ContinuousLinearMap.map_smul, smul_apply,
    smul_apply, smul_eq_mul]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma mvfderiv_chartBasisVecFiber_eq_euclidPartial
    (ζ : C^∞⟮I, M; ℝ⟯) (α : M)
    (m : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    mvfderiv (I := I) (ζ : M → ℝ)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m (Integration.Measure.Chart.chartPushedRaw I α (ζ : M → ℝ)) y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hb_chart : b ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]; exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  rw [DifferentialGeometry.Analysis.Calculus.Manifold.mvfderiv_apply_scalar (I := I) (ζ : M → ℝ)
    (x := b) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b)]
  rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt (I := I) α
    (ζ.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
    hb_chart hb_int m]
  exact Calculus.Manifold.partialDeriv_scalarOnE_eq_euclidPartial_chartPushedRaw (I := I) (M := M)
    (ζ : M → ℝ) α m hy

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private lemma tensorCovDerivAt_sum_smul_dir
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (b : M)
    (c : Fin (Module.finrank ℝ E) → ℝ) (v : Fin (Module.finrank ℝ E) → E) :
    CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b
        (∑ m : Fin (Module.finrank ℝ E), c m • v m) =
      ∑ m : Fin (Module.finrank ℝ E),
        c m • CovariantGradient.tensorCovDerivAt (I := I) (M := M) g r s S b (v m) := by
  classical
  simp only [CovariantGradient.tensorCovDerivAt_def, map_sum, map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivCLM_sum (r s : ℕ) (α b : M) {ι : Type*} (t : Finset ι)
    (u : ι → TensorRSSpace r s I b) :
    (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b
        (∑ i ∈ t, u i) =
      ∑ i ∈ t, (trivializationAt (TensorRSModel r s ℝ E)
          (fun y : M => TensorRSSpace r s I y) α).continuousLinearMapAt ℝ b (u i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ContinuousLinearMap.map_zero]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ContinuousLinearMap.map_add, ih]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorChartComponentProjection_sum (r s : ℕ)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {ι : Type*} (t : Finset ι) (u : ι → TensorRSModel r s ℝ E) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx (∑ i ∈ t, u i) =
      ∑ i ∈ t, DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx (u i) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ContinuousLinearMap.map_zero]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ContinuousLinearMap.map_add, ih]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_covDerivAlongGrad
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (ζ : C^∞⟮I, M; ℝ⟯) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Cross.covDerivAlongGrad (I := I) (M := M) g r s S ζ) α Idx Jdx
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      ∑ m : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α (ζ : M → ℝ) m
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx))
              y +
            Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s S α m Idx Jdx y) := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
    ChartPartial.chartBasePoint_mem_chartLeviCivitaGoodSet (I := I) (M := M) α hy
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]; exact hb_chart
  have hy_pre : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M)] at hy
    exact hy
  have hphi_b : extChartAt I α b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]; exact (extChartAt I α).right_inv hy_pre
  have hb_int :
      extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) := by
    rw [hphi_b, (isOpen_extChartAt_target (I := I) α).interior_eq]
    exact hy_pre
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
  unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj
  rw [EigenvectorWeakSolution.Cross.covDerivAlongGrad_toSection_apply (I := I) (M := M) g r s S ζ b]
  have hgrad : gradFun (I := I) g (ζ : M → ℝ) b =
      ∑ m : Fin (Module.finrank ℝ E),
        gradChartCoeff (I := I) g α (ζ : M → ℝ) m b •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b := by
    rw [← gradChartLocal_eq_gradFun (I := I) g α
      (ζ.contMDiff.mdifferentiable (by norm_num)).mdifferentiableAt
      hb_base hb_int]
    rfl
  have hgradModel :
      tangentSpaceModelContinuousLinearEquiv (I := I) b
          (gradFun (I := I) g (ζ : M → ℝ) b) =
        ∑ m : Fin (Module.finrank ℝ E),
          gradChartCoeff (I := I) g α (ζ : M → ℝ) m b •
            tangentSpaceModelContinuousLinearEquiv (I := I) b
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b) := by
    rw [hgrad, map_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_smul]
  rw [hgradModel]
  rw [tensorCovDerivAt_sum_smul_dir (I := I) (M := M) g r s S b
    (fun m => gradChartCoeff (I := I) g α (ζ : M → ℝ) m b)
    (fun m => tangentSpaceModelContinuousLinearEquiv (I := I) b
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m b))]
  rw [tensorTrivCLM_sum (I := I) (M := M), tensorChartComponentProjection_sum (E := E)]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul]
  congr 1
  rw [Elliptic.TensorRegularity.CovDeriv.tensorCovDerivAt_eq_chartTensorRSCovariantDerivative (I := I) (M := M)
    g r s S α m hb_good]
  exact DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.covDerivComponent_eq_euclidPartial_add_lowerOrder (I := I) (M := M)
    g r s S α m Idx Jdx hy

noncomputable def crossLeftTestCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r (s + 1)) : EuclN → ℝ :=
  fun y =>
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) (Q.2 0)
        (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      covChartMetricGramInv (I := I) (M := M) g r s α y
        (Q.1, Matrix.vecTail Q.2) P₀

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma crossLeftTestCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r (s + 1)) (y : EuclN) :
    crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y =
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) (Q.2 0)
          (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
        covChartMetricGramInv (I := I) (M := M) g r s α y
          (Q.1, Matrix.vecTail Q.2) P₀ := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem crossLeftTestCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r (s + 1)) :
    ContDiffOn ℝ ∞ (crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  have hbump : ContDiffOn ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α) :=
    Elliptic.TensorRegularity.DirichletForm.chartPushedRaw_bump_contDiffOn (I := I) (M := M) α
      (chartAtlasPOU I M α).contMDiff.contMDiffOn
  have hpartial : ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) (Q.2 0)
        (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)))
      (chartTargetEuclid (I := I) (M := M) α) :=
    Elliptic.TensorRegularity.WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α (Q.2 0) hbump
  have hGinv : ContDiffOn ℝ ∞
      (fun y : EuclN => covChartMetricGramInv (I := I) (M := M) g r s α y
        (Q.1, Matrix.vecTail Q.2) P₀)
      (chartTargetEuclid (I := I) (M := M) α) :=
    Elliptic.TensorRegularity.DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α
      (Q.1, Matrix.vecTail Q.2) P₀
  exact hpartial.mul hGinv

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponentEuclid_prependCovGradSlot_rotatedTestSection_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r (s + 1)) :
    Set.EqOn
      (Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r (s + 1)
        (CovGrad.Bridge.prependCovGradSlot (I := I) (M := M) g r s (chartAtlasPOU I M α)
          (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt))
        α Q)
      (fun y => crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y *
        Integration.Measure.Chart.chartPushedRaw I α χ y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r (s + 1)
    (CovGrad.Bridge.prependCovGradSlot (I := I) (M := M) g r s (chartAtlasPOU I M α)
      (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)) α Q hy]
  have hb_chart : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
      (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [tensorChartComponentRaw_prependCovGradSlot (I := I) (M := M) g r s
    (chartAtlasPOU I M α)
    (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α Q.1 Q.2
    hb_chart]
  rw [show DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
        (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α Q.1
        (Matrix.vecTail Q.2)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
        (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α
        (Q.1, Matrix.vecTail Q.2).1 (Q.1, Matrix.vecTail Q.2).2
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) from rfl]
  rw [Elliptic.TensorRegularity.DirichletForm.rotatedTestSection_chartComp (I := I) (M := M) g r s α P₀ hχs hχt
    (Q.1, Matrix.vecTail Q.2) hy]
  rw [mvfderiv_chartBasisVecFiber_eq_euclidPartial (I := I) (M := M)
    (chartAtlasPOU I M α) α (Q.2 0) hy]
  simp only [crossLeftTestCoeff_def]
  ring

noncomputable def gradChartCoeffEuclid
    (g : SmoothRiemannianMetric I M) (α : M) (ζ : M → ℝ)
    (m : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    ∑ j : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α m j y *
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) j (Integration.Measure.Chart.chartPushedRaw I α ζ) y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem gradChartCoeff_eq_gradChartCoeffEuclid
    (g : SmoothRiemannianMetric I M) (α : M) (ζ : M → ℝ)
    (m : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    gradChartCoeff (I := I) g α ζ m
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      gradChartCoeffEuclid (I := I) (M := M) g α ζ m y := by
  classical
  rw [gradChartCoeff_def, gradChartCoeffEuclid]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [show chartInvGramMatrix (I := I) g α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) m j =
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α m j y from by
    rw [DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_def, chartInvGramOnE_def]]
  rw [Calculus.Manifold.partialDeriv_scalarOnE_eq_euclidPartial_chartPushedRaw (I := I) (M := M) ζ α j hy]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem gradChartCoeffEuclid_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    {ζ : M → ℝ} (hζ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ζ (chartAt H α).source)
    (m : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (gradChartCoeffEuclid (I := I) (M := M) g α ζ m)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hbump : ContDiffOn ℝ ∞ (Integration.Measure.Chart.chartPushedRaw I α ζ)
      (chartTargetEuclid (I := I) (M := M) α) :=
    Elliptic.TensorRegularity.DirichletForm.chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hζ
  refine ContDiffOn.sum (fun j _ => ?_)
  exact (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) (M := M) g α m j).mul
    (Elliptic.TensorRegularity.WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α j hbump)

noncomputable def crossRightTestGradCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    gradChartCoeffEuclid (I := I) (M := M) g α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) l y *
      Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀ y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma crossRightTestGradCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    crossRightTestGradCoeff (I := I) (M := M) g r s α P₀ Q l y =
      gradChartCoeffEuclid (I := I) (M := M) g α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) l y *
        Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀ y := rfl

noncomputable def crossRightTestValueCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ m : Fin (Module.finrank ℝ E),
      gradChartCoeffEuclid (I := I) (M := M) g α
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m y *
        (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
            (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
          Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ m Q y)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma crossRightTestValueCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s) (y : EuclN) :
    crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y =
      ∑ m : Fin (Module.finrank ℝ E),
        gradChartCoeffEuclid (I := I) (M := M) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m y *
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
            Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ m Q y) := rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem crossRightTestGradCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (crossRightTestGradCoeff (I := I) (M := M) g r s α P₀ Q l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (gradChartCoeffEuclid_contDiffOn (I := I) (M := M) g α
      (chartAtlasPOU I M α).contMDiff.contMDiffOn l).mul
    (Elliptic.TensorRegularity.DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem crossRightTestValueCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s) (Q : CompIdx E r s) :
    ContDiffOn ℝ ∞ (crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.sum (fun m _ => ?_)
  have hgrad : ContDiffOn ℝ ∞
      (gradChartCoeffEuclid (I := I) (M := M) g α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m)
      (chartTargetEuclid (I := I) (M := M) α) :=
    gradChartCoeffEuclid_contDiffOn (I := I) (M := M) g α
      (chartAtlasPOU I M α).contMDiff.contMDiffOn m
  have hGinvPartial : ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
        (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀))
      (chartTargetEuclid (I := I) (M := M) α) :=
    Elliptic.TensorRegularity.WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α m
      (Elliptic.TensorRegularity.DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀)
  have hLO : ContDiffOn ℝ ∞
      (Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ m Q)
      (chartTargetEuclid (I := I) (M := M) α) :=
    Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff_contDiffOn (I := I) (M := M) g r s α P₀ m Q
  exact hgrad.mul (hGinvPartial.add hLO)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponentEuclid_covDerivAlongGrad_rotatedTestSection_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : CompIdx E r s) :
    Set.EqOn
      (Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Cross.covDerivAlongGrad (I := I) (M := M) g r s
          (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
          (chartAtlasPOU I M α))
        α Q)
      (fun y => crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
          Integration.Measure.Chart.chartPushedRaw I α χ y +
        ∑ l : Fin (Module.finrank ℝ E),
          crossRightTestGradCoeff (I := I) (M := M) g r s α P₀ Q l y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (Integration.Measure.Chart.chartPushedRaw I α χ) y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  intro y hy
  rw [Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s
    (EigenvectorWeakSolution.Cross.covDerivAlongGrad (I := I) (M := M) g r s
      (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
      (chartAtlasPOU I M α)) α Q hy]
  rw [tensorChartComponentRaw_covDerivAlongGrad (I := I) (M := M) g r s
    (chartAtlasPOU I M α)
    (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α Q.1 Q.2 hy]
  have hterm : ∀ m : Fin (Module.finrank ℝ E),
      gradChartCoeff (I := I) g α
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) *
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
              (Integration.Measure.Chart.chartPushedRaw I α
                (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                  (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α
                  Q.1 Q.2)) y +
            Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
              (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
              α m Q.1 Q.2 y) =
        gradChartCoeffEuclid (I := I) (M := M) g α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m y *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m
                (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
              Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ m Q y) *
          Integration.Measure.Chart.chartPushedRaw I α χ y +
        gradChartCoeffEuclid (I := I) (M := M) g α
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m y *
            Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀ y *
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) m (Integration.Measure.Chart.chartPushedRaw I α χ) y := by
    intro m
    rw [gradChartCoeff_eq_gradChartCoeffEuclid (I := I) (M := M) g α
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m hy]
    rw [show DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
          (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α Q.1 Q.2 =
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
          (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α
          Q.1 Q.2 from rfl]
    rw [Elliptic.TensorRegularity.DirichletForm.euclidPartial_chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
      g r s α P₀ hχs hχt Q m hy]
    rw [Elliptic.TensorRegularity.WeakSolution.covDerivLowerOrderTerm_rotatedTestSection_eq (I := I) (M := M)
      g r s α P₀ hχs hχt m Q hy]
    ring
  rw [Finset.sum_congr rfl (fun m _ => hterm m)]
  rw [Finset.sum_add_distrib]
  simp only [crossRightTestValueCoeff_def, crossRightTestGradCoeff_def,
    Finset.sum_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponentEuclid_prependCovGradSlot_rotatedTestSection_chartTestPullback_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (Q : CompIdx E r (s + 1)) :
    Set.EqOn
      (Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r (s + 1)
        (CovGrad.Bridge.prependCovGradSlot (I := I) (M := M) g r s (chartAtlasPOU I M α)
          (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀
            (chartTestPullback (I := I) (M := M) α ψ)
            (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_contMDiffOn (I := I) (M := M) α hψ)
            (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_tsupport_subset_source (I := I) (M := M) α
              hψ_cs hψ_support)))
        α Q)
      (fun y => crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y * ψ y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [tensorComponentEuclid_prependCovGradSlot_rotatedTestSection_eqOn
    (I := I) (M := M) g r s α P₀
    (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_contMDiffOn (I := I) (M := M) α hψ)
    (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_tsupport_subset_source (I := I) (M := M) α hψ_cs hψ_support)
    Q hy]
  beta_reduce
  rw [Elliptic.TensorRegularity.WeakSolution.chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α ψ hy]

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponentEuclid_covDerivAlongGrad_rotatedTestSection_chartTestPullback_eqOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : CompIdx E r s)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (Q : CompIdx E r s) :
    Set.EqOn
      (Elliptic.TensorRegularity.WeakSolution.tensorComponentEuclid (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Cross.covDerivAlongGrad (I := I) (M := M) g r s
          (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀
            (chartTestPullback (I := I) (M := M) α ψ)
            (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_contMDiffOn (I := I) (M := M) α hψ)
            (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_tsupport_subset_source (I := I) (M := M) α
              hψ_cs hψ_support))
          (chartAtlasPOU I M α))
        α Q)
      (fun y => crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
          ψ y +
        ∑ l : Fin (Module.finrank ℝ E),
          crossRightTestGradCoeff (I := I) (M := M) g r s α P₀ Q l y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l ψ y)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [tensorComponentEuclid_covDerivAlongGrad_rotatedTestSection_eqOn
    (I := I) (M := M) g r s α P₀
    (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_contMDiffOn (I := I) (M := M) α hψ)
    (Elliptic.TensorRegularity.WeakSolution.chartTestPullback_tsupport_subset_source (I := I) (M := M) α hψ_cs hψ_support)
    Q hy]
  beta_reduce
  rw [Elliptic.TensorRegularity.WeakSolution.chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M) α ψ hy]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Elliptic.TensorRegularity.WeakSolution.euclidPartial_chartPushedRaw_chartTestPullback_eqOn (I := I) (M := M)
    α ψ l hy]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity

end

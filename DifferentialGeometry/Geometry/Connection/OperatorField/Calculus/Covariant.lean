module

public import DifferentialGeometry.Geometry.Connection.OperatorField.Basic
public import DifferentialGeometry.Geometry.Connection.CovariantGradient.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
public import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.ContinuousLinearMap
public import DifferentialGeometry.Geometry.Connection.Realization.SmoothSections
public import DifferentialGeometry.Geometry.TensorField.RankZero

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

section

namespace DifferentialGeometry.Geometry.Connection.OperatorField.Calculus

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance tensorRSRiemannianNormedAddCommGroup
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun b : M => TensorRSSpace r s I b) b

attribute [-instance] TensorField.tensorRSSpaceNormedAddCommGroup
  TensorField.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma riemannianFiberNormSq_eq_bundle_norm_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (z : TensorRSSpace r s I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
    riemannianFiberNormSq (I := I) (M := M) g r s x z = ‖z‖ ^ 2 := by
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g r s
  have h_inner :
      (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g r s x z z : ℝ) =
        riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianInnerCLM_apply]
    exact (riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r s x z).symm
  have hself : (inner ℝ z z : ℝ) =
      riemannianFiberNormSq (I := I) (M := M) g r s x z := by
    rw [← h_inner]; rfl
  rw [← hself, real_inner_self_eq_norm_sq]

attribute [-instance] TensorField.tensorRSSpaceNormedAddCommGroup
  TensorField.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_clm_apply_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (φ : TensorRSSpace 0 r I x →L[ℝ] TensorRSSpace 0 s I x) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ v : TensorRSSpace 0 r I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x (φ v) ≤
        Cφ * riemannianFiberNormSq (I := I) (M := M) g 0 r x v := by
  let instSource : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 r I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 r
  let instTarget : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 s
  obtain ⟨Cφ, hCφ, hbound⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.exists_norm_sq_clm_apply_le φ
  refine ⟨Cφ, hCφ, fun v => ?_⟩
  rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g 0 s x (φ v),
    riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g 0 r x v]
  exact hbound v

end DifferentialGeometry.Geometry.Connection.OperatorField.Calculus

end

namespace DifferentialGeometry.Geometry.Connection.OperatorField.Calculus



open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

attribute [-instance] TensorField.tensorRSSpaceNormedAddCommGroup
  TensorField.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
theorem riemannianFiberNormSq_comp_clm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (φ : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧ ∀ W : TensorRSSpace 0 r I x,
      riemannianFiberNormSq (I := I) (M := M) g 0 s x
        (show TensorRSSpace 0 s I x from
          φ.comp (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W)) ≤
        Cφ * riemannianFiberNormSq (I := I) (M := M) g 0 r x W := by
  let instSource : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 r I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 r
  let instTarget : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 s I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) g 0 s
  let appOp : TensorRSSpace 0 r I x →L[ℝ] TensorRSSpace 0 s I x :=
    LinearMap.toContinuousLinearMap
      { toFun := fun W => (show TensorRSSpace 0 s I x from
          φ.comp (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W))
        map_add' := fun W₁ W₂ => ContinuousLinearMap.comp_add φ _ _
        map_smul' := fun c W => ContinuousLinearMap.comp_smul φ c _ }
  obtain ⟨Cφ, hCφ_nn, hCφ⟩ :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.riemannianFiberNormSq_clm_apply_le (I := I) (M := M) g r s x appOp
  refine ⟨Cφ, hCφ_nn, fun W => ?_⟩
  have happ : appOp W = (show TensorRSSpace 0 s I x from
      φ.comp (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W)) := rfl
  rw [← happ]
  exact hCφ W

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem tensorCovDerivAt_operatorFieldApplication_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) (x : M) (v : E) :
    (show TensorRSSpace 0 s I x from
        tensorCovDerivAt (I := I) (M := M) g 0 s (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W) x
          v) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          tensorCovDerivAt (I := I) (M := M) g r s Φ x v).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) +
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
            tensorCovDerivAt (I := I) (M := M) g 0 r W x v) := by
  let cov := leviCivitaConnection (I := I) g
  have hφ : MDifferentiableAt I
      (I.prod 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel r ℝ E))
      (fun y : M => (⟨y, W.toSection y⟩ :
        TotalSpace (Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel r ℝ E)
          (fun z : M => Tensor0SSpace 0 I z →L[ℝ] Tensor0SSpace r I z))) x :=
    W.toSection.contMDiff.mdifferentiableAt (by simp)
  have hψ : MDifferentiableAt I
      (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E))
      (fun y : M => (⟨y, Φ.toSection y⟩ :
        TotalSpace (Tensor0SModel r ℝ E →L[ℝ] Tensor0SModel s ℝ E)
          (fun z : M => Tensor0SSpace r I z →L[ℝ] Tensor0SSpace s I z))) x :=
    Φ.toSection.contMDiff.mdifferentiableAt (by simp)
  have h := HomBundle.homBundleCovariantDerivativeGen_comp
    (cov₁ := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 cov)
    (cov₂ := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M r cov)
    (cov₃ := TensorNabla.Tensor0S.tensor0SCovariantDerivative I M s cov)
    (φ := fun y : M => W.toSection y)
    (ψ := fun y : M => Φ.toSection y) hφ hψ
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v)
  rw [tensorCovDerivAt_def, tensorCovDerivAt_def, tensorCovDerivAt_def]
  exact h

omit [BoundarylessManifold I M] [CompleteSpace E] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensor0SCurry_covGrad_apply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (W : SmoothCcTensor g r s) (x : M) (d : Tensor0SSpace r I x) (v0 : E) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x)
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          (covGrad (I := I) (M := M) g r s W).toSection x) d)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        tensorCovDerivAt (I := I) (M := M) g r s W x v0) d := by
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun m => ?_)
  rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
    (T := (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g r s W).toSection x) d) (v0 := v0) (vs := m)]
  simpa only [Fin.cons_zero, Matrix.vecTail, Function.comp_def, Fin.cons_succ] using
    covGrad_toSection_apply_eval (I := I) (M := M) g r s W x d (Fin.cons v0 m)

omit [BoundarylessManifold I M] [CompleteSpace E] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem tensor0S_curry_covGrad_operatorFieldApplication_eq (g : SmoothRiemannianMetric I M) (r : ℕ)
    (W : SmoothCcTensor g 0 r) (x : M) (d : Tensor0SSpace 0 I x) (v0 : E) :
    (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) r x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from
          (covGrad (I := I) (M := M) g 0 r W).toSection x) d)
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
        tensorCovDerivAt (I := I) (M := M) g 0 r W x v0) d := by
  exact tensor0SCurry_covGrad_apply (I := I) (M := M) g 0 r W x d v0

omit [CompleteSpace E] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_operatorFieldApply_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (Φ : SmoothCcTensor g r s) (W : SmoothCcTensor g 0 r) :
    covGrad (I := I) (M := M) g 0 s (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W) =
      Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (s + 1) (covGrad (I := I) (M := M) g r s Φ) W +
        Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (s + 1)
          (Defs.Spectral.slotExtend (I := I) (M := M) g r s Φ)
          (covGrad (I := I) (M := M) g 0 r W) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change (covGrad (I := I) (M := M) g 0 s
      (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W)).toSection x =
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g r s Φ).toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) +
      (Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)).comp
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from
            (covGrad (I := I) (M := M) g 0 r W).toSection x)
  apply ContinuousLinearMap.ext
  intro d
  change (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g 0 s
        (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W)).toSection x) d =
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
      (covGrad (I := I) (M := M) g r s Φ).toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) d) +
      Defs.Spectral.slotExtendPointwise (I := I) (M := M) r s x
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from Φ.toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (r + 1) I x from
          (covGrad (I := I) (M := M) g 0 r W).toSection x) d)
  apply (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) s x).injective
  rw [map_add]
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨v0, rfl⟩ := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.surjective u
  rw [add_apply,
    tensor0SCurry_covGrad_apply (I := I) (M := M) g 0 s
      (Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s Φ W) x d v0,
    tensor0SCurry_covGrad_apply (I := I) (M := M) g r s Φ x
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W.toSection x) d) v0,
    Defs.Spectral.slotExtendFib_apply, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearMap.comp_apply,
    tensor0S_curry_covGrad_operatorFieldApplication_eq (I := I) (M := M) g r W x d v0]
  exact congrArg (fun A : TensorRSSpace 0 s I x => A d)
    (tensorCovDerivAt_operatorFieldApplication_eq (I := I) (M := M) g r s Φ W x v0)



end DifferentialGeometry.Geometry.Connection.OperatorField.Calculus

end

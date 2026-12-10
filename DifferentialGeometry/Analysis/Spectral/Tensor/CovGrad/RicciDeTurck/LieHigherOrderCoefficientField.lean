module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.FirstOrderCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieMetricPerturbationPathSmoothness
public import DifferentialGeometry.Geometry.Metric.OrthonormalFrame

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (embedRS embedRS_unitZeroSec_apply)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private theorem connectionDifferenceFib_comp_eq (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x) :
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x) om =
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
        ConnectionDifference.raisedKoszulFib (I := I) g₀ g₁ x)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x
          (inverseMetricSharpFib (I := I) g₁ x om)) := by
  rw [ConnectionDifference.connectionDifferenceFib_apply, ConnectionDifference.raisedKoszulFib_apply]
  apply ContinuousMultilinearMap.ext
  intro YZ
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.connectionDifferencePairing (I := I) g₁ g₀ x om) YZ =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (ConnectionDifference.raisedKoszulPairing (I := I) g₀ g₁ x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x
          (inverseMetricSharpFib (I := I) g₁ x om))) YZ
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq,
    ConnectionDifference.connectionDifferencePairing_apply,
    ConnectionDifference.raisedKoszulPairing_apply]
  set D : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1) with hD
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₁ x om with hu
  have hLHS : om (fun _ : Fin 1 => D) = g₁.inner x u D := by
    rw [← cotangentToDual_apply (I := I) (x := x) om D]
    rw [show cotangentToDual (I := I) (x := x) om D
          = cotangentToDualLinear (I := I) (x := x) om D from rfl]
    rw [← inverseMetricSharpFib_inner (I := I) g₁ x om D]
  rw [hLHS]
  set P : TangentSpace I x := ConnectionDifference.raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1) with hPdef
  rw [show (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x u)
        (fun _ : Fin 1 => P)
      = cotangentToDual (I := I) (x := x)
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x u) P from
      (cotangentToDual_apply (I := I) (x := x) _ P).symm]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM
    (I := I) g₀ x u P]
  rw [g₀.symm x u P]
  have hPval : P = inverseMetricSharpFib (I := I) g₀ x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) := by
    rw [hPdef, ConnectionDifference.raisedKoszulVec_apply]
  have hPinner : g₀.inner x P u = cotangentToDual (I := I) (x := x)
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) u := by
    rw [hPval,
      show cotangentToDual (I := I) (x := x)
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) u
        = cotangentToDualLinear (I := I) (x := x)
            (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) u
        from rfl]
    rw [inverseMetricSharpFib_inner (I := I) g₀ x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₁ x D) u]
  rw [hPinner, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM
    (I := I) g₁ x D u]
  rw [g₁.symm x D u, hu]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem deTurckLieKoszulTrace_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (σ : Equiv.Perm (Fin 3))
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieKoszulTraceFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) σ p.1
          (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hperm := domDomCongrField_jointContMDiffOn (I := I) σ
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) (fun p : M × ℝ => Y p.1) hYjoint
  have htr1 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 1)
    g₀ T T' hδ hδ'
    (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
      (ContinuousMultilinearMap.domDomCongr σ (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y p.1))))
    hperm
  have hsharp := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
    (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') htr1
  have hflatfield : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ]
      DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) p.1
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (ConnectionDifference.g0FlatField_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
  have hflat := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hflatfield hsharp
  have hkos := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
    (Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hflat
  refine hkos.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieKoszulTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply, connectionDifferenceFib_comp_eq]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem deTurckLiePairTrace_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (σ : Equiv.Perm (Fin 6))
    (κfam : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I p.1)
    (hκ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (κfam p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')))
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLiePairTraceFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) σ p.1
          (κfam p) (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hprod := jointTensor0SProd_local (I := I) (p := 3) (q := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => Y p.1) κfam hYjoint hκ
  have hperm := domDomCongrField_jointContMDiffOn (I := I) σ
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y p.1))
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (κfam p)))) hprod
  have htr4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
    g₀ T T' hδ hδ'
    (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
      (ContinuousMultilinearMap.domDomCongr σ
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
            (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y p.1))
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (κfam p)))))))
    hperm
  have htr2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
    g₀ T T' hδ hδ'
    (fun p : M × ℝ => cometricDoubleTraceFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) 4 p.1
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
        (ContinuousMultilinearMap.domDomCongr σ
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
              (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y p.1))
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (κfam p))))))))
    htr4
  refine htr2.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLiePairTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckLieFirstOrderCoreFib_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoreFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
          (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hκA := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hκB := metricConnectionDifferenceLowered_bgFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hS2 := deTurckLiePairTrace_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderPairPermInnerTwo
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
    hκA Y
  have hB := deTurckLiePairTrace_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderPairPermCorrection
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
    hκB Y
  have hpermY := domDomCongrField_jointContMDiffOn (I := I) Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) (fun p : M × ℝ => Y p.1) hYjoint
  have hW0 := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hT2 := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ : Π b : M, TangentSpace I b) p.1) hW0
    (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
      (ContinuousMultilinearMap.domDomCongr Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y p.1)))) hpermY
  have hT3 := deTurckLiePairTrace_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderPairPermOuterZero
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
    hκA Y
  have hT4 := deTurckLieKoszulTrace_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderKoszulMidPerm Y
  have hT5 := deTurckLiePairTrace_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderPairPermOuterTwo
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
    hκA Y
  have hs1 := jointTotalSpace_sub (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hS2 hB
  have hs2 := jointTotalSpace_sub (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hs1 hT2
  have hs3 := jointTotalSpace_sub (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hs2 hT3
  have hs4 := jointTotalSpace_sub (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hs3 hT4
  have hs5 := jointTotalSpace_sub (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hs4 hT5
  refine hs5.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoreFib]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckLieFirstOrderFib_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
          (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hWbg := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hW := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg : Π b : M, TangentSpace I b) p.1) hWbg
    (fun p : M × ℝ => Y p.1) hYjoint
  have hcore := deTurckLieFirstOrderCoreFib_metricPerturbationPath_apply_jointContMDiffOn (I := I)
    g₀ T T' hδ hδ' g_bg Y
  have hcoreswap := domDomCongrField_jointContMDiffOn (I := I) (Equiv.swap (0 : Fin 2) 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoreFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1 (Y p.1)) hcore
  have hS3 := deTurckLieKoszulTrace_metricPerturbationPath_apply_jointContMDiffOn (I := I)
    g₀ T T' hδ hδ' Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation Y
  have ha1 := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hW hcore
  have ha2 := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ ha1 hcoreswap
  have ha3 := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ ha2 hS3
  refine ha3.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderFib]
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckLieFirstOrderCoeff_metricPerturbationPath_jointContMDiff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) p.1
        ((Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun Y => deTurckLieFirstOrderFib_metricPerturbationPath_apply_jointContMDiffOn (I := I)
      g₀ T T' hδ hδ' g_bg Y)
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) p.1 t) ?_
  rw [Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff_toSection]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckLieFirstOrderCoeff_metricPerturbationPath_jointSmooth (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 3
      (fun s => Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.deTurckLieFirstOrderCoeff (I := I) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) (δ := δ) (δ' := δ') :=
  deTurckLieFirstOrderCoeff_metricPerturbationPath_jointContMDiff (I := I) g₀ T T' hδ hδ' g_bg

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem jointTangent_add_local {S : Set ℝ}
    (A B : ∀ p : M × ℝ, TangentSpace I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (B p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (A p + B p))
      ((Set.univ : Set M) ×ˢ S) := by
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt E (TangentSpace I) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := E)
    (E := fun z : M => TangentSpace I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := E)
    (E := fun z : M => TangentSpace I z)).mp (hB p₀ hp₀)
  refine (hA'.2.add hB'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_add (A p) (B p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_add
      (A p₀) (B p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem jointTotalSpace0S_smulScalar_local {d : ℕ} {S : Set ℝ}
    (c : M × ℝ → ℝ)
    (hc : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ c ((Set.univ : Set M) ×ˢ S))
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (c p • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  refine ((hc p₀ hp₀).smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_smul (c p) (A p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      (c p₀) (A p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem dLieEvalScalar_section_contMDiff
    (U : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) x (U x)) := by
  have h := DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiff_section_apply (I := I) (M := M) (n := 0)
    (fun x => U x) U.contMDiff (fun i => i.elim0) (fun i => i.elim0)
  refine h.congr (fun x => ?_)
  rw [DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply]
  exact congrArg _ (Subsingleton.elim _ _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem dLieEmbedRS_section_contMDiff {d : ℕ}
    (A : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (A x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 d I z) x
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 d I x from embedRS (I := I) (M := M) x d (A x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
    (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (φ := fun x : M =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x from
        embedRS (I := I) (M := M) x d (A x)))
  intro U
  have hscalar := dLieEvalScalar_section_contMDiff (I := I) U
  have hsmul := ContMDiff.smul_section
    (f := fun x : M => DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) x (U x))
    (s := fun x : M => A x) hscalar hA
  refine hsmul.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x t) ?_
  rfl

private noncomputable def dLiePack0S {d : ℕ} (g₀ : SmoothRiemannianMetric I M)
    (A : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (A x))) :
    SmoothCcTensor g₀ 0 d where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 d I x from embedRS (I := I) (M := M) x d (A x))
      contMDiff_toFun := dLieEmbedRS_section_contMDiff (I := I) A hA }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem dLiePack0S_unitEval {d : ℕ} (g₀ : SmoothRiemannianMetric I M)
    (A : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (A x))) (y : M) :
    (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I y from
      (dLiePack0S (I := I) g₀ A hA).toSection y) (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) = A y :=
  embedRS_unitZeroSec_apply (I := I) (M := M) y d (A y)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem dLiePack0S_unitEvalSection {d : ℕ} (g₀ : SmoothRiemannianMetric I M)
    (A : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (hA : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (A x))) :
    unitEvalSection (I := I) (M := M) g₀ d (dLiePack0S (I := I) g₀ A hA) = A := by
  funext y
  rw [unitEvalSection_apply]
  exact dLiePack0S_unitEval (I := I) g₀ A hA y

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem dLiePack0S_family_jointContMDiffOn {d : ℕ} {S : Set ℝ}
    (g₀ : SmoothRiemannianMetric I M)
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hslice : ∀ s : ℝ, ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x (A (x, s))))
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 d I z) p.1
        ((dLiePack0S (I := I) g₀ (fun x : M => A (x, p.2)) (hslice p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) := by
  classical
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
    (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I x)
    (φ := fun p : M × ℝ =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1 from
        embedRS (I := I) (M := M) p.1 d (A p)))
    (S := S) ?_
  · refine hCLM.congr (fun p _ => ?_)
    rfl
  · intro U
    have hscalar : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × ℝ =>
          DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) p.1 (U p.1))
        ((Set.univ : Set M) ×ˢ S) :=
      (dLieEvalScalar_section_contMDiff (I := I) U).comp_contMDiffOn contMDiffOn_fst
    have hsmul := jointTotalSpace0S_smulScalar_local (I := I) (d := d) (S := S)
      (fun p : M × ℝ =>
        DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) p.1 (U p.1))
      hscalar A hA
    refine hsmul.congr (fun p _ => ?_)
    rfl

omit [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem dLieCovGradVal_jointContMDiffOn {d : ℕ} {S : Set ℝ}
    (g₀ : SmoothRiemannianMetric I M) (F : ℝ → SmoothCcTensor g₀ 0 d)
    (hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 d ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 d I z) q.1 ((F q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (d + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (d + 1) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (d + 1) I z) p.1
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (d + 1) I p.1 from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 d (F p.2)).toSection p.1)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hstep := Parametric.covGrad_step_jointContMDiffOn (I := I) (M := M) g₀ 0 d F S hF
  have hunit : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I z) p.1
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff.comp_contMDiffOn contMDiffOn_fst
  exact ContMDiffOn.clm_bundle_apply (b := Prod.fst) hstep hunit

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem dLieCovGradVal_toNabla {d : ℕ} (g₀ : SmoothRiemannianMetric I M)
    (F : SmoothCcTensor g₀ 0 d) (x : M) (v0 : TangentSpace I x)
    (m : Fin d → TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (d + 1) I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 d F).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons v0 m) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M d (leviCivitaConnection (I := I) g₀)
          (unitEvalSection (I := I) (M := M) g₀ d F) x v0) m := by
  rw [covGrad_apply_unit_eval (I := I) (M := M) g₀ d F x (Fin.cons v0 m)]
  have hzero : (Fin.cons v0 m : Fin (d + 1) → TangentSpace I x) 0 = v0 := rfl
  have htail : Matrix.vecTail (Fin.cons v0 m) = m := rfl
  rw [hzero, htail, CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) g₀ 0 d F x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x v0),
    ContinuousLinearEquiv.symm_apply_apply,
    covDeriv_unit_eval_eq (I := I) (M := M) g₀ d F.toSection x v0]
  rfl

private def dLieTriEvalFn (V : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I b)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun b => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (V b) (Fin.cons (A b) (Fin.cons (B b) ![C b]))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private theorem dLieNabla3_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 3 V x)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 3 (leviCivitaConnection (I := I) g₀) V x v)
        (Fin.cons (A x) (Fin.cons (B x) ![C x])) =
      NormedSpace.fromTangentSpace (dLieTriEvalFn (I := I) (M := M) V A B C x)
        (mfderiv I 𝓘(ℝ) (dLieTriEvalFn (I := I) (M := M) V A B C) x v)
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (V x)
            (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => A b) x v) (Fin.cons (B x) ![C x]))
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (V x)
            (Fin.cons (A x) (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v) ![C x]))
        - DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (V x)
            (Fin.cons (A x)
              (Fin.cons (B x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v])) := by
  classical
  set W₂ : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I b :=
    fun b => Tensor0SBridge.curriedSection I M V b (A b) with hW₂
  have hW₂_mdiff : TensorSectionMDiffAt (I := I) 2 W₂ x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 2 V hV A
  set W₁ : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I b :=
    fun b => Tensor0SBridge.curriedSection I M W₂ b (B b) with hW₁
  have hW₁_mdiff : TensorSectionMDiffAt (I := I) 1 W₁ x :=
    tensorSectionMDiffAt_curriedSection_apply (I := I) (M := M) 1 W₂ hW₂_mdiff B
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 2 V hV A v (Fin.cons (B x) ![C x])
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 1 W₂ hW₂_mdiff B v ![C x]
  have hpeel3 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff C v (fun i => Fin.elim0 i)
  have hbase : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (TensorNabla.Tensor0S.tensor0SCovariantDerivative I M 0 (leviCivitaConnection (I := I) g₀)
        (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (C b)) x v)
      (fun i => Fin.elim0 i) =
      NormedSpace.fromTangentSpace (dLieTriEvalFn (I := I) (M := M) V A B C x)
        (mfderiv I 𝓘(ℝ) (dLieTriEvalFn (I := I) (M := M) V A B C) x v) := by
    rw [tensor0SCovariantDerivative_zero_eval_apply (I := I) (M := M) g₀
      (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (C b)) x v]
    have hscalar : Tensor0SBridge.scalarFn I M
        (fun b : M => Tensor0SBridge.curriedSection I M W₁ b (C b)) =
        dLieTriEvalFn (I := I) (M := M) V A B C := by
      funext b
      rw [scalarFn_eq_eval_elim0 (I := I) (M := M)]
      rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 0) (T := W₁)]
      rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := W₁ b) (v0 := C b) (vs := (fun i => Fin.elim0 i))]
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (W₁ b)
        (Fin.cons (C b) (fun i => Fin.elim0 i)) = _
      rw [hW₁]
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (Tensor0SBridge.curriedSection I M W₂ b (B b))
        (Fin.cons (C b) (fun i => Fin.elim0 i)) = _
      rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 1) (T := W₂)]
      rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := W₂ b) (v0 := B b) (vs := Fin.cons (C b) (fun i => Fin.elim0 i))]
      rw [hW₂]
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (Tensor0SBridge.curriedSection I M V b (A b))
        (Fin.cons (B b) (Fin.cons (C b) (fun i => Fin.elim0 i))) = _
      rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 2) (T := V)]
      rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := V b) (v0 := A b)
        (vs := Fin.cons (B b) (Fin.cons (C b) (fun i => Fin.elim0 i)))]
      rw [dLieTriEvalFn]
      apply congrArg
      funext k
      fin_cases k <;> rfl
    exact congrArg (fun g => NormedSpace.fromTangentSpace (g x)
      ((mfderiv I 𝓘(ℝ, ℝ) g x) v)) hscalar
  have hcorrC : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (W₁ x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v) (fun i => Fin.elim0 i)) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (V x)
        (Fin.cons (A x)
          (Fin.cons (B x) ![(leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v])) := by
    rw [hW₁]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (Tensor0SBridge.curriedSection I M W₂ x (B x))
      (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v)
        (fun i => Fin.elim0 i)) = _
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 1) (T := W₂)]
    rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := W₂ x) (v0 := B x)
      (vs := Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v)
        (fun i => Fin.elim0 i))]
    rw [hW₂]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (Tensor0SBridge.curriedSection I M V x (A x))
      (Fin.cons (B x) (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v)
        (fun i => Fin.elim0 i))) = _
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 2) (T := V)]
    rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V x) (v0 := A x)
      (vs := Fin.cons (B x) (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v)
        (fun i => Fin.elim0 i)))]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hcorrB : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (W₂ x)
        (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v)
          (Fin.cons (C x) (fun i => Fin.elim0 i))) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (V x)
        (Fin.cons (A x)
          (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v) ![C x])) := by
    rw [hW₂]
    change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (Tensor0SBridge.curriedSection I M V x (A x))
      (Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v)
        (Fin.cons (C x) (fun i => Fin.elim0 i))) = _
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 2) (T := V)]
    rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V x) (v0 := A x)
      (vs := Fin.cons ((leviCivitaConnection (I := I) g₀).toFun (fun b => B b) x v)
        (Fin.cons (C x) (fun i => Fin.elim0 i)))]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  rw [hpeel1]
  rw [show (fun y : M => Tensor0SBridge.curriedSection I M V y (A y)) = W₂ from rfl]
  rw [hpeel2]
  rw [show (fun y : M => Tensor0SBridge.curriedSection I M W₂ y (B y)) = W₁ from rfl]
  rw [show (![C x] : Fin 1 → TangentSpace I x) = Fin.cons (C x) (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel3, hbase, hcorrC, hcorrB]
  have hfin1 : ∀ (u : TangentSpace I x), (![u] : Fin 1 → TangentSpace I x) =
      Fin.cons u (fun i => Fin.elim0 i) := by
    intro u; funext k; refine Fin.cases rfl (fun j => j.elim0) k
  rw [hfin1 ((leviCivitaConnection (I := I) g₀).toFun (fun b => C b) x v), hfin1 (C x)]
  abel

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem dLie_eval_g0Flat (g : SmoothRiemannianMetric I M) (x : M)
    (w t : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
        (Fin.cons t (fun i => Fin.elim0 i)) = g.inner x w t := by
  have h1 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
      (Fin.cons t (fun i => Fin.elim0 i)) =
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
        (fun _ : Fin 1 => t) := by
    change (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
      (Fin.cons t (fun i => Fin.elim0 i)) = _
    congr 1
    funext j
    refine Fin.cases rfl (fun j => j.elim0) j
  rw [h1, ← cotangentToDual_apply (I := I) (x := x) _ t]
  exact DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM
    (I := I) g x w t

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem dLie_toModel_g0Flat (g : SmoothRiemannianMetric I M) (x : M)
    (w : TangentSpace I x) (t : E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
        (Fin.cons t (fun i => Fin.elim0 i)) =
      g.inner x w ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm t) := by
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_model_vector]
  exact dLie_eval_g0Flat (I := I) g x w
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm t)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem dLieFlatSection_contMDiff (g₀ : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) x
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (V x))) :=
  ContMDiff.clm_bundle_apply (b := id) (ConnectionDifference.g0FlatField_contMDiff (I := I) g₀) V.contMDiff

private noncomputable def dLieFlatPack (g₀ : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : SmoothCcTensor g₀ 0 1 :=
  dLiePack0S (I := I) g₀
    (fun x : M =>
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (V x))
    (dLieFlatSection_contMDiff (I := I) g₀ V)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem dLieFlatCovGradVal_eval (g₀ : SmoothRiemannianMetric I M)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M)
    (z t : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (dLieFlatPack (I := I) g₀ V)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (Fin.cons z (Fin.cons t (fun i => Fin.elim0 i))) =
      g₀.inner x ((leviCivitaConnection (I := I) g₀).toFun (fun b => V b) x z) t := by
  classical
  rw [dLieCovGradVal_toNabla (I := I) g₀ (dLieFlatPack (I := I) g₀ V) x z
    (Fin.cons t (fun i => Fin.elim0 i))]
  rw [show unitEvalSection (I := I) (M := M) g₀ 1 (dLieFlatPack (I := I) g₀ V) =
      (fun b : M =>
        DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (V b)) from
    dLiePack0S_unitEvalSection (I := I) g₀ _ _]
  set β : Π b : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I b :=
    fun b => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ b (V b)
    with hβdef
  set Tf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x t, smoothExtensionTangent_contMDiff (I := I) x t⟩
    with hTfdef
  have hTfx : Tf x = t := smoothExtensionTangent_eq (I := I) x t
  have hβm : TensorSectionMDiffAt (I := I) 1 β x :=
    (dLieFlatSection_contMDiff (I := I) g₀ V x).mdifferentiableAt (by simp)
  rw [show (Fin.cons t (fun i => Fin.elim0 i) : Fin 1 → TangentSpace I x) =
      Fin.cons (Tf x) (fun i => Fin.elim0 i) from by rw [hTfx]]
  rw [tensor0SCovariantDerivative_succ_consEval_peel_natural (I := I) (M := M) g₀ 0 β hβm Tf z
    (fun i => Fin.elim0 i)]
  rw [tensor0SCovariantDerivative_zero_eval_apply (I := I) (M := M) g₀
    (fun y : M => Tensor0SBridge.curriedSection I M β y (Tf y)) x z]
  have hscalar : Tensor0SBridge.scalarFn I M
      (fun y : M => Tensor0SBridge.curriedSection I M β y (Tf y)) =
      (fun y : M => g₀.inner y (V y) (Tf y)) := by
    funext y
    rw [scalarFn_eq_eval_elim0 (I := I) (M := M)]
    rw [DifferentialGeometry.Geometry.Connection.Realization.curriedSection_apply (s := 0) (T := β)]
    rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := β y) (v0 := Tf y) (vs := (fun i => Fin.elim0 i))]
    exact dLie_eval_g0Flat (I := I) g₀ y (V y) (Tf y)
  rw [hscalar]
  have hVm : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b (V b)) x :=
    V.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hTfm : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b (Tf b)) x :=
    Tf.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hmc : IsMetricCompatibleOn (I := I) (leviCivitaConnection (I := I) g₀).toFun g₀ Set.univ :=
    leviCivitaConnection_isMetricCompatible (I := I) g₀
  have hcompat := hmc.apply (Y := fun b => V b) (Z := fun b => Tf b) hVm hTfm
    (Set.mem_univ x) z
  rw [hcompat]
  rw [dLie_eval_g0Flat (I := I) g₀ x (V x)
    ((leviCivitaConnection (I := I) g₀).toFun (fun y => Tf y) x z)]
  rw [hTfx]
  exact add_sub_cancel_right _ _

private noncomputable def dLieLoweredPack (g₀ gm gA gB : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 3 :=
  dLiePack0S (I := I) g₀
    (fun x : M => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) gm gA gB x)
    (ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) gm gA gB)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem dLieDiagTrace_eval (g₁ : SmoothRiemannianMetric I M) (p : ℕ) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (p + 2) I x) (u : Fin p → TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (cometricDoubleTraceFib (I := I) g₁ p x D) u =
      ∑ e : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval D
          (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) u)) := by
  classical
  rw [DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceFib_eq_orthoFrame_diag (I := I) g₁ p x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x) D]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := (DifferentialGeometry.Geometry.TensorField.tensor0SCurry (I := I) (M := M) (p + 1) x D)
      (smoothOrthoFrame (I := I) g₁ x e x))
    (v0 := smoothOrthoFrame (I := I) g₁ x e x) (vs := u)]
  rw [DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := D) (v0 := smoothOrthoFrame (I := I) g₁ x e x)
    (vs := Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) u)]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem dLieDiagTrace_toModel (g₁ : SmoothRiemannianMetric I M) (p : ℕ) (x : M)
    (D : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (p + 2) I x) (u : Fin p → E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (cometricDoubleTraceFib (I := I) g₁ p x D) u =
      ∑ e : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel D
          (Fin.cons
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) g₁ x e x))
            (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) g₁ x e x)) u)) := by
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_model_vector]
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (cometricDoubleTraceFib (I := I) g₁ p x D)
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u i)) = _
  rw [dLieDiagTrace_eval (I := I) g₁ p x D]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [← DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_tangent]
  congr 1

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieFrameExpand_update (g₁ : SmoothRiemannianMetric I M) (x : M)
    (L3 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (base : Fin 3 → TangentSpace I x) (i : Fin 3) (w : TangentSpace I x) :
    ∑ e : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval L3
            (Function.update base i (smoothOrthoFrame (I := I) g₁ x e x)) *
          g₁.inner x w (smoothOrthoFrame (I := I) g₁ x e x) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval L3 (Function.update base i w) := by
  classical
  let C : InnerProductSpace.Core ℝ (TangentSpace I x) :=
    g₁.toRiemannianMetric.toCore x
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace I x) ℝ :=
    DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x L3
  change ∑ e : Fin (Module.finrank ℝ E),
      L (Function.update base i (smoothOrthoFrame (I := I) g₁ x e x)) *
        C.inner w (smoothOrthoFrame (I := I) g₁ x e x) =
    L (Function.update base i w)
  have he : ∀ e f : Fin (Module.finrank ℝ E),
      C.inner (smoothOrthoFrame (I := I) g₁ x e x)
        (smoothOrthoFrame (I := I) g₁ x f x) = if e = f then 1 else 0 := by
    intro e f
    change g₁.inner x (smoothOrthoFrame (I := I) g₁ x e x)
      (smoothOrthoFrame (I := I) g₁ x f x) = if e = f then 1 else 0
    exact smoothOrthoFrame_orthonormal_at_center (I := I) g₁ x e f
  exact DifferentialGeometry.Geometry.Metric.sum_eval_update_mul_inner_eq_eval_ofCore
    C L (fun e => smoothOrthoFrame (I := I) g₁ x e x) he base i w

private def dLieBiPairPerm : Equiv.Perm (Fin 6) :=
  ⟨![2, 0, 4, 5, 3, 1], ![1, 5, 0, 4, 2, 3], by decide, by decide⟩

private def dLieCorrectionPermA : Equiv.Perm (Fin 6) :=
  ⟨![0, 4, 5, 3, 2, 1], ![0, 5, 4, 3, 1, 2], by decide, by decide⟩

private def dLieCorrectionPermB : Equiv.Perm (Fin 6) :=
  ⟨![3, 0, 5, 4, 2, 1], ![1, 5, 4, 0, 3, 2], by decide, by decide⟩

private def dLieCorrectionPermC : Equiv.Perm (Fin 6) :=
  ⟨![3, 4, 0, 5, 2, 1], ![2, 5, 4, 0, 1, 3], by decide, by decide⟩

private def dLieXiPermA : Equiv.Perm (Fin 4) :=
  ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩

private def dLieXiPermB : Equiv.Perm (Fin 4) :=
  ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieUpdateZero (x : M) (a b c u : TangentSpace I x) :
    Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 0 u = ![u, b, c] := by
  funext j
  fin_cases j <;> simp [Function.update]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieUpdateOne (x : M) (a b c u : TangentSpace I x) :
    Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 1 u = ![a, u, c] := by
  funext j
  fin_cases j <;> simp [Function.update]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieUpdateTwo (x : M) (a b c u : TangentSpace I x) :
    Function.update (![a, b, c] : Fin 3 → TangentSpace I x) 2 u = ![a, b, u] := by
  funext j
  fin_cases j <;> simp [Function.update]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem dLieCorrectionA_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w : Fin 4 → TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (cometricDoubleTraceFib (I := I) g₁ 4 x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermA
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
                  (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))))) w =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
        ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0), w 2, w 3] := by
  classical
  rw [dLieDiagTrace_eval (I := I) g₁ 4 x _ w]
  have hterm : ∀ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermA
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
                  (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))))
          (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w)) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
            ![smoothOrthoFrame (I := I) g₁ x e x, w 2, w 3] *
          g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0))
            (smoothOrthoFrame (I := I) g₁ x e x) := by
    intro e
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    have hargL : ((fun i : Fin 6 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w) : Fin 6 → TangentSpace I x)
            (dLieCorrectionPermA i))) ∘ Fin.castAdd 3) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (![smoothOrthoFrame (I := I) g₁ x e x, w 2, w 3] i)) := by
      funext j
      fin_cases j <;> rfl
    have hargM : ((fun i : Fin 6 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w) : Fin 6 → TangentSpace I x)
            (dLieCorrectionPermA i))) ∘ Fin.natAdd 3) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (![w 1, w 0, smoothOrthoFrame (I := I) g₁ x e x] i)) := by
      funext j
      fin_cases j <;> rfl
    rw [hargL, hargM]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_tangent,
      ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ g₀ x]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [Finset.sum_congr rfl (fun e _ => hterm e)]
  have hupd : ∀ u : TangentSpace I x,
      (![u, w 2, w 3] : Fin 3 → TangentSpace I x) =
        Function.update
          (![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0), w 2, w 3] :
            Fin 3 → TangentSpace I x) 0 u :=
    fun u => (dLieUpdateZero (I := I) x _ (w 2) (w 3) u).symm
  rw [show (∑ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
          ![smoothOrthoFrame (I := I) g₁ x e x, w 2, w 3] *
        g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0))
          (smoothOrthoFrame (I := I) g₁ x e x)) =
    ∑ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
          (Function.update
            (![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0), w 2, w 3] :
              Fin 3 → TangentSpace I x) 0 (smoothOrthoFrame (I := I) g₁ x e x)) *
        g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0))
          (smoothOrthoFrame (I := I) g₁ x e x) from
    Finset.sum_congr rfl (fun e _ => by rw [← hupd])]
  rw [dLieFrameExpand_update (I := I) g₁ x (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    (![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0), w 2, w 3]) 0
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 1) (w 0))]
  exact congrArg _ (hupd _).symm

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem dLieCorrectionB_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w : Fin 4 → TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (cometricDoubleTraceFib (I := I) g₁ 4 x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermB
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
                  (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))))) w =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
        ![w 1, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0), w 3] := by
  classical
  rw [dLieDiagTrace_eval (I := I) g₁ 4 x _ w]
  have hterm : ∀ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermB
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
                  (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))))
          (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w)) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
            ![w 1, smoothOrthoFrame (I := I) g₁ x e x, w 3] *
          g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0))
            (smoothOrthoFrame (I := I) g₁ x e x) := by
    intro e
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    have hargL : ((fun i : Fin 6 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w) : Fin 6 → TangentSpace I x)
            (dLieCorrectionPermB i))) ∘ Fin.castAdd 3) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (![w 1, smoothOrthoFrame (I := I) g₁ x e x, w 3] i)) := by
      funext j
      fin_cases j <;> rfl
    have hargM : ((fun i : Fin 6 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w) : Fin 6 → TangentSpace I x)
            (dLieCorrectionPermB i))) ∘ Fin.natAdd 3) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (![w 2, w 0, smoothOrthoFrame (I := I) g₁ x e x] i)) := by
      funext j
      fin_cases j <;> rfl
    rw [hargL, hargM]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_tangent,
      ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ g₀ x]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [Finset.sum_congr rfl (fun e _ => hterm e)]
  have hupd : ∀ u : TangentSpace I x,
      (![w 1, u, w 3] : Fin 3 → TangentSpace I x) =
        Function.update
          (![w 1, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0), w 3] :
            Fin 3 → TangentSpace I x) 1 u :=
    fun u => (dLieUpdateOne (I := I) x (w 1) _ (w 3) u).symm
  rw [show (∑ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
          ![w 1, smoothOrthoFrame (I := I) g₁ x e x, w 3] *
        g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0))
          (smoothOrthoFrame (I := I) g₁ x e x)) =
    ∑ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
          (Function.update
            (![w 1, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0), w 3] :
              Fin 3 → TangentSpace I x) 1 (smoothOrthoFrame (I := I) g₁ x e x)) *
        g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0))
          (smoothOrthoFrame (I := I) g₁ x e x) from
    Finset.sum_congr rfl (fun e _ => by rw [← hupd])]
  rw [dLieFrameExpand_update (I := I) g₁ x (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    (![w 1, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0), w 3]) 1
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 2) (w 0))]
  exact congrArg _ (hupd _).symm

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private theorem dLieCorrectionC_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w : Fin 4 → TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (cometricDoubleTraceFib (I := I) g₁ 4 x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermC
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
                  (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))))) w =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
        ![w 1, w 2, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0)] := by
  classical
  rw [dLieDiagTrace_eval (I := I) g₁ 4 x _ w]
  have hterm : ∀ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermC
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
                  (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))))
          (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w)) =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
            ![w 1, w 2, smoothOrthoFrame (I := I) g₁ x e x] *
          g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0))
            (smoothOrthoFrame (I := I) g₁ x e x) := by
    intro e
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
      Bundle.continuousMultilinearMap.modelProduct_apply]
    have hargL : ((fun i : Fin 6 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w) : Fin 6 → TangentSpace I x)
            (dLieCorrectionPermC i))) ∘ Fin.castAdd 3) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (![w 1, w 2, smoothOrthoFrame (I := I) g₁ x e x] i)) := by
      funext j
      fin_cases j <;> rfl
    have hargM : ((fun i : Fin 6 =>
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Fin.cons (smoothOrthoFrame (I := I) g₁ x e x)
            (Fin.cons (smoothOrthoFrame (I := I) g₁ x e x) w) : Fin 6 → TangentSpace I x)
            (dLieCorrectionPermC i))) ∘ Fin.natAdd 3) =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
          (![w 3, w 0, smoothOrthoFrame (I := I) g₁ x e x] i)) := by
      funext j
      fin_cases j <;> rfl
    rw [hargL, hargM]
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_tangent,
      ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel (I := I) g₁ g₁ g₀ x]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [Finset.sum_congr rfl (fun e _ => hterm e)]
  have hupd : ∀ u : TangentSpace I x,
      (![w 1, w 2, u] : Fin 3 → TangentSpace I x) =
        Function.update
          (![w 1, w 2, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0)] :
            Fin 3 → TangentSpace I x) 2 u :=
    fun u => (dLieUpdateTwo (I := I) x (w 1) (w 2) _ u).symm
  rw [show (∑ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
          ![w 1, w 2, smoothOrthoFrame (I := I) g₁ x e x] *
        g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0))
          (smoothOrthoFrame (I := I) g₁ x e x)) =
    ∑ e : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
          (Function.update
            (![w 1, w 2, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0)] :
              Fin 3 → TangentSpace I x) 2 (smoothOrthoFrame (I := I) g₁ x e x)) *
        g₁.inner x (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0))
          (smoothOrthoFrame (I := I) g₁ x e x) from
    Finset.sum_congr rfl (fun e _ => by rw [← hupd])]
  rw [dLieFrameExpand_update (I := I) g₁ x (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    (![w 1, w 2, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0)]) 2
    (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (w 3) (w 0))]
  exact congrArg _ (hupd _).symm

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem dLieTheta_eval (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w0 w1 w2 w3 : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3
            (dLieLoweredPack (I := I) g₀ g₁ g₁ g_bg)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
        - cometricDoubleTraceFib (I := I) g₁ 4 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
              (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermA
                (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))
        - cometricDoubleTraceFib (I := I) g₁ 4 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
              (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermB
                (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))
        - cometricDoubleTraceFib (I := I) g₁ 4 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
              (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermC
                (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x))))))
        ![w0, w1, w2, w3] =
      g₁.inner x (SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x w0 w1 w2) w3 := by
  classical
  have hmetricEval (b : M) (u v z : TangentSpace I b) :
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg b)
        (Fin.cons u (Fin.cons v ![z])) =
      g₁.inner b (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b u v) z := by
    rw [← DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_tangent,
      ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hmetricEvalVec (b : M) (u v z : TangentSpace I b) :
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg b) ![u, v, z] =
      g₁.inner b (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b u v) z :=
    hmetricEval b u v z
  let extend (w : TangentSpace I x) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x w, smoothExtensionTangent_contMDiff (I := I) x w⟩
  let Af := extend w1
  let Bf := extend w2
  let Uf := extend w3
  let V0f := extend w0
  have hAfx : Af x = w1 := smoothExtensionTangent_eq (I := I) x w1
  have hBfx : Bf x = w2 := smoothExtensionTangent_eq (I := I) x w2
  have hUfx : Uf x = w3 := smoothExtensionTangent_eq (I := I) x w3
  have hV0fx : V0f x = w0 := smoothExtensionTangent_eq (I := I) x w0
  have hCa := dLieCorrectionA_eval (I := I) g₀ g₁ g_bg x ![w0, w1, w2, w3]
  have hCb := dLieCorrectionB_eval (I := I) g₀ g₁ g_bg x ![w0, w1, w2, w3]
  have hCu := dLieCorrectionC_eval (I := I) g₀ g₁ g_bg x ![w0, w1, w2, w3]
  simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel] at hCa hCb hCu
  change _ = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
    (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    ![DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w1 w0, w2, w3] at hCa
  change _ = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
    (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    ![w1, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w2 w0, w3] at hCb
  change _ = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
    (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    ![w1, w2, DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x w3 w0] at hCu
  simp only [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_sub, hCa, hCb, hCu]
  rw [show (![w0, w1, w2, w3] : Fin 4 → TangentSpace I x) =
      Fin.cons w0 ![w1, w2, w3] from rfl]
  rw [dLieCovGradVal_toNabla (I := I) g₀ (dLieLoweredPack (I := I) g₀ g₁ g₁ g_bg) x w0
    ![w1, w2, w3]]
  rw [dLieLoweredPack, dLiePack0S_unitEvalSection (I := I) g₀ _ _]
  rw [show (![w1, w2, w3] : Fin 3 → TangentSpace I x) =
      Fin.cons (Af x) (Fin.cons (Bf x) ![Uf x]) from by rw [hAfx, hBfx, hUfx]; rfl]
  have hVsec :=
    (ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g_bg x).mdifferentiableAt (by simp)
  rw [dLieNabla3_consEval_leibnizDefect (I := I) g₀
    (fun b : M => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg b) hVsec Af Bf Uf w0]
  have htri : dLieTriEvalFn (I := I) (M := M)
      (fun b : M => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg b) Af Bf Uf =
      (fun b : M => g₁.inner b
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (Af b) (Bf b)) (Uf b)) := by
    funext b
    exact hmetricEval b (Af b) (Bf b) (Uf b)
  rw [htri]
  have hDsec := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I) g₁ g_bg
    (σ := fun b => Af b) (τ := fun b => Bf b) Af.contMDiff Bf.contMDiff
  have hYm := (hDsec x).mdifferentiableAt (by simp)
  have hUm := (Uf.contMDiff x).mdifferentiableAt (by simp)
  have hmc : IsMetricCompatibleOn (I := I) (leviCivitaConnection (I := I) g₁).toFun g₁ Set.univ :=
    leviCivitaConnection_isMetricCompatible (I := I) g₁
  have hcompat := hmc.apply
    (Y := fun b => DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g_bg b (Af b) (Bf b))
    (Z := fun b => Uf b) hYm hUm (Set.mem_univ x) w0
  rw [hcompat]
  simp only [hmetricEval, hmetricEvalVec]
  have hAm := (Af.contMDiff x).mdifferentiableAt (by simp)
  have hBm := (Bf.contMDiff x).mdifferentiableAt (by simp)
  have hker := SectionDifference.deTurckLieConnectionDifferenceDerivativeCovKernel_apply_field3 (I := I) g₁ g_bg x
    (fun b => V0f b) (fun b => Af b) (fun b => Bf b) hAm hBm
  beta_reduce at hker
  rw [hV0fx, hAfx, hBfx] at hker
  rw [hker, SectionDifference.deTurckConnectionDifferenceCovDeriv]
  rw [hV0fx]
  have hsplit : ∀ (Yf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      (leviCivitaConnection (I := I) g₀).toFun (fun b => Yf b) x w0 =
        (leviCivitaConnection (I := I) g₁).toFun (fun b => Yf b) x w0
          - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x (Yf x) w0 := by
    intro Yf
    have hmd := (Yf.contMDiff x).mdifferentiableAt (by simp)
    have h := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) g₁ g₀ (σ := fun b => Yf b) hmd w0
    rw [h]
    abel
  rw [hsplit Af, hsplit Bf, hsplit Uf, hAfx, hBfx, hUfx]
  simp only [ContinuousLinearMap.map_sub, sub_apply]
  have hcancel (a b c d e f k : ℝ) :
      (a + b) - (c - d) - (e - f) - (b - k) - d - f - k = a - c - e := by
    abel
  exact hcancel _ _ _ _ _ _ _

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem dLieTheta_toModel (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (w0 w1 w2 w3 : E) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 4 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 3
            (dLieLoweredPack (I := I) g₀ g₁ g₁ g_bg)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)
        - cometricDoubleTraceFib (I := I) g₁ 4 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
              (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermA
                (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))
        - cometricDoubleTraceFib (I := I) g₁ 4 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
              (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermB
                (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))
        - cometricDoubleTraceFib (I := I) g₁ 4 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
              (ContinuousMultilinearMap.domDomCongr dLieCorrectionPermC
                (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x))
                      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
                        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x))))))
        ![w0, w1, w2, w3] =
      g₁.inner x
        (SectionDifference.connectionDifferenceCovDerivOp (I := I) g₁ g_bg x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w0)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w1)
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w3) := by
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_apply_model_vector]
  exact dLieTheta_eval (I := I) g₀ g₁ g_bg x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w0)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w1)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w2)
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm w3)

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem deTurckVectorFieldFlat_metricPerturbationPath_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) p.1
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hflatfield : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) p.1
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (ConnectionDifference.g0FlatField_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
  exact ContMDiffOn.clm_bundle_apply (b := Prod.fst) hflatfield
    (deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg)

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
private theorem dLieWEndoA_apply_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        ((leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) b) p.1 (Z p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set F : ℝ → SmoothCcTensor g₀ 0 1 := fun s : ℝ =>
    dLieFlatPack (I := I) g₀
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
    with hFdef
  have hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 1 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 1 I z) q.1 ((F q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    have hpack := dLiePack0S_family_jointContMDiffOn (I := I) g₀
      (A := fun p : M × ℝ =>
        DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) p.1))
      (hslice := fun s : ℝ => dLieFlatSection_contMDiff (I := I) g₀
        (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg))
      (deTurckVectorFieldFlat_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg)
    exact hpack.congr (fun p _ => rfl)
  have hCovVal := dLieCovGradVal_jointContMDiffOn (I := I) (d := 1) g₀ F hF
  have hZjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Z p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Z.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hι := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X := fun p : M × ℝ => Z p.1) hZjoint
    (α := fun p : M × ℝ =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (F p.2)).toSection p.1)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1)) hCovVal
  have hsharpField : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E →L[ℝ] E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z →L[ℝ] TangentSpace I z) p.1
        (inverseMetricSharpFib (I := I) g₀ p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (inverseMetricSharpField_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
  have happ := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hsharpField hι
  refine happ.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 t) ?_
  have hform : DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
      ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ]
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (F p.2)).toSection p.1)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1)) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1
        ((leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) b) p.1 (Z p.1)) := by
    apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro m
    have hm : m = Fin.cons (m 0) (fun i => Fin.elim0 i) := by
      funext j
      refine Fin.cases rfl (fun j => j.elim0) j
    have e1 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (F p.2)).toSection p.1)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1))) m =
        g₀.inner p.1 ((leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) b) p.1 (Z p.1)) (m 0) := by
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ]
            DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (F p.2)).toSection p.1)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1))
        (Fin.cons (Z p.1) m) = _
      refine Eq.trans (congrArg (fun args : Fin 1 → TangentSpace I p.1 =>
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
          ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I p.1 →L[ℝ]
              DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 1 (F p.2)).toSection p.1)
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) p.1))
          (Fin.cons (Z p.1) args)) hm) ?_
      exact dLieFlatCovGradVal_eval (I := I) g₀
        (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg)
        p.1 (Z p.1) (m 0)
    have e2 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1
          ((leviCivitaConnection (I := I) g₀).toFun
            (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) b) p.1 (Z p.1))) m =
        g₀.inner p.1 ((leviCivitaConnection (I := I) g₀).toFun
          (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) b) p.1 (Z p.1)) (m 0) := by
      refine Eq.trans (congrArg (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ p.1
          ((leviCivitaConnection (I := I) g₀).toFun
            (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) b) p.1 (Z p.1)))) hm) ?_
      exact dLie_toModel_g0Flat (I := I) g₀ p.1 _ (m 0)
    exact e1.trans e2.symm
  rw [hform, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem dLieWEndoB_apply_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) p.1) (Z p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hM := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hW := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hι1 := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X := fun p : M × ℝ => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg : Π b : M, TangentSpace I b) p.1) hW
    (α := fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1) hM
  have hZjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Z p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Z.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hι2 := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X := fun p : M × ℝ => Z p.1) hZjoint
    (α := fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
      ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg : Π b : M, TangentSpace I b) p.1)
      (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)) hι1
  have hsharp := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
    (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hι2
  refine hsharp.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 t) ?_
  have hform : DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg : Π b : M, TangentSpace I b) p.1)
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) p.1) (Z p.1)) := by
    apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro m
    have hm : m = Fin.cons (m 0) (fun i => Fin.elim0 i) := by
      funext j
      refine Fin.cases rfl (fun j => j.elim0) j
    have e1 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
          (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) p.1)
            (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1))) m =
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) p.1) (Z p.1)) (m 0) := by
      change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
        (Fin.cons ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
              Π b : M, TangentSpace I b) p.1)
          (Fin.cons (Z p.1) m)) = _
      rw [ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel]
      rfl
    have e2 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) p.1) (Z p.1))) m =
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) p.1) (Z p.1)) (m 0) := by
      refine Eq.trans (congrArg (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
                Π b : M, TangentSpace I b) p.1) (Z p.1)))) hm) ?_
      exact dLie_toModel_g0Flat (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 _ (m 0)
    exact e1.trans e2.symm
  rw [hform, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem deTurckVectorFieldCovariantDerivativeEndomorphism_metricPerturbationPath_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1
        (SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
    (F₂ := E) (V₂ := fun x : M => TangentSpace I x)
    (φ := fun p : M × ℝ =>
      SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Z
  have hA := dLieWEndoA_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Z
  have hB := dLieWEndoB_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Z
  have hsum := jointTangent_add_local (I := I)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hA hB
  refine hsum.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 t) ?_
  have hmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b => TotalSpace.mk' E (E := TangentSpace I) b
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
            Π b : M, TangentSpace I b) b)) p.1 :=
    ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg).contMDiff
        p.1).mdifferentiableAt (by simp)
  have hcd := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀
    (σ := fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
        Π b : M, TangentSpace I b) b) hmd (Z p.1)
  change SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
      (Z p.1) = _
  rw [show SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
      (Z p.1) =
    (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toFun
      (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
          Π b : M, TangentSpace I b) b) p.1 (Z p.1) from rfl]
  rw [show (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
        Π b : M, TangentSpace I b) p.1 =
    (fun b : M => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
        Π b : M, TangentSpace I b) b) p.1 from rfl]
  rw [hcd]
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem deTurckLieEndoDerivation_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (SectionDifference.deTurckLieCovariantDerivativeInsertionFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
          (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hΛ := deTurckVectorFieldCovariantDerivativeEndomorphism_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h0 := slotInsertEndo0Field_apply_jointContMDiffOn (I := I) (M := M) (d := 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Λ := fun p : M × ℝ =>
      SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1) hΛ
    (A := fun p : M × ℝ => Y p.1) hY
  have h1 := slotInsertEndo1Field_apply_jointContMDiffOn (I := I) (M := M) (d := 0)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Λ := fun p : M × ℝ =>
      SectionDifference.deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1) hΛ
    (A := fun p : M × ℝ => Y p.1) hY
  have hsum := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ h0 h1
  refine hsum.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  rw [SectionDifference.deTurckLieCovariantDerivativeInsertionFib, add_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieBiArgY {V : Type*} (u0 u1 u2 u3 : V) (v : Fin 2 → V) :
    ((fun i : Fin 6 =>
      (Fin.cons u0 (Fin.cons u1 (Fin.cons u2 (Fin.cons u3 v))) : Fin 6 → V)
        (dLieBiPairPerm i)) ∘ Fin.castAdd 4) = ![u2, u0] := by
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieBiArgXi {V : Type*} (u0 u1 u2 u3 : V) (v : Fin 2 → V) :
    ((fun i : Fin 6 =>
      (Fin.cons u0 (Fin.cons u1 (Fin.cons u2 (Fin.cons u3 v))) : Fin 6 → V)
        (dLieBiPairPerm i)) ∘ Fin.natAdd 2) = ![v 0, v 1, u3, u1] := by
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieXiArgA {V : Type*} (a0 a1 a2 a3 : V) :
    (fun i : Fin 4 => (![a0, a1, a2, a3] : Fin 4 → V) (dLieXiPermA i)) =
      ![a0, a2, a3, a1] := by
  funext j
  fin_cases j <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem dLieXiArgB {V : Type*} (a0 a1 a2 a3 : V) :
    (fun i : Fin 4 => (![a0, a1, a2, a3] : Fin 4 → V) (dLieXiPermB i)) =
      ![a1, a2, a3, a0] := by
  funext j
  fin_cases j <;> rfl

omit [SigmaCompactSpace M] in
private theorem deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
          (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hLraw := metricConnectionDifferenceLowered_bgFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hMraw := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hprodLM := jointTensor0SProd_local (I := I) (p := 3) (q := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
    hLraw hMraw
  have hpermA := domDomCongrField_jointContMDiffOn (I := I) dLieCorrectionPermA
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hprodLM
  have hpermB := domDomCongrField_jointContMDiffOn (I := I) dLieCorrectionPermB
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hprodLM
  have hpermC := domDomCongrField_jointContMDiffOn (I := I) dLieCorrectionPermC
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hprodLM
  have hCa := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
    g₀ T T' hδ hδ' _ hpermA
  have hCb := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
    g₀ T T' hδ hδ' _ hpermB
  have hCu := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
    g₀ T T' hδ hδ' _ hpermC
  have hF : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 3 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 3 I z) q.1
        (((fun s : ℝ => dLieLoweredPack (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) q.2).toSection q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    have hpack := dLiePack0S_family_jointContMDiffOn (I := I) g₀
      (A := fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
      (hslice := fun s : ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg)
      hLraw
    exact hpack
  have hGrad := dLieCovGradVal_jointContMDiffOn (I := I) (d := 3) g₀
    (fun s : ℝ => dLieLoweredPack (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) hF
  have hs1 := jointTotalSpace_sub (I := I) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hGrad hCa
  have hs2 := jointTotalSpace_sub (I := I) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hs1 hCb
  have hs3 := jointTotalSpace_sub (I := I) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hs2 hCu
  have hXi1 := domDomCongrField_jointContMDiffOn (I := I) dLieXiPermA
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hs3
  have hXi2 := domDomCongrField_jointContMDiffOn (I := I) dLieXiPermB
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hs3
  have hXi := jointTotalSpace_add (I := I) (d := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hXi1 hXi2
  have hYjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hprodYXi := jointTensor0SProd_local (I := I) (p := 2) (q := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => Y p.1) _ hYjoint hXi
  have hperm := domDomCongrField_jointContMDiffOn (I := I) dLieBiPairPerm
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hprodYXi
  have htr4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 4)
    g₀ T T' hδ hδ' _ hperm
  have htr2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 2)
    g₀ T T' hδ hδ' _ htr4
  have hneg := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (f := fun _ : ℝ => (-1 : ℝ)) contDiff_const _ htr2
  refine hneg.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  generalize metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2 = g₁
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  beta_reduce
  rw [SectionDifference.connectionDifferenceCovDerivBiContrFib, SectionDifference.deTurckLieConnectionDifferenceDerivativeBiContrFibFixedFrame_toModel,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul, smul_apply,
    smul_eq_mul]
  simp only [dLieDiagTrace_toModel, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [neg_one_mul, neg_one_mul, neg_inj]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Bundle.continuousMultilinearMap.modelProduct_apply, dLieBiArgY, dLieBiArgXi,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, add_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.domDomCongr_apply,
    dLieXiArgA, dLieXiArgB, dLieTheta_toModel, dLieTheta_toModel]
  exact mul_comm _ _

omit [SigmaCompactSpace M] in
theorem deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) p.1
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofCLM
          (SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      SectionDifference.connectionDifferenceCovDerivBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Y
  exact deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y

omit [SigmaCompactSpace M] in
private theorem deTurckLieFib_metricPerturbationPath_apply_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (SectionDifference.deTurckLieFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1
          (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hA := deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have hB := deTurckLieEndoDerivation_metricPerturbationPath_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
    g_bg Y
  have hsum := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hA hB
  refine hsum.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 t) ?_
  rw [SectionDifference.deTurckLieFib, add_apply]

omit [SigmaCompactSpace M] in
theorem deTurckLieCoeffField_metricPerturbationPath_jointContMDiff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) p.1
        ((SectionDifference.deTurckLieCoeffField (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      SectionDifference.deTurckLieFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun Y => deTurckLieFib_metricPerturbationPath_apply_jointContMDiffOn (I := I)
      g₀ T T' hδ hδ' g_bg Y)
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) p.1 t) ?_
  rw [SectionDifference.deTurckLieCoeffField_toSection]
  rfl

omit [SigmaCompactSpace M] in
theorem deTurckLieCoeffField_metricPerturbationPath_jointSmooth (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    Parabolic.RicciLinearization.CovariantJetDecomposition.linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => SectionDifference.deTurckLieCoeffField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) (δ := δ) (δ' := δ') :=
  deTurckLieCoeffField_metricPerturbationPath_jointContMDiff (I := I) g₀ T T' hδ hδ' g_bg




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck

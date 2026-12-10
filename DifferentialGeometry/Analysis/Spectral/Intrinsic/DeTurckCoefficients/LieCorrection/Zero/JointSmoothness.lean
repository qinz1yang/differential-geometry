module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
public import DifferentialGeometry.Geometry.Bundle.PullbackSection

@[expose] public section


noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff Matrix

namespace DifferentialGeometry.Analysis.Spectral


open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckVectorFieldCovariantDerivativeEndomorphism deTurckVectorFieldCovariantDerivativeEndomorphism_apply deTurckVectorFieldCovariantDerivativeEndomorphism_homSection_contMDiff deTurckVFCovDeriv connectionDifferenceOp_homSection_contMDiff)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference (metricConnectionDifferenceLoweredFib metricConnectionDifferenceLoweredFib_toModel metricConnectionDifferenceLoweredFib_contMDiff)
open DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace (cometricDoubleTraceFib)
open DifferentialGeometry.Geometry.Metric.Contraction (cometricDoubleTraceFib_toModel cometricDoubleTraceFib_contMDiff)

open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero

open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck (deTurckVF_metricPerturbationPath_jointContMDiffOn metricConnectionDifferenceLowered_selfFam_aux metricConnectionDifferenceLowered_bgFam_jointContMDiffOn jointTensor0SProd_local deTurckVectorFieldCovariantDerivativeEndomorphism_metricPerturbationPath_jointContMDiffOn deTurckLieCoeffField_metricPerturbationPath_jointSmooth)
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference (deTurckLieCoeffField)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition (linearizedRicciCovariantJetJointSmoothness)
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
  (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn
  cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections (SmoothCcTensor)

section LieCorrectionZeroJoint

variable (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
variable {δ δ' : ℝ}

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem lieCorrectionZero_jhom_sub_local {S : Set ℝ}
    (A B : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1 (B p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1 (A p - B p))
      ((Set.univ : Set M) ×ˢ S) := by
  exact hA.sub_pullbackSection hB

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem lieCorrectionZero_jhom_smulConst_local {S : Set ℝ} (c : ℝ)
    (A : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1 (A p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1 (c • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  exact ContMDiffOn.smul_pullbackSection c hA

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem lieCorrectionZero_toModel_g0Flat (g : SmoothRiemannianMetric I M) (x : M)
    (w t : TangentSpace I x) :
    Tensor0SSpace.toModel
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
        (Fin.cons t (fun i => Fin.elim0 i)) = g.inner x w t := by
  have h1 : Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
      (Fin.cons t (fun i => Fin.elim0 i)) =
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
        (fun _ : Fin 1 => t) := by
    change (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x w)
      (Fin.cons t (fun i => Fin.elim0 i)) = _
    congr 1
    funext j
    refine Fin.cases rfl (fun j => j.elim0) j
  rw [h1, ← DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual_apply (I := I) (x := x) _ t]
  exact DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM
    (I := I) g x w t

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZero_connectionDifferenceVF_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (gP : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1) (Z p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hM := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hW := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' gP
  have hι1 := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X := fun p : M × ℝ => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP : Π b : M, TangentSpace I b) p.1) hW
    (α := fun p : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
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
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP : Π b : M, TangentSpace I b) p.1)
      (metricConnectionDifferenceLoweredFib (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)) hι1
  have hsharp := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
    (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hι2
  refine hsharp.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 t) ?_
  have hform : DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP : Π b : M, TangentSpace I b) p.1)
        (metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)) =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1) (Z p.1)) := by
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro m
    have hm : m = Fin.cons (m 0) (fun i => Fin.elim0 i) := by
      funext j
      refine Fin.cases rfl (fun j => j.elim0) j
    rw [hm, lieCorrectionZero_toModel_g0Flat]
    change Tensor0SSpace.toModel
      (metricConnectionDifferenceLoweredFib (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
      (Fin.cons ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
            Π b : M, TangentSpace I b) p.1)
        (Fin.cons (Z p.1) (Fin.cons (m 0) (fun i => Fin.elim0 i)))) = _
    rw [metricConnectionDifferenceLoweredFib_toModel]
    rfl
  rw [hform, DifferentialGeometry.Geometry.Metric.inverseMetricSharpFib_g0FlatCLM]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZero_connectionDifferenceVFEndo_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (gP : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
    (F₂ := E) (V₂ := fun x : M => TangentSpace I x)
    (φ := fun p : M × ℝ =>
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
            Π b : M, TangentSpace I b) p.1))
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Z
  exact lieCorrectionZero_connectionDifferenceVF_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' gP Z

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroNEndo_metricPerturbationPath_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1
        (lieCorrectionZeroNEndo (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hBV := lieCorrectionZero_connectionDifferenceVFEndo_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hBW := lieCorrectionZero_connectionDifferenceVFEndo_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hW := deTurckVectorFieldCovariantDerivativeEndomorphism_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hsub1 := lieCorrectionZero_jhom_sub_local (I := I)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hBV hBW
  have hsub2 := lieCorrectionZero_jhom_sub_local (I := I)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hsub1 hW
  refine hsub2.congr (fun p _ => ?_)
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroTraceStepFam_jointContMDiffOn (p : ℕ) (σ : Equiv.Perm (Fin (p + 2)))
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (Z : ∀ pp : M × ℝ, Tensor0SSpace (p + 2) I pp.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) pp.1 (Z pp))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'))) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SSpace p I z) pp.1
        (lieCorrectionZeroTraceStep (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) p σ pp.1 (Z pp)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hddc := domDomCongrField_jointContMDiffOn (I := I) σ
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) Z hZ
  have htr := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := p)
    g₀ T T' hδ hδ' _ hddc
  refine htr.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun z : M => Tensor0SSpace p I z) pp.1 t) ?_
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroTraceStepFixed_jointContMDiffOn (g : SmoothRiemannianMetric I M)
    (p : ℕ) (σ : Equiv.Perm (Fin (p + 2))) {S : Set ℝ}
    (Z : ∀ pp : M × ℝ, Tensor0SSpace (p + 2) I pp.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) pp.1 (Z pp))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SSpace p I z) pp.1
        (lieCorrectionZeroTraceStep (I := I) g p σ pp.1 (Z pp)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hddcJ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) pp.1
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := pp.1)
          (ContinuousMultilinearMap.domDomCongr σ (Tensor0SSpace.toModel (Z pp)))))
      ((Set.univ : Set M) ×ˢ S) :=
    domDomCongrField_jointContMDiffOn (I := I) σ (S := S) Z hZ
  have hhom : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel (p + 2) p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (TensorRSModel (p + 2) p ℝ E)
        (E := fun z : M => TensorRSSpace (p + 2) p I z) pp.1
        (cometricDoubleTraceFib (I := I) g p pp.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (cometricDoubleTraceFib_contMDiff (I := I) g p).comp_contMDiffOn contMDiffOn_fst
  have happ := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hhom hddcJ
  refine happ.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun z : M => Tensor0SSpace p I z) pp.1 t) ?_
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroInsertionFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroInsertionFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hΛ := lieCorrectionZeroNEndo_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h0 := slotInsertEndo0Field_apply_jointContMDiffOn (I := I) (M := M) (d := 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Λ := fun pp : M × ℝ =>
      lieCorrectionZeroNEndo (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1) hΛ
    (A := fun pp : M × ℝ => Y pp.1) hY
  have h1 := slotInsertEndo1Field_apply_jointContMDiffOn (I := I) (M := M) (d := 0)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (Λ := fun pp : M × ℝ =>
      lieCorrectionZeroNEndo (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1) hΛ
    (A := fun pp : M × ℝ => Y pp.1) hY
  have hsum := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ h0 h1
  refine hsum.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroInsertionFib, add_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroVBFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) pp.1 (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hVF := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hip := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X := fun pp : M × ℝ => (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ : Π b : M, TangentSpace I b) pp.1) hVF
    (α := fun pp : M × ℝ => Y pp.1) hY
  have hLB := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hprod := jointTensor0SProd_local (I := I) (p := 1) (q := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun pp : M × ℝ => DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 pp.1
      ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ : Π b : M, TangentSpace I b) pp.1)
      (Y pp.1))
    (fun pp : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1)
    hip hLB
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) pp.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1)
          (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 pp.1
            ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ :
                Π b : M, TangentSpace I b) pp.1) (Y pp.1))))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine hprod.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
      (E := fun z : M => Tensor0SSpace 4 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 2 Intrinsic.DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation hδ hδ' _
    hprod'
  have hs := jointTotalSpace_smul (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) (2 : ℝ) _ htr
  refine hs.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroVectorBundleTraceFib]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroMixedConnectionHalfFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hLB := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hLA := metricConnectionDifferenceLowered_bgFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hprod1 := jointTensor0SProd_local (I := I) (p := 2) (q := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun pp : M × ℝ => Y pp.1)
    (fun pp : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1)
    hY hLB
  have hprod1' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 5 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 5 ℝ E)
        (E := fun z : M => Tensor0SSpace 5 I z) pp.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1) (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine hprod1.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 5 ℝ E)
      (E := fun z : M => Tensor0SSpace 5 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr1 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
    hδ hδ' _ hprod1'
  have hprod2 := jointTensor0SProd_local (I := I) (p := 3) (q := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun pp : M × ℝ => lieCorrectionZeroTraceStep (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour pp.1
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
        (metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1) (Y pp.1)))
    (fun pp : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1)
    htr1 hLA
  have hprod2' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
        (E := fun z : M => Tensor0SSpace 6 I z) pp.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1)
          (lieCorrectionZeroTraceStep (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour pp.1
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
              (metricConnectionDifferenceLoweredFib (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1) (Y pp.1)))))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine hprod2.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
      (E := fun z : M => Tensor0SSpace 6 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr2 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
    hδ hδ' _ hprod2'
  have htr3 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 2 Intrinsic.DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
    hδ hδ' _ htr2
  refine htr3.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroMixedConnectionHalfFib]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroMixedConnectionFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroMixedConnectionFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hhalf := lieCorrectionZeroMixedConnectionHalfFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have hswapRaw := domDomCongrField_jointContMDiffOn (I := I) (Equiv.swap 0 1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun pp : M × ℝ => lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1 (Y pp.1)) hhalf
  have hswap : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) pp.1
          (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1 (Y pp.1))))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine hswapRaw.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]
  have hadd := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ hhalf hswap
  have hs := jointTotalSpace_smul (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) (2 : ℝ) _ hadd
  refine hs.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroMixedConnectionFib]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroRiemFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroRiemFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) pp.1 (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hR : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) pp.1
        (lieCorrectionZeroRiemLoweredFib (I := I) g₀ pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (lieCorrectionZeroRiemLoweredFib_section_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
  have hprod := jointTensor0SProd_local (I := I) (p := 2) (q := 4)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun pp : M × ℝ => Y pp.1)
    (fun pp : M × ℝ => lieCorrectionZeroRiemLoweredFib (I := I) g₀ pp.1)
    hY hR
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
        (E := fun z : M => Tensor0SSpace 6 I z) pp.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1 (lieCorrectionZeroRiemLoweredFib (I := I) g₀ pp.1) (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine hprod.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
      (E := fun z : M => Tensor0SSpace 6 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr1 := lieCorrectionZeroTraceStepFixed_jointContMDiffOn (I := I) g₀ 4 lieCorrectionZeroRiemPerm1
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ hprod'
  have htr2 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 2 Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
    hδ hδ' _ htr1
  have hs := jointTotalSpace_smul (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) (-1 : ℝ) _ htr2
  refine hs.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroRiemFib]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroTotalFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroTotalFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have h1 := lieCorrectionZeroInsertionFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have h2 := lieCorrectionZeroVBFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' Y
  have h3 := lieCorrectionZeroMixedConnectionFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have h4 := lieCorrectionZeroRiemFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' Y
  have h12 := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ h1 h2
  have h123 := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ h12 h3
  have h1234 := jointTotalSpace_add (I := I) (d := 2)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) _ _ h123 h4
  refine h1234.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroTotalFib]
  rfl

private noncomputable def lieCorrectionZeroPathTotalFib
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (pp : M × ℝ) :
    Tensor0SSpace 2 I pp.1 →L[ℝ] Tensor0SSpace 2 I pp.1 :=
  lieCorrectionZeroTotalFib (I := I) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroPathTotalFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroPathTotalFib (I := I) g₀ T T' hδ hδ' g_bg pp (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  simpa only [lieCorrectionZeroPathTotalFib] using
    lieCorrectionZeroTotalFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroPathTotalFib_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E →L[ℝ] Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E →L[ℝ] Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z →L[ℝ] Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroPathTotalFib (I := I) g₀ T T' hδ hδ' g_bg pp))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E)
    (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := lieCorrectionZeroPathTotalFib (I := I) g₀ T T' hδ hδ' g_bg)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro Y
  have hY := lieCorrectionZeroPathTotalFib_apply_jointContMDiffOn
    (E := E) (H := H) (I := I) (M := M) (δ := δ) (δ' := δ')
    g₀ T T' hδ hδ' g_bg Y
  refine hY.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  congr 1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZero_path_joint
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    linearizedRicciCovariantJetJointSmoothness (I := I) (M := M) g₀ 2
      (fun s => lieCorrectionZeroField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) (δ := δ) (δ' := δ') := by
  rw [linearizedRicciCovariantJetJointSmoothness]
  have hCLM := lieCorrectionZeroPathTotalFib_jointContMDiffOn (I := I) g₀ T T'
    hδ hδ' g_bg
  refine hCLM.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
    (E := fun z : M => TensorRSSpace 2 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroField_apply]
  exact rfl

end LieCorrectionZeroJoint

end DifferentialGeometry.Analysis.Spectral

end

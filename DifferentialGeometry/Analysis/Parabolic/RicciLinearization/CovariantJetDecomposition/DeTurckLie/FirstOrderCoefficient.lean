module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.SecondOrderTraceCoefficient
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredTrilinear
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.TopOrderBounds
public import DifferentialGeometry.Geometry.TensorField.Reindexing.Permutation
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.ProductSection

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Contraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def deTurckLieFirstOrderPairPermCorrection : Equiv.Perm (Fin 6) :=
  ⟨![4, 0, 2, 1, 3, 5], ![1, 3, 2, 4, 0, 5], by decide, by decide⟩

def deTurckLieFirstOrderPairPermOuterZero : Equiv.Perm (Fin 6) :=
  ⟨![0, 5, 2, 4, 3, 1], ![0, 5, 2, 4, 3, 1], by decide, by decide⟩

def deTurckLieFirstOrderPairPermOuterTwo : Equiv.Perm (Fin 6) :=
  ⟨![0, 5, 2, 4, 1, 3], ![0, 4, 2, 5, 3, 1], by decide, by decide⟩

def deTurckLieFirstOrderPairPermInnerTwo : Equiv.Perm (Fin 6) :=
  ⟨![4, 0, 2, 5, 1, 3], ![1, 4, 2, 5, 0, 3], by decide, by decide⟩

def deTurckLieFirstOrderKoszulMidPerm : Equiv.Perm (Fin 3) :=
  ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩

noncomputable def deTurckLiePairTraceFib (g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 6)) (x : M) (κ : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  ((CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 2 x).comp
      ((CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 4 x).comp
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 6 σ x))).comp
    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x κ)

noncomputable def deTurckLieKoszulTraceFib (g₀ g₁ : SmoothRiemannianMetric I M)
    (σ : Equiv.Perm (Fin 3)) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
      ConnectionDifference.connectionDifferenceFib (I := I) g₁ g₀ x).comp
    ((CometricDoubleTrace.cometricDoubleTraceFib (I := I) g₁ 1 x).comp
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 3 σ x))

noncomputable def deTurckLieFirstOrderCoreFib (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermInnerTwo x
      (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    - deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermCorrection x
        (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    - (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x)).comp
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 3 Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs x)
    - deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermOuterZero x
        (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    - deTurckLieKoszulTraceFib (I := I) g₀ g₁ deTurckLieFirstOrderKoszulMidPerm x
    - deTurckLiePairTraceFib (I := I) g₁ deTurckLieFirstOrderPairPermOuterTwo x
        (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)

noncomputable def deTurckLieFirstOrderFib (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 2 x
      ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) x)
    + deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x
    + (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap (0 : Fin 2) 1) x).comp
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x)
    + deTurckLieKoszulTraceFib (I := I) g₀ g₁ Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensor0SProd_section_contMDiff {p q : ℕ}
    (Y : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace p I x)
    (K : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace q I x)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel p ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel p ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace p I z) x (Y x)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel q ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel q ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace q I z) x (K x))) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (p + q) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (p + q) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (p + q) I z) x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x))
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (K x))))) := by
  rw [← contMDiffOn_univ]
  simpa using
    DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.contMDiffOn_tensor0SProduct_section
      (I := I) (IP := I) (b := id) contMDiff_id Y K hY.contMDiffOn hK.contMDiffOn

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckLiePairTraceFib_apply_section_contMDiff
    (g₁ : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 6))
    (κ : ∀ x : M, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (hκ : ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) x (κ x)))
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x
        (deTurckLiePairTraceFib (I := I) g₁ σ x (κ x) (Y x))) := by
  classical
  have hprod := tensor0SProd_section_contMDiff (I := I) (p := 3) (q := 3)
    (fun x => Y x) κ Y.contMDiff hκ
  have hperm := domDomCongr_section_contMDiff_local (I := I) (d := 6) σ
    (fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) 3 3
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x))
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (κ x)))) hprod
  have htr4 := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 4) hperm
  have htr2 := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) htr4
  refine htr2.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) ?_
  rw [deTurckLiePairTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckLieKoszulTraceFib_apply_section_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) (σ : Equiv.Perm (Fin 3))
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x
        (deTurckLieKoszulTraceFib (I := I) g₀ g₁ σ x (Y x))) := by
  classical
  have hperm := domDomCongr_section_contMDiff_local (I := I) (d := 3) σ
    (fun x => Y x) Y.contMDiff
  have htr1 := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 1) hperm
  have hkos := ContMDiff.clm_bundle_apply (b := id)
    (ConnectionDifference.connectionDifferenceFib_contMDiff (I := I) g₁ g₀) htr1
  refine hkos.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) ?_
  rw [deTurckLieKoszulTraceFib, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem deTurckLieFirstOrderCoreFib_apply_section_contMDiff
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (Y : ContMDiffSection I (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E) ∞
      (fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x
        (deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x (Y x))) := by
  classical
  have hS2 := deTurckLiePairTraceFib_apply_section_contMDiff (I := I) g₁
    deTurckLieFirstOrderPairPermInnerTwo
    (fun x => Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g₀) Y
  have hB := deTurckLiePairTraceFib_apply_section_contMDiff (I := I) g₁
    deTurckLieFirstOrderPairPermCorrection
    (fun x => Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g_bg) Y
  have hpermY := domDomCongr_section_contMDiff_local (I := I) (d := 3)
    Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs (fun x => Y x) Y.contMDiff
  have hT2 := interiorProductField_contMDiff (I := I) 2
    (fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationRotateInputs
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Y x)))) hpermY
    (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀)
  have hT3 := deTurckLiePairTraceFib_apply_section_contMDiff (I := I) g₁
    deTurckLieFirstOrderPairPermOuterZero
    (fun x => Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g₀) Y
  have hT4 := deTurckLieKoszulTraceFib_apply_section_contMDiff (I := I) g₀ g₁
    deTurckLieFirstOrderKoszulMidPerm Y
  have hT5 := deTurckLiePairTraceFib_apply_section_contMDiff (I := I) g₁
    deTurckLieFirstOrderPairPermOuterTwo
    (fun x => Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    (Spectral.Tensor.CovGrad.ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g₀) Y
  have hsum := ((((hS2.sub_section hB).sub_section hT2).sub_section hT3).sub_section
    hT4).sub_section hT5
  refine hsum.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) ?_
  rw [deTurckLieFirstOrderCoreFib]
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckLieFirstOrderFib_contMDiff (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) x
        (deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun x : M => deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x)
  intro Y
  have hW := interiorProductField_contMDiff (I := I) 2 (fun x => Y x) Y.contMDiff
    (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg)
  have hcore := deTurckLieFirstOrderCoreFib_apply_section_contMDiff (I := I) g₀ g₁ g_bg Y
  have hcoreswap := domDomCongr_section_contMDiff_local (I := I) (d := 2)
    (Equiv.swap (0 : Fin 2) 1)
    (fun x => deTurckLieFirstOrderCoreFib (I := I) g₀ g₁ g_bg x (Y x)) hcore
  have hS3 := deTurckLieKoszulTraceFib_apply_section_contMDiff (I := I) g₀ g₁
    Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.connectionDifferenceLowOrderPermutation Y
  have hsum := ((hW.add_section hcore).add_section hcoreswap).add_section hS3
  refine hsum.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) x t) ?_
  rw [deTurckLieFirstOrderFib]
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]
  rfl

noncomputable def deTurckLieFirstOrderCoeff (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x)
      contMDiff_toFun := deTurckLieFirstOrderFib_contMDiff (I := I) g₀ g₁ g_bg }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem deTurckLieFirstOrderCoeff_toSection (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (deTurckLieFirstOrderCoeff (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from
        deTurckLieFirstOrderFib (I := I) g₀ g₁ g_bg x) := rfl




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie

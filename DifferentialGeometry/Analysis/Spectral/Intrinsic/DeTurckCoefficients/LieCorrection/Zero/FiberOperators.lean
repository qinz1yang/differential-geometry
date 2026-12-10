module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredTrilinear
public import DifferentialGeometry.Geometry.TensorField.Reindexing.Permutation
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie.SecondOrderTraceCoefficient
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.TopOrderBounds

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Geometry.TensorField
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff Matrix

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.DeTurckLie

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

namespace Intrinsic.DeTurckCoefficients.LieCorrection.Zero

noncomputable def lieCorrectionZeroNEndo
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
      ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x)
    - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
      ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) x)
    - deTurckVectorFieldCovariantDerivativeEndomorphism (I := I) g₁ g₀ x

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieCorrectionZeroNEndo_homSection_contMDiff
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x
        (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x)) := by
  have hBV : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (connectionDifferenceOp_homSection_contMDiff (I := I) g₁ g₀)
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀).contMDiff
  have hBW : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg : Π b : M, TangentSpace I b) x))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (connectionDifferenceOp_homSection_contMDiff (I := I) g₁ g₀)
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g_bg).contMDiff
  have hW := deTurckVectorFieldCovariantDerivativeEndomorphism_homSection_contMDiff (I := I) g₁ g₀
  exact (hBV.sub_section hBW).sub_section hW

noncomputable def lieCorrectionZeroInsertionFib
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 0 x (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x) +
    SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 1 x (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem lieCorrectionZeroInsertionFib_toModel
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x D) v =
      Tensor0SSpace.toModel D
          (Function.update v 0
            (tangentLinearMapToModel (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x) (v 0))) +
        Tensor0SSpace.toModel D
          (Function.update v 1
            (tangentLinearMapToModel (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x) (v 1))) := by
  rw [lieCorrectionZeroInsertionFib, add_apply, Tensor0SSpace.toModel_add,
    add_apply, slotInsertEndoFib_apply_eval, slotInsertEndoFib_apply_eval]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieCorrectionZeroInsertionFib_contMDiff
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x))) := by
  classical
  have h0 := slotInsertEndoFib_contMDiff (I := I) (M := M) g₀ 2 0
    (fun x => lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x)
    (lieCorrectionZeroNEndo_homSection_contMDiff (I := I) g₀ g₁ g_bg)
  have h1 := slotInsertEndoFib_contMDiff (I := I) (M := M) g₀ 2 1
    (fun x => lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x)
    (lieCorrectionZeroNEndo_homSection_contMDiff (I := I) g₀ g₁ g_bg)
  have hadd := ContMDiff.add_section
    (s := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 0 x
        (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x))))
    (t := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (SlotSubstitution.slotInsertEndoFib (I := I) (M := M) 2 1 x
        (lieCorrectionZeroNEndo (I := I) g₀ g₁ g_bg x))))
    h0 h1
  refine hadd.congr ?_
  intro x
  refine congrArg (TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
    (E := fun z : M => TensorRSSpace 2 2 I z) x) ?_
  rw [lieCorrectionZeroInsertionFib]
  rfl

noncomputable def lieCorrectionZeroTraceStep
    (g : SmoothRiemannianMetric I M) (p : ℕ)
    (σ : Equiv.Perm (Fin (p + 2))) (x : M) :
    Tensor0SSpace (p + 2) I x →L[ℝ] Tensor0SSpace p I x :=
  (cometricDoubleTraceFib (I := I) g p x).comp
    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) (p + 2) σ x)

noncomputable def lieCorrectionZeroVectorBundleTraceFib
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  (2 : ℝ) • ((lieCorrectionZeroTraceStep (I := I) g₁ 2 DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation x).comp
    ((DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 1) (q := 3) x
        (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)).comp
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x))))

def lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour : Equiv.Perm (Fin 5) :=
  ⟨![1, 4, 2, 3, 0], ![4, 0, 2, 3, 1], by decide, by decide⟩

def lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne : Equiv.Perm (Fin 6) :=
  ⟨![2, 0, 3, 1, 4, 5], ![1, 3, 0, 2, 4, 5], by decide, by decide⟩

noncomputable def lieCorrectionZeroMixedConnectionHalfFib
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  (lieCorrectionZeroTraceStep (I := I) g₁ 2 DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x).comp
    ((lieCorrectionZeroTraceStep (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x).comp
      ((DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)).comp
        ((lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x).comp
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)))))

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZeroMixedConnectionHalfFib_apply
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) (D : Tensor0SSpace 2 I x) :
    lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x D =
      lieCorrectionZeroTraceStep (I := I) g₁ 2
        DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne x
        (lieCorrectionZeroTraceStep (I := I) g₁ 4
          lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 3) (q := 3) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
            (lieCorrectionZeroTraceStep (I := I) g₁ 3
              lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
              (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 3) x
                (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) D)))) := by
  rw [lieCorrectionZeroMixedConnectionHalfFib]
  repeat' rw [ContinuousLinearMap.comp_apply]

noncomputable def lieCorrectionZeroMixedConnectionFib
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  (2 : ℝ) • (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x +
    (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x).comp
      (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x))

noncomputable def lieCorrectionZeroRiemLoweredFib
    (g₀ : SmoothRiemannianMetric I M) (x : M) : Tensor0SSpace 4 I x :=
  metricRm04At (I := I) g₀ x

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieCorrectionZeroRiemLoweredFib_toModel
    (g₀ : SmoothRiemannianMetric I M) (x : M) (v : Fin 4 → TangentSpace I x) :
    Tensor0SSpace.toModel (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
      g₀.inner x (DifferentialGeometry.Geometry.Curvature.riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x
        (v 0) (v 1) (v 2)) (v 3) := by
  rw [Tensor0SSpace.toModel_apply_tangent, lieCorrectionZeroRiemLoweredFib,
    Tensor0SSpace.eval_eq, metricRm04At_eq_riemannCurvature04At]
  have hv : v = vec4 (v 0) (v 1) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hv]
  let : (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g₀).ContMDiffCovariantDerivative ∞ := by
    exact (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)
  have hcov := leviCivitaConnection_contMDiffCovariantDerivativeLocally (I := I) g₀
  rw [CovariantDerivative.riemannCurvature04At_apply_const
      (hcov := hcov),
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (leviCivitaConnection (I := I) g₀) hcov]
  exact g₀.symm x _ _

def lieCorrectionZeroRiemPerm1 : Equiv.Perm (Fin 6) :=
  ⟨![1, 5, 2, 3, 4, 0], ![5, 0, 2, 3, 4, 1], by decide, by decide⟩

noncomputable def lieCorrectionZeroRiemFib
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  (-1 : ℝ) • ((lieCorrectionZeroTraceStep (I := I) g₁ 2 Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x).comp
    ((lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x).comp
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) (p := 2) (q := 4) x
        (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x))))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem productModel_eq_productFun {p q : ℕ}
    (Y : ∀ x : M, Tensor0SSpace p I x) (K : ∀ x : M, Tensor0SSpace q I x)
    (x : M) :
    Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel (Y x)) (Tensor0SSpace.toModel (K x))) =
      Bundle.continuousMultilinearMap.productFun (𝕜 := ℝ) (F := E)
        (E := (TangentSpace I : M → Type _))
        (Y x : Bundle.continuousMultilinearMap ℝ p E (TangentSpace I : M → Type _) x)
        (K x : Bundle.continuousMultilinearMap ℝ q E (TangentSpace I : M → Type _) x) := by
  ext v
  change Tensor0SSpace.eval
      (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
          (Tensor0SSpace.toModel (Y x)) (Tensor0SSpace.toModel (K x)))) v =
    Tensor0SSpace.eval
      (Bundle.continuousMultilinearMap.productFun (𝕜 := ℝ) (F := E)
        (E := (TangentSpace I : M → Type _))
        (Y x : Bundle.continuousMultilinearMap ℝ p E (TangentSpace I : M → Type _) x)
        (K x : Bundle.continuousMultilinearMap ℝ q E (TangentSpace I : M → Type _) x)) v
  rw [Tensor0SSpace.eval_ofModel,
    Bundle.continuousMultilinearMap.modelProduct_apply,
    Tensor0SSpace.toModel_apply_model_vector, Tensor0SSpace.toModel_apply_model_vector]
  have hprod := Bundle.continuousMultilinearMap.product_fun_apply (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (x := x)
    (Y x : Bundle.continuousMultilinearMap ℝ p E (TangentSpace I : M → Type _) x)
    (K x : Bundle.continuousMultilinearMap ℝ q E (TangentSpace I : M → Type _) x) v
  change _ = Bundle.continuousMultilinearMap.productFun (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _))
    (Y x : Bundle.continuousMultilinearMap ℝ p E (TangentSpace I : M → Type _) x)
    (K x : Bundle.continuousMultilinearMap ℝ q E (TangentSpace I : M → Type _) x) v
  rw [hprod]
  simp only [tangentSpaceModelContinuousLinearEquiv_symm_apply,
    tangentSpaceModelContinuousLinearEquiv_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem lieCorrectionZero_prod_section_contMDiff
    {p q : ℕ} (Y : ∀ x : M, Tensor0SSpace p I x) (K : ∀ x : M, Tensor0SSpace q I x)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SSpace p I z) x (Y x)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel q ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel q ℝ E)
        (E := fun z : M => Tensor0SSpace q I z) x (K x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (p + q) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel (p + q) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + q) I z) x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (K x) (Y x))) := by
  let Ysec : MultilinearSection ℝ E I (TangentSpace I) ∞ p := ⟨Y, hY⟩
  let Ksec : MultilinearSection ℝ E I (TangentSpace I) ∞ q := ⟨K, hK⟩
  have hbase : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (p + q) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel (p + q) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + q) I z) x
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
            (Tensor0SSpace.toModel (Y x)) (Tensor0SSpace.toModel (K x))))) := by
    refine (MultilinearSection.product (IB := I) ∞ Ysec Ksec).contMDiff.congr
      (fun x => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel (p + q) ℝ E)
      (E := fun z : M => Tensor0SSpace (p + q) I z) x t) ?_
    exact productModel_eq_productFun (I := I) Y K x
  refine hbase.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel (p + q) ℝ E)
    (E := fun z : M => Tensor0SSpace (p + q) I z) x t) ?_
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroTraceStep_section_contMDiff
    (g : SmoothRiemannianMetric I M) (p : ℕ) (σ : Equiv.Perm (Fin (p + 2)))
    (Z : ∀ x : M, Tensor0SSpace (p + 2) I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SSpace p I z) x
        (lieCorrectionZeroTraceStep (I := I) g p σ x (Z x))) := by
  have hZρ := domDomCongr_section_contMDiff_local (I := I) σ (fun x => Z x) hZ
  have hfield := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g p) hZρ
  refine hfield.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun z : M => Tensor0SSpace p I z) x t) ?_
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroVectorBundleTraceFib_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ g₁ x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x => lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ g₁ x)
  intro Y
  have hip : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) x
        (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) (Y x))) :=
    (DifferentialGeometry.Geometry.TensorField.Algebra.contractTensor0SField (𝕜 := ℝ) (I := I) (n := (∞ : WithTop ℕ∞)) 1 Y
      (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀)).contMDiff
  have hprod := lieCorrectionZero_prod_section_contMDiff (I := I) (p := 1) (q := 3)
    (fun x => DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x
      ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) (Y x))
    (fun x => metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    hip (metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g₀)
  have htr := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₁ 2 DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation
    (fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
      (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) (Y x)))
    hprod
  have hsmul : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        ((2 : ℝ) • lieCorrectionZeroTraceStep (I := I) g₁ 2 DeTurck.RicciConnectionDifference.ricciConnectionDifferenceDerivativeCyclicPermutation x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
            (DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 1 x
              ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) g₁ g₀ : Π b : M, TangentSpace I b) x) (Y x))))) :=
    ContMDiff.smul_section contMDiff_const htr
  refine hsmul.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x t) ?_
  rw [lieCorrectionZeroVectorBundleTraceFib]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionHalfFib_section_contMDiff
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x))) := by
  classical
  have hprod1 := lieCorrectionZero_prod_section_contMDiff (I := I) (p := 2) (q := 3)
    (fun x => Y x) (fun x => metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
    Y.contMDiff (metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g₀)
  have htr1 := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
    (fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x)
      (Y x)) hprod1
  have hprod2 := lieCorrectionZero_prod_section_contMDiff (I := I) (p := 3) (q := 3)
    (fun x => lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) (Y x)))
    (fun x => metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
    htr1 (metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₁ g₁ g_bg)
  have htr2 := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
    (fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
      (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x
          (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) (Y x)))) hprod2
  have htr3 := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₁ 2 DeTurck.RicciConnectionDifference.lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
    (fun x => lieCorrectionZeroTraceStep (I := I) g₁ 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne x
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g_bg x)
        (lieCorrectionZeroTraceStep (I := I) g₁ 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour x
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x
            (metricConnectionDifferenceLoweredFib (I := I) g₁ g₁ g₀ x) (Y x))))) htr2
  refine htr3.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x t) ?_
  rw [lieCorrectionZeroMixedConnectionHalfFib]
  repeat rw [ContinuousLinearMap.comp_apply]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroMixedConnectionFib_contMDiff
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x => lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x)
  intro Y
  have hhalf := lieCorrectionZeroMixedConnectionHalfFib_section_contMDiff (I := I) g₀ g₁ g_bg Y
  have hswap := domDomCongr_section_contMDiff_local (I := I) (Equiv.swap 0 1)
    (fun x => lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x)) hhalf
  have hswap' : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x
          (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x)))) := by
    refine hswap.congr (fun x => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) x t) ?_
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap_apply]
  have hadd := ContMDiff.add_section
    (s := fun x => lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x))
    (t := fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x
      (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x))) hhalf hswap'
  have hsmul : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        ((2 : ℝ) • (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x) +
          DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) x
            (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ g₁ g_bg x (Y x))))) :=
    ContMDiff.smul_section contMDiff_const hadd
  refine hsmul.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x t) ?_
  rw [lieCorrectionZeroMixedConnectionFib]
  rw [smul_apply, add_apply, ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lieCorrectionZeroRiemLoweredFib_section_contMDiff
    (g₀ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x
        (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)) := by
  classical
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞))
    (Module.finBasis ℝ E)
    (fun x : M => (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x : Tensor0SSpace 4 I x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hscalar : ContMDiff I 𝓘(ℝ) ∞
      (fun x : M => g₀.inner x
        (DifferentialGeometry.Geometry.Curvature.riemannOp (leviCivitaConnection (I := I) g₀)
        (hcov := by
          exact (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := I) g₀)) x
          ((Y (σ 0)) x) ((Y (σ 1)) x) ((Y (σ 2)) x)) ((Y (σ 3)) x)) := by
    exact
      (DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.riemannLoweredScalar_global (I := I) g₀ g₀
        (Y (σ 0)).contMDiff (Y (σ 3)).contMDiff (Y (σ 1)).contMDiff (Y (σ 2)).contMDiff)
  refine hscalar.contMDiffAt.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in nhds x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframe' : ∀ j : Fin 4, e₁.symmL ℝ x (b (σ j)) = (Y (σ j)) x := by
    intro j
    rw [hYx (σ j), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact Trivialization.symmL_apply e₁ hx₁ (b (σ j))
  change Tensor0SSpace.toModel (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)
      (fun j : Fin 4 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (e₁.symmL ℝ x (b (σ j)))) = _
  rw [lieCorrectionZeroRiemLoweredFib_toModel]
  rw [hframe' 0, hframe' 1, hframe' 2, hframe' 3]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroRiemFib_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (lieCorrectionZeroRiemFib (I := I) g₀ g₁ x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E) (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x => lieCorrectionZeroRiemFib (I := I) g₀ g₁ x)
  intro Y
  have hprod := lieCorrectionZero_prod_section_contMDiff (I := I) (p := 2) (q := 4)
    (fun x => Y x) (fun x => lieCorrectionZeroRiemLoweredFib (I := I) g₀ x)
    Y.contMDiff (lieCorrectionZeroRiemLoweredFib_section_contMDiff (I := I) g₀)
  have htr1 := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₀ 4 lieCorrectionZeroRiemPerm1
    (fun x => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x) (Y x))
    hprod
  have htr2 := lieCorrectionZeroTraceStep_section_contMDiff (I := I) g₁ 2 Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks
    (fun x => lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x) (Y x))) htr1
  have hsmul : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        ((-1 : ℝ) • lieCorrectionZeroTraceStep (I := I) g₁ 2 Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.ricciQuadraticPermutationSwapBlocks x
          (lieCorrectionZeroTraceStep (I := I) g₀ 4 lieCorrectionZeroRiemPerm1 x
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.rightProductContinuousLinearMap (I := I) x
              (lieCorrectionZeroRiemLoweredFib (I := I) g₀ x) (Y x))))) :=
    ContMDiff.smul_section contMDiff_const htr2
  refine hsmul.congr (fun x => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x t) ?_
  rw [lieCorrectionZeroRiemFib]
  rfl

noncomputable def lieCorrectionZeroTotalFib
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x + lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ g₁ x +
    lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x + lieCorrectionZeroRiemFib (I := I) g₀ g₁ x

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieCorrectionZeroTotalFib_contMDiff
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
        (E := fun z : M => TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (lieCorrectionZeroTotalFib (I := I) g₀ g₁ g_bg x))) := by
  classical
  have h12 := ContMDiff.add_section
    (s := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x)))
    (t := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ g₁ x)))
    (lieCorrectionZeroInsertionFib_contMDiff (I := I) g₀ g₁ g_bg)
    (lieCorrectionZeroVectorBundleTraceFib_contMDiff (I := I) g₀ g₁)
  have h123 := ContMDiff.add_section
    (s := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x)) +
      (show TensorRSSpace 2 2 I x from TensorRSSpace.ofCLM (lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ g₁ x)))
    (t := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x)))
    h12 (lieCorrectionZeroMixedConnectionFib_contMDiff (I := I) g₀ g₁ g_bg)
  have h1234 := ContMDiff.add_section
    (s := fun x => ((show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (lieCorrectionZeroInsertionFib (I := I) g₀ g₁ g_bg x)) +
      (show TensorRSSpace 2 2 I x from TensorRSSpace.ofCLM (lieCorrectionZeroVectorBundleTraceFib (I := I) g₀ g₁ x))) +
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (lieCorrectionZeroMixedConnectionFib (I := I) g₀ g₁ g_bg x)))
    (t := fun x => (show TensorRSSpace 2 2 I x from
      TensorRSSpace.ofCLM (lieCorrectionZeroRiemFib (I := I) g₀ g₁ x)))
    h123 (lieCorrectionZeroRiemFib_contMDiff (I := I) g₀ g₁)
  refine h1234.congr (fun x => ?_)
  refine congrArg (TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
    (E := fun z : M => TensorRSSpace 2 2 I z) x) ?_
  rw [lieCorrectionZeroTotalFib]
  rfl

end Intrinsic.DeTurckCoefficients.LieCorrection.Zero


def lieCorrectionZeroField (g₀ g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroTotalFib (I := I) g₀ g₁ g_bg x))
      contMDiff_toFun := Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroTotalFib_contMDiff (I := I) g₀ g₁ g_bg }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem lieCorrectionZeroField_apply
    (g₀ g₁ g_bg : SmoothRiemannianMetric I M) (x : M) :
    (lieCorrectionZeroField (I := I) (M := M) g₀ g₁ g_bg).toSection x =
      (show TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (Intrinsic.DeTurckCoefficients.LieCorrection.Zero.lieCorrectionZeroTotalFib (I := I) g₀ g₁ g_bg x)) :=
  rfl

end DifferentialGeometry.Analysis.Spectral

end

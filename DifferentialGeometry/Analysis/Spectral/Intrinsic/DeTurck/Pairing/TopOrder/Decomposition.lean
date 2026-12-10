module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.LowOrderDecomposition

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame (coframeS)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry (coframeS_zero_eq_unitZeroSec)
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (fiberNormSqComponent riemannianFiberNormSq riemannianFiberNormSq_add_le tensorInnerPointwise_eq_sum_componentS_mul)
open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace Real E

private local instance edgeTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedAddCommGroup r s

private local instance edgeTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedSpace r s

local instance edgeTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology r s

private local instance edgeTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleFiber r s

def ricciPalatiniHalfCoefficient (g g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 2 :=
  Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g g₁ +
    (1 / 2 : Real) •
      Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g g₁

def ricciPalatiniZeroOrderContraction (g g₁ g_bg : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 2 :=
  ((deTurckLieCovariantDerivativeInsertionField (I := I) (M := M) g g₁ g_bg +
      lieCorrectionZeroField (I := I) (M := M) g g₁ g_bg) +
    metricPrincipalDefectCurvCoeff (I := I) g g₁) -
      backgroundZeroOrderCoefficient (I := I) (M := M) g g_bg

def ricciPalatiniTopOrderDecomposition (g g₁ g_bg : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) (C₀ : SmoothCcTensor g 2 2)
    (C₂ : SmoothCcTensor g 4 2) : SmoothCcTensor g 0 2 :=
  (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
      (ricciPalatiniHalfCoefficient (I := I) (M := M) g g₁) W +
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
      (ricciPalatiniZeroOrderContraction (I := I) (M := M) g g₁ g_bg) W +
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
      (metricDependentFirstOrderCoefficient (I := I) (M := M) g g₁ g_bg)
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) +
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C₂
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem metricPerturbation_zero_bound_at (g : SmoothRiemannianMetric I M) {delta : Real}
    (hdelta : 0 ≤ delta) :
    metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta := by
  intro x v w
  have h0 : (0 : SmoothCcTensor g 0 2) =
      (0 : Real) • (0 : SmoothCcTensor g 0 2) := (zero_smul Real _).symm
  rw [h0, Intrinsic.MetricRealization.Reconstruction.ccTensorBilinSymm_smul]
  simp only [zero_mul, abs_zero]
  exact mul_nonneg (mul_nonneg hdelta (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

omit [CompactSpace M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem metricComparisonEndomorphism_pairing_balance
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g W) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    {s : Real} (hs : s ∈ Set.Icc (0 : Real) 1) :
    metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s =
      metricPerturbationPath (I := I) g W 0 hdelta hdeltaZ s := by
  have hs0 : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := 0) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt (by norm_num) hs
  have hsdelta : s ∈ metricPerturbationPathDomain (δ := delta) (δ' := delta) :=
    Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt hs
  apply DifferentialGeometry.SmoothRiemannianMetric.ext_inner
  intro x v w
  change
    (metricPerturbationPath (I := I) g W 0 hdelta
        (Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) s).inner x v w =
      (metricPerturbationPath (I := I) g W 0 hdelta hdeltaZ s).inner x v w
  rw [metricPerturbationPath_inner_of_mem (I := I) g W 0 hdelta
      (Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) hs0 x v w,
    metricPerturbationPath_inner_of_mem (I := I) g W 0 hdelta hdeltaZ hsdelta x v w]

omit [NeZero (Module.finrank Real E)] [TopologicalSpace M] [CompactSpace M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma edge_cons_sum {n : Nat}
    (Zm : Tensor0SModel (n + 1) Real E) (d : Nat) (t : Fin d → Real)
    (u : Fin d → E) (rest : Fin n → E) :
    Zm (Fin.cons (∑ c, t c • u c) rest) =
      ∑ c, t c * Zm (Fin.cons (u c) rest) := by
  classical
  have h1 : ∀ v : E, (Fin.cons v rest : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) rest) 0 v := by
    intro v
    rw [Fin.update_cons_zero]
  have hgen : ∀ ss : Finset (Fin d),
      Zm (Function.update (Fin.cons (0 : E) rest) 0 (∑ c ∈ ss, t c • u c)) =
        ∑ c ∈ ss, t c * Zm (Function.update (Fin.cons (0 : E) rest) 0 (u c)) := by
    intro ss
    induction ss using Finset.induction_on with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        rw [show (0 : E) = ((0 : Real) • (0 : E)) from (zero_smul Real (0 : E)).symm]
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [zero_smul]
    | @insert a ss ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [ContinuousMultilinearMap.map_update_add]
        rw [ih]
        congr 1
        rw [ContinuousMultilinearMap.map_update_smul]
        rw [smul_eq_mul]
  have h2 := hgen Finset.univ
  rw [h1, h2]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← h1 (u c)]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
private lemma edge_bitrace_move
    (g gm : SmoothRiemannianMetric I M) (x : M)
    (S Z : TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : Real) else 0) :
    (∑ a : Fin (Module.finrank Real E), ∑ b : Fin (Module.finrank Real E),
        S (smoothOrthoFrame (I := I) gm x a x)
            (smoothOrthoFrame (I := I) gm x b x) *
          Z (smoothOrthoFrame (I := I) gm x a x)
            (smoothOrthoFrame (I := I) gm x b x)) =
      ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
        S (metricComparisonEndomorphism (I := I) g gm x (e i))
            (metricComparisonEndomorphism (I := I) g gm x (e j)) * Z (e i) (e j) := by
  classical
  let f : Fin (Module.finrank Real E) → TangentSpace I x :=
    fun a => smoothOrthoFrame (I := I) gm x a x
  let c : Fin (Module.finrank Real E) → Fin (Module.finrank Real E) → Real :=
    fun i a => g.inner x (e i) (f a)
  have hf : ∀ a b, gm.inner x (f a) (f b) = if a = b then (1 : Real) else 0 := by
    intro a b
    exact smoothOrthoFrame_orthonormal_at_center (I := I) gm x a b
  have hraise : ∀ i, metricComparisonEndomorphism (I := I) g gm x (e i) =
      ∑ a, c i a • f a := by
    intro i
    have hrep := DifferentialGeometry.Geometry.Metric.OrthonormalFrame.orthonormal_tangent_expansion (I := I) (M := M) gm x f hf
      (metricComparisonEndomorphism (I := I) g gm x (e i))
    rw [← hrep]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    rw [gm.symm x (f a) (metricComparisonEndomorphism (I := I) g gm x (e i))]
    rw [metricComparisonEndomorphism_apply]
    rw [inverseMetricSharpFib_inner (I := I) gm x
      (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x (e i)) (f a)]
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear (I := I) (x := x)
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x (e i)) (f a) =
        DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x)
          (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g x (e i)) (f a) from rfl]
    rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  have hframe : ∀ a, f a = ∑ i, c i a • e i := by
    intro a
    exact (DifferentialGeometry.Geometry.Metric.OrthonormalFrame.orthonormal_tangent_expansion (I := I) (M := M) g x e he (f a)).symm
  have hS : ∀ i j,
      S (metricComparisonEndomorphism (I := I) g gm x (e i))
          (metricComparisonEndomorphism (I := I) g gm x (e j)) =
        ∑ a, ∑ b, (c i a * c j b) * S (f a) (f b) := by
    intro i j
    rw [hraise i, map_sum S (fun a => c i a • f a) Finset.univ]
    simp only [map_smul, sum_apply,
      smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hraise j, map_sum (S (f a)) (fun b => c j b • f b) Finset.univ]
    simp only [map_smul,
      smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hZ : ∀ a b, Z (f a) (f b) =
      ∑ i, ∑ j, (c i a * c j b) * Z (e i) (e j) := by
    intro a b
    rw [hframe a, map_sum Z (fun i => c i a • e i) Finset.univ]
    simp only [map_smul, sum_apply,
      smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hframe b, map_sum (Z (e i)) (fun j => c j b • e j) Finset.univ]
    simp only [map_smul,
      smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  calc
    (∑ a, ∑ b, S (f a) (f b) * Z (f a) (f b)) =
        ∑ a, ∑ b, ∑ i, ∑ j,
          (c i a * c j b) * (S (f a) (f b) * Z (e i) (e j)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hZ a b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = ∑ i, ∑ j, ∑ a, ∑ b,
          (c i a * c j b) * (S (f a) (f b) * Z (e i) (e j)) :=
      CurvatureOperator.Bounds.CovariantTwoTensor.sum_sum_sum_sum_comm (fun a b i j =>
        (c i a * c j b) * (S (f a) (f b) * Z (e i) (e j)))
    _ = ∑ i, ∑ j,
        S (metricComparisonEndomorphism (I := I) g gm x (e i))
            (metricComparisonEndomorphism (I := I) g gm x (e j)) * Z (e i) (e j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hS i j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring

def secondSlotInsertionCoefficient (g : SmoothRiemannianMetric I M)
    (Lambda : ContMDiffSection I (E →L[Real] E) ∞
      (fun x : M => TangentSpace I x →L[Real] TangentSpace I x))
    (j : Fin 2) (S : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j)
    (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
      (Tensor.CovGrad.OperatorField.Calculus.SlotInsertion.endoSlotZeroCcTensor (I := I) (M := M) g 1 Lambda)
      (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S))

def secondSlotMetricComparisonCoefficient (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) : SmoothCcTensor g 0 2 :=
  secondSlotInsertionCoefficient (I := I) (M := M) g
    (metricComparisonEndomorphismField (I := I) (M := M) g gm) 1
    (secondSlotInsertionCoefficient (I := I) (M := M) g
      (metricComparisonEndomorphismField (I := I) (M := M) g gm) 0 S)

def topOrderPairingAdjointCoefficient (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (sigma : Equiv.Perm (Fin 4)) :
    SmoothCcTensor g 0 4 :=
  Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g sigma.symm
    (pairProd4 (I := I) (M := M) g
      (secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm S) S)

def topOrderPairingCoefficient (g gm : SmoothRiemannianMetric I M)
    (G : SmoothCcTensor g 0 4) (σ : Equiv.Perm (Fin 4)) :
    SmoothCcTensor g 2 2 :=
  OperatorField.ccOperatorFieldComp (I := I) (M := M) g 2 6 2
    (RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator (I := I) (M := M) g gm)
    (DifferentialGeometry.Geometry.Operator.Tensor.rsDomDomCongrSection (I := I) (M := M) g 2 6 DeTurckLie.Kernel.pairTraceSlotPermutation
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 4 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
          (σ.trans (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) G)))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
theorem topOrderPairingCoefficient_decomposition (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g gm
          (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S)
          (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g S) σ) G := by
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
  rw [tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t]
  simp only [map_smul, Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul]
  congr 1
  rw [topOrderPairingCoefficient]
  rw [RicciDeTurck.Remainder.ResidualField.GridWindow.BackgroundDecomposition.secondMetricPairTraceOperator_apply_toModel (I := I) (M := M) g gm
    (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g
      (σ.trans (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3)) G) x
    ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 2 I x from S.toSection x)
      (unitTensor (I := I) (M := M) x)) v]
  rw [show ((show Tensor0SSpace 4 I x →L[Real] Tensor0SSpace 2 I x from
      (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialCoeffField (I := I) (M := M) g gm
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S)
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g S) σ).toSection x)
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 4 I x from G.toSection x)
        (unitTensor (I := I) (M := M) x))) =
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) gm
      (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S) σ x
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 4 I x from G.toSection x)
        (unitTensor (I := I) (M := M) x)) from rfl]
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  refine congrArg₂ (· * ·) rfl ?_
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 4 I x from G.toSection x)
        (unitTensor (I := I) (M := M) x)) =
    unitModel (I := I) (M := M) g 4 G x from rfl]
  refine congrArg _ ?_
  funext i
  rw [Equiv.trans_apply]
  generalize σ i = k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
theorem secondSlotInsertionCoefficient_apply (g : SmoothRiemannianMetric I M)
    (Λ : ContMDiffSection I (E →L[Real] E) ∞
      (fun x : M => TangentSpace I x →L[Real] TangentSpace I x))
    (j : Fin 2) (S : SmoothCcTensor g 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2
        (secondSlotInsertionCoefficient (I := I) (M := M) g Λ j S) x v =
      unitModel (I := I) (M := M) g 2 S x
        (Function.update v j (tangentLinearMapToModel (Λ x) (v j))) := by
  classical
  rw [secondSlotInsertionCoefficient, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  rw [unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    Tensor.CovGrad.OperatorField.Calculus.slotInsertEndoCc_toSection, slotInsertEndoFib_apply_eval]
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 2 I x from
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S).toSection x)
        (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g 2
        (Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) j) S) x from rfl]
  rw [Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  fin_cases j <;> fin_cases k <;> simp [Equiv.swap_apply_def]

omit [NeZero (Module.finrank Real E)] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem secondSlotMetricComparisonCoefficient_apply (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2
        (secondSlotMetricComparisonCoefficient (I := I) (M := M) g gm S) x v =
      unitModel (I := I) (M := M) g 2 S x
        (fun k => tangentLinearMapToModel
          (metricComparisonEndomorphismField (I := I) (M := M) g gm x) (v k)) := by
  classical
  rw [secondSlotMetricComparisonCoefficient, secondSlotInsertionCoefficient_apply, secondSlotInsertionCoefficient_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
private lemma edge_extend2_eval (g : SmoothRiemannianMetric I M)
    (B : SmoothCcTensor g 0 2) (x : M) (D : Tensor0SSpace 2 I x)
    (u : Fin 4 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[Real] Tensor0SSpace 4 I x from
          (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 2 B).toSection x) D) u =
      Tensor0SSpace.toModel D ![u 0, u 1] *
        unitModel (I := I) (M := M) g 2 B x ![u 2, u 3] := by
  rw [show Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[Real] Tensor0SSpace 4 I x from
        (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 2 B).toSection x) D) u =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 2 I x →L[Real] Tensor0SSpace 4 I x from
          (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 1 3
            (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 1 B)).toSection x) D)
        u from rfl]
  have hu : u = Fin.cons (u 0) (Fin.cons (u 1) ![u 2, u 3]) := by
    funext k
    fin_cases k <;> rfl
  rw [hu]
  rw [Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtend_toModel_cons_pairTrace (I := I) (M := M) g 1 3
    (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 1 B) x D (u 0)]
  rw [show ((show Tensor0SSpace 1 I x →L[Real] Tensor0SSpace 3 I x from
      (Calculus.CovariantDerivative.OperatorApplication.slotExtendIter (I := I) (M := M) g 0 2 1 B).toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))) =
      ((show Tensor0SSpace 1 I x →L[Real] Tensor0SSpace 3 I x from
        (OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g 0 2 B).toSection x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))) from rfl]
  rw [Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.slotExtend_toModel_cons_pairTrace (I := I) (M := M) g 0 2 B x
    (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))) (u 1)]
  set t : Tensor0SSpace 0 I x :=
    tensor0SCurry (I := I) (M := M) (𝕜 := Real) 0 x
      (tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
      with ht_def
  have htval : Tensor0SSpace.toModel t (fun i : Fin 0 => i.elim0) =
      Tensor0SSpace.toModel D ![u 0, u 1] := by
    rw [ht_def]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
      (T := tensor0SCurry (I := I) (M := M) (𝕜 := Real) 1 x D
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
      (v0 := u 1) (vs := fun i : Fin 0 => i.elim0)]
    rw [Multilinear.Bundle.tensor0S_curry_toModel_apply (I := I) (M := M)
      (T := D) (v0 := u 0)
      (vs := Fin.cons (u 1) (fun i : Fin 0 => i.elim0))]
    congr 1
  have hdecomp := tensor0S_zero_rank_decomp_deTurckLieConnectionDifferenceDerivative (I := I) (M := M) x t
  rw [htval] at hdecomp
  rw [hdecomp, map_smul]
  rw [Tensor0SSpace.toModel_smul, smul_apply,
    smul_eq_mul]
  rfl

omit [NeZero (Module.finrank Real E)] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem topOrderPairingAdjointCoefficient_apply (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (σ : Equiv.Perm (Fin 4))
    (x : M) (v : Fin 4 → E) :
    unitModel (I := I) (M := M) g 4
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ) x v =
      unitModel (I := I) (M := M) g 2 S x
          ![tangentLinearMapToModel
              (metricComparisonEndomorphismField (I := I) (M := M) g gm x) (v (σ.symm 0)),
            tangentLinearMapToModel
              (metricComparisonEndomorphismField (I := I) (M := M) g gm x) (v (σ.symm 1))] *
        unitModel (I := I) (M := M) g 2 S x
          ![v (σ.symm 2), v (σ.symm 3)] := by
  rw [topOrderPairingAdjointCoefficient, Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply, pairProd4_eval,
    secondSlotMetricComparisonCoefficient_apply]
  congr 2 ; funext k ; fin_cases k <;> rfl

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem topOrderPairingCoefficient_apply (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S) x v =
      ∑ a : Fin (Module.finrank Real E), ∑ b : Fin (Module.finrank Real E),
        unitModel (I := I) (M := M) g 2 S x
            ![(smoothOrthoFrame (I := I) gm x a x : E),
              (smoothOrthoFrame (I := I) gm x b x : E)] *
          unitModel (I := I) (M := M) g 4 G x
            (fun i => (Fin.cons
              (smoothOrthoFrame (I := I) gm x a x : E)
              (Fin.cons (smoothOrthoFrame (I := I) gm x b x : E) v) :
                Fin 4 → E) (σ i)) := by
  rw [topOrderPairingCoefficient_decomposition (I := I) (M := M) g gm S G σ]
  rw [unitModel, OperatorField.Defs.Spectral.operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
  change Tensor0SSpace.toModel
      (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace (I := I) (M := M) gm
        (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S) σ x
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 4 I x from
          G.toSection x) (unitTensor (I := I) (M := M) x))) v = _
  rw [DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionMonomialTrace,
    DifferentialGeometry.Geometry.Operator.Curvature.curvatureDecompositionMonomialFibFixedFrame_toModel]
  rfl

private def edgeEvalCLM (s : Nat) (x : M) (v : Fin s → E) :
    Tensor0SSpace s I x →L[Real] Real :=
  haveI : FiniteDimensional Real (Tensor0SSpace s I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D => Tensor0SSpace.toModel D v
      map_add' := fun D₁ D₂ => by
        rw [Tensor0SSpace.toModel_add, add_apply]
      map_smul' := fun c D => by
        rw [Tensor0SSpace.toModel_smul]
        rfl }

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma edgeEvalCLM_apply (s : Nat) (x : M) (v : Fin s → E)
    (D : Tensor0SSpace s I x) :
    edgeEvalCLM (I := I) (M := M) s x v D = Tensor0SSpace.toModel D v := rfl

private def edgePairEvaluationCLM (s : Nat) (x : M) (G : Tensor0SSpace (s + 2) I x)
    (v : Fin s → E) :
    TangentSpace I x →L[Real] TangentSpace I x →L[Real] Real :=
  let split : Fin (s + 2) ≃ Fin 2 ⊕ Fin s :=
    (finCongr (Nat.add_comm s 2)).trans finSumFinEquiv.symm
  let onModel : ContinuousMultilinearMap Real (fun _ : Fin 2 => E) Real :=
    (ContinuousMultilinearMap.apply Real (fun _ : Fin s => E) Real v)
      |>.compContinuousMultilinearMap
        ((ContinuousMultilinearMap.domDomCongr split (Tensor0SSpace.toModel G)).currySum)
  let onTangent : ContinuousMultilinearMap Real
      (fun _ : Fin 2 => TangentSpace I x) Real :=
    onModel.compContinuousLinearMap (fun _ => trivToE (I := I) x x)
  (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).toContinuousLinearMap.comp
    onTangent.curryLeft

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma edgePairEvaluationCLM_apply (s : Nat) (x : M)
    (G : Tensor0SSpace (s + 2) I x) (v : Fin s → E)
    (p q : TangentSpace I x) :
    edgePairEvaluationCLM (I := I) (M := M) s x G v p q =
      Tensor0SSpace.toModel G
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v)) := by
  let split : Fin (s + 2) ≃ Fin 2 ⊕ Fin s :=
    (finCongr (Nat.add_comm s 2)).trans finSumFinEquiv.symm
  let onModel : ContinuousMultilinearMap Real (fun _ : Fin 2 => E) Real :=
    (ContinuousMultilinearMap.apply Real (fun _ : Fin s => E) Real v)
      |>.compContinuousMultilinearMap
        ((ContinuousMultilinearMap.domDomCongr split (Tensor0SSpace.toModel G)).currySum)
  let onTangent : ContinuousMultilinearMap Real
      (fun _ : Fin 2 => TangentSpace I x) Real :=
    onModel.compContinuousLinearMap (fun _ => trivToE (I := I) x x)
  change (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real
      (onTangent.curryLeft p)) q =
    Tensor0SSpace.toModel G
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v))
  rw [continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.curryLeft_apply]
  simp only [onTangent, onModel, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousMultilinearMap_coe,
    Function.comp_apply,
    trivToE_self_apply,
    DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv_apply]
  change (ContinuousMultilinearMap.domDomCongr split (Tensor0SSpace.toModel G)).currySum
      (fun i : Fin 2 =>
        @Fin.cons 1 (fun _ : Fin 2 => E)
          (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
          (@Fin.snoc 0 (fun _ : Fin 1 => E) (fun j => j.elim0)
            (tangentSpaceModelContinuousLinearEquiv (I := I) x q)) i) v =
    Tensor0SSpace.toModel G
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v))
  rw [ContinuousMultilinearMap.currySum_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => ?_) j) i
  have hcast :
      Fin.cast (Nat.add_comm s 2) k.succ.succ = Fin.natAdd 2 k := by
    apply Fin.ext
    change k.val + 1 + 1 = 2 + k.val
    omega
  simp only [split, Equiv.trans_apply, finCongr_apply, hcast,
    finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  rfl

omit [NeZero (Module.finrank Real E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
lemma tensorInnerPointwise_eq_sum_unitModel_mul_of_orthonormal (g : SmoothRiemannianMetric I M) (s : Nat)
    (A B : SmoothCcTensor g 0 s) (x : M)
    (e : Fin (Module.finrank Real E) → TangentSpace I x)
    (bse : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (hbse : ∀ i, bse i = e i)
    (horth : ∀ a b, g.inner x (e a) (e b) = if a = b then (1 : Real) else 0) :
    tensorInnerPointwise (I := I) (M := M) g 0 s x (A.toFun x) (B.toFun x) =
      ∑ J : Fin s → Fin (Module.finrank Real E),
        unitModel (I := I) (M := M) g s A x (fun k => (e (J k) : E)) *
          unitModel (I := I) (M := M) g s B x (fun k => (e (J k) : E)) := by
  classical
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply]
  rw [tensorInnerPointwise_eq_sum_componentS_mul
    (I := I) (M := M) g 0 s x e bse rfl hbse horth
    (A.toSection x) (B.toSection x)]
  have hcomp : ∀ (T : SmoothCcTensor g 0 s)
      (K : Fin 0 → Fin (Module.finrank Real E))
      (J : Fin s → Fin (Module.finrank Real E)),
      fiberNormSqComponent (I := I) (M := M) g x 0 s
          (T.toSection x) (Module.finrank Real E) e K J =
        unitModel (I := I) (M := M) g s T x
          (fun k => (e (J k) : E)) := by
    intro T K J
    rw [show fiberNormSqComponent (I := I) (M := M) g x 0 s
        (T.toSection x) (Module.finrank Real E) e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from
          T.toSection x) (coframeS (I := I) (M := M) g x 0 e K))
        (fun k => (e (J k) : E)) from rfl]
    rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K]
    rfl
  have hK : ∀ F : (Fin 0 → Fin (Module.finrank Real E)) → Real,
      (∑ K : Fin 0 → Fin (Module.finrank Real E), F K) = F Fin.elim0 := by
    intro F
    rw [Finset.sum_eq_single Fin.elim0]
    · intro q _ hq
      exact absurd (Subsingleton.elim q Fin.elim0) hq
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hK]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hcomp A Fin.elim0 J, hcomp B Fin.elim0 J]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
private theorem edgePair_point (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    tensorInnerPointwise (I := I) (M := M) g 0 2 x (S.toFun x)
        ((OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S).toFun x) =
      tensorInnerPointwise (I := I) (M := M) g 0 4 x
        ((topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ).toFun x) (G.toFun x) := by
  classical
  obtain ⟨e, bse, hbse, horth⟩ :=
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.exists_orthoFrame_basis_E (I := I) (M := M) g x
  let em : Fin (Module.finrank Real E) → E := fun i =>
    tangentSpaceModelContinuousLinearEquiv (I := I) x (e i)
  let fm : Fin (Module.finrank Real E) → E := fun i =>
    tangentSpaceModelContinuousLinearEquiv (I := I) x
      (smoothOrthoFrame (I := I) gm x i x)
  let cm : Fin (Module.finrank Real E) → E := fun i =>
    tangentLinearMapToModel (metricComparisonEndomorphism (I := I) g gm x) (em i)
  rw [tensorInnerPointwise_eq_sum_unitModel_mul_of_orthonormal (I := I) (M := M) g 2 S
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S) x e bse hbse horth,
    tensorInnerPointwise_eq_sum_unitModel_mul_of_orthonormal (I := I) (M := M) g 4
      (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ) G x e bse hbse horth,
    sum_fin_two_eq_nested_sum]
  have hmove : ∀ i j : Fin (Module.finrank Real E),
      (∑ a : Fin (Module.finrank Real E),
        ∑ b : Fin (Module.finrank Real E),
          unitModel (I := I) (M := M) g 2 S x
              (Fin.cons (fm a) (Fin.cons (fm b) ![])) *
            unitModel (I := I) (M := M) g 4 G x
              (fun k => (Fin.cons
                (fm a) (Fin.cons (fm b) ![em i, em j]) : Fin 4 → E) (σ k))) =
        (∑ a : Fin (Module.finrank Real E),
        ∑ b : Fin (Module.finrank Real E),
          unitModel (I := I) (M := M) g 2 S x
              (Fin.cons (cm a) (Fin.cons (cm b) ![])) *
            unitModel (I := I) (M := M) g 4 G x
              (fun k => (Fin.cons (em a)
                (Fin.cons (em b) ![em i, em j]) : Fin 4 → E)
                (σ k))) := by
    intro i j
    let Sx : Tensor0SSpace 2 I x :=
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 2 I x from S.toSection x)
        (unitTensor (I := I) (M := M) x)
    let Gx : Tensor0SSpace 4 I x :=
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace 4 I x from G.toSection x)
        (unitTensor (I := I) (M := M) x)
    have hm := edge_bitrace_move (I := I) (M := M) g gm x
      (edgePairEvaluationCLM (I := I) (M := M) 0 x Sx ![])
      (edgePairEvaluationCLM (I := I) (M := M) 2 x
        (DifferentialGeometry.Geometry.Operator.Curvature.tensorRank4PermuteCLM (I := I) (M := M) x σ Gx) ![em i, em j])
      e horth
    simpa only [edgePairEvaluationCLM_apply, DifferentialGeometry.Geometry.Operator.Curvature.slotPerm4Fib_toModel,
      ContinuousMultilinearMap.domDomCongr_apply, Sx, Gx, unitModel,
      em, fm, cm, tangentLinearMapToModel_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hm
  calc
    _ = (∑ i, ∑ j,
        unitModel (I := I) (M := M) g 2 S x ![em i, em j] *
          unitModel (I := I) (M := M) g 2
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
              (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S) x
            ![em i, em j]) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have hv : (fun k : Fin 2 => (e (![i, j] k) : E)) = ![em i, em j] := by
          funext k
          fin_cases k <;> rfl
        rw [hv]
    _ =
      ∑ i, ∑ j,
        unitModel (I := I) (M := M) g 2 S x ![em i, em j] *
          (∑ a, ∑ b,
            unitModel (I := I) (M := M) g 2 S x
                ![fm a, fm b] *
              unitModel (I := I) (M := M) g 4 G x
                (fun k => (Fin.cons
                  (fm a) (Fin.cons (fm b) ![em i, em j]) : Fin 4 → E) (σ k))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [topOrderPairingCoefficient_apply (I := I) (M := M) g gm S G σ x]
        simp only [fm, tangentSpaceModelContinuousLinearEquiv_apply]
    _ = ∑ i, ∑ j,
        unitModel (I := I) (M := M) g 2 S x ![em i, em j] *
          (∑ a, ∑ b,
            unitModel (I := I) (M := M) g 2 S x
                ![cm a, cm b] *
              unitModel (I := I) (M := M) g 4 G x
                (fun k => (Fin.cons (em a)
                  (Fin.cons (em b) ![em i, em j]) : Fin 4 → E)
                  (σ k))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        exact congrArg
          (fun r : Real => unitModel (I := I) (M := M) g 2 S x ![em i, em j] * r)
          (hmove i j)
    _ = ∑ a, ∑ b, ∑ i, ∑ j,
        (unitModel (I := I) (M := M) g 2 S x
              ![cm a, cm b] *
            unitModel (I := I) (M := M) g 2 S x ![em i, em j]) *
          unitModel (I := I) (M := M) g 4 G x
            (fun k => (Fin.cons (em a)
              (Fin.cons (em b) ![em i, em j]) : Fin 4 → E)
                (σ k)) := by
        rw [show (∑ i, ∑ j,
            unitModel (I := I) (M := M) g 2 S x ![em i, em j] *
              (∑ a, ∑ b,
                unitModel (I := I) (M := M) g 2 S x
                    ![cm a, cm b] *
                  unitModel (I := I) (M := M) g 4 G x
                    (fun k => (Fin.cons (em a)
                      (Fin.cons (em b) ![em i, em j]) : Fin 4 → E)
                      (σ k)))) =
            ∑ i, ∑ j, ∑ a, ∑ b,
              unitModel (I := I) (M := M) g 2 S x ![em i, em j] *
                (unitModel (I := I) (M := M) g 2 S x
                    ![cm a, cm b] *
                  unitModel (I := I) (M := M) g 4 G x
                    (fun k => (Fin.cons (em a)
                      (Fin.cons (em b) ![em i, em j]) : Fin 4 → E)
                      (σ k))) from by
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]]
        rw [CurvatureOperator.Bounds.CovariantTwoTensor.sum_sum_sum_sum_comm (fun i j a b =>
          unitModel (I := I) (M := M) g 2 S x ![em i, em j] *
            (unitModel (I := I) (M := M) g 2 S x
                ![cm a, cm b] *
              unitModel (I := I) (M := M) g 4 G x
                (fun k => (Fin.cons (em a)
                  (Fin.cons (em b) ![em i, em j]) : Fin 4 → E)
                  (σ k))))]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ K : Fin 4 → Fin (Module.finrank Real E),
        (unitModel (I := I) (M := M) g 2 S x
              ![cm (K 0), cm (K 1)] *
            unitModel (I := I) (M := M) g 2 S x
              ![em (K 2), em (K 3)]) *
          unitModel (I := I) (M := M) g 4 G x
            (fun k => em (K (σ k))) := by
        rw [sum_fin_four_eq_nested_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have h0 : cm (![a, b, i, j] 0) = cm a := rfl
        have h1 : cm (![a, b, i, j] 1) = cm b := rfl
        have h2 : em (![a, b, i, j] 2) = em i := rfl
        have h3 : em (![a, b, i, j] 3) = em j := rfl
        have hcomp :
            (fun k => em (![a, b, i, j] (σ k))) =
              fun k => (Fin.cons (em a)
                (Fin.cons (em b) ![em i, em j]) : Fin 4 → E) (σ k) := by
          funext k
          generalize σ k = l
          fin_cases l <;> rfl
        rw [h0, h1, h2, h3, hcomp]
    _ = ∑ J : Fin 4 → Fin (Module.finrank Real E),
        unitModel (I := I) (M := M) g 4
            (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ) x
            (fun k => em (J k)) *
          unitModel (I := I) (M := M) g 4 G x
            (fun k => em (J k)) := by
        refine Fintype.sum_equiv
          (Equiv.arrowCongr σ.symm
            (Equiv.refl (Fin (Module.finrank Real E))))
          (fun K =>
            (unitModel (I := I) (M := M) g 2 S x
                  ![cm (K 0), cm (K 1)] *
                unitModel (I := I) (M := M) g 2 S x
                  ![em (K 2), em (K 3)]) *
              unitModel (I := I) (M := M) g 4 G x
                (fun k => em (K (σ k))))
          (fun J =>
            unitModel (I := I) (M := M) g 4
                (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ) x
                (fun k => em (J k)) *
              unitModel (I := I) (M := M) g 4 G x
                (fun k => em (J k)))
          (fun K => ?_)
        have heqv :
            (Equiv.arrowCongr σ.symm
              (Equiv.refl (Fin (Module.finrank Real E)))) K =
              (fun k => K (σ k)) := by
          funext k
          simp [Equiv.arrowCongr]
        rw [heqv]
        simp only
        rw [topOrderPairingAdjointCoefficient_apply]
        simp only [Equiv.apply_symm_apply]
        rfl
    _ = _ := by
        simp only [em, tangentSpaceModelContinuousLinearEquiv_apply]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem topOrderPairing_l2 (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 2 S.toFun
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S).toFun =
      Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g 0 4
        (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ).toFun G.toFun := by
  classical
  unfold Integration.L2.Pairing.tensorL2Inner
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  exact edgePair_point (I := I) (M := M) g gm S G σ x

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem topOrderPairing_inner (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (σ : Equiv.Perm (Fin 4)) :
    (⟪S, (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (topOrderPairingCoefficient (I := I) (M := M) g gm G σ) S)⟫_ℝ : Real) =
      ⟪topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S σ, G⟫_ℝ := by
  rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  exact topOrderPairing_l2 (I := I) (M := M) g gm S G σ

def deTurckLieTopOrderPairingFamily (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) : SmoothCcTensor g 2 2 :=
  s • ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
    (topOrderPairingCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) (q i)
      + topOrderPairingCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)
        ((q i).trans (Equiv.swap (0 : Fin 4) 1))))

def deTurckLieTopOrderPairingAdjoint (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) : SmoothCcTensor g 0 4 :=
  s • ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
    (topOrderPairingAdjointCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T (q i) +
      topOrderPairingAdjointCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
        ((q i).trans (Equiv.swap (0 : Fin 4) 1))))

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem deTurckLieTopOrderPairing_apply
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ q epsilon s) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family
          (I := I) (M := M) g T hdelta hdeltaZ q epsilon s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
  rw [deTurckLieTopOrderPairingFamily, Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left]
  rw [topOrderPairingCoefficient_decomposition (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) (q 0),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)
      ((q 0).trans (Equiv.swap (0 : Fin 4) 1)),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) (q 1),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)
      ((q 1).trans (Equiv.swap (0 : Fin 4) 1)),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) (q 2),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T)
      ((q 2).trans (Equiv.swap (0 : Fin 4) 1))]

def riemannTopOrderPairingCoefficient (g gm : SmoothRiemannianMetric I M)
    (G : SmoothCcTensor g 0 4) (q : Fin 4 → Equiv.Perm (Fin 4)) :
    SmoothCcTensor g 2 2 :=
  (1 / 2 : Real) •
    (topOrderPairingCoefficient (I := I) (M := M) g gm G (q 0) +
      topOrderPairingCoefficient (I := I) (M := M) g gm G (q 1) -
      topOrderPairingCoefficient (I := I) (M := M) g gm G (q 2) -
      topOrderPairingCoefficient (I := I) (M := M) g gm G (q 3))

def riemannTopOrderPairingAdjoint (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (q : Fin 4 → Equiv.Perm (Fin 4)) :
    SmoothCcTensor g 0 4 :=
  (1 / 2 : Real) •
    (topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S (q 0) +
      topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S (q 1) -
      topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S (q 2) -
      topOrderPairingAdjointCoefficient (I := I) (M := M) g gm S (q 3))

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem riemannTopOrderPairing_apply (g gm : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (q : Fin 4 → Equiv.Perm (Fin 4)) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (riemannTopOrderPairingCoefficient (I := I) (M := M) g gm G q) S =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionKernelCoeffField (I := I) (M := M) g gm
          (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection (I := I) (M := M) g S)
          (Parabolic.RicciLinearization.ResidualCoefficient.ccTensorUnitValueSection_contMDiff (I := I) (M := M) g S)
          (q 0) (q 1) (q 2) (q 3)) G := by
  rw [riemannTopOrderPairingCoefficient, DifferentialGeometry.Geometry.Operator.Curvature.curvatureActionKernelCoeffField]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
  rw [topOrderPairingCoefficient_decomposition (I := I) (M := M) g gm S G (q 0),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g gm S G (q 1),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g gm S G (q 2),
    topOrderPairingCoefficient_decomposition (I := I) (M := M) g gm S G (q 3)]

def riemannTopOrderPairingFamily (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4)) (s : Real) :
    SmoothCcTensor g 2 2 :=
  s • ((1 / 2 : Real) •
    (riemannTopOrderPairingCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) qA +
      riemannTopOrderPairingCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) qB))

def riemannTopOrderPairingFamilyAdjoint (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4)) (s : Real) :
    SmoothCcTensor g 0 4 :=
  s • ((1 / 2 : Real) •
    (riemannTopOrderPairingAdjoint (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T qA +
      riemannTopOrderPairingAdjoint (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T qB))

omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem riemannTopOrderPairingFamily_apply
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4)) (s : Real) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (riemannTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ qA qB s) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        (Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
          (I := I) (M := M) g T hdelta hdeltaZ qA qB s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
  rw [riemannTopOrderPairingFamily, Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_smul_left, OperatorField.Basic.Spectral.operatorFieldApplication_add_left]
  rw [riemannTopOrderPairing_apply (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) qA,
    riemannTopOrderPairing_apply (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) T
      (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) qB]

def ricciDeTurckTopOrderPairingCoefficient (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) : SmoothCcTensor g 2 2 :=
  (2 : Real) • riemannTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ qA qB s +
    deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ q epsilon s

def ricciDeTurckTopOrderPairingAdjoint (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g 0 2) {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) : SmoothCcTensor g 0 4 :=
  (2 : Real) •
      riemannTopOrderPairingFamilyAdjoint (I := I) (M := M) g T hdelta hdeltaZ qA qB s +
    deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPairingCoefficient_apply
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ qA qB q epsilon s) T =
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
        ((2 : Real) • Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
            (I := I) (M := M) g T hdelta hdeltaZ qA qB s +
          Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family
            (I := I) (M := M) g T hdelta hdeltaZ q epsilon s)
        (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T) := by
  rw [ricciDeTurckTopOrderPairingCoefficient]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
  rw [riemannTopOrderPairingFamily_apply (I := I) (M := M) g T hdelta hdeltaZ qA qB s,
    deTurckLieTopOrderPairing_apply (I := I) (M := M) g T hdelta hdeltaZ q epsilon s]

omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem ricciDeTurckTopOrderPairing_inner
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    (⟪T, (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ
          qA qB q epsilon s) T)⟫_ℝ : Real) =
      ⟪ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
          qA qB q epsilon s,
        CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T⟫_ℝ := by
  rw [ricciDeTurckTopOrderPairingCoefficient, ricciDeTurckTopOrderPairingAdjoint, riemannTopOrderPairingFamily, riemannTopOrderPairingFamilyAdjoint,
    riemannTopOrderPairingCoefficient, riemannTopOrderPairingCoefficient, riemannTopOrderPairingAdjoint, riemannTopOrderPairingAdjoint,
    deTurckLieTopOrderPairingFamily, deTurckLieTopOrderPairingAdjoint,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
    inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]
  simp_rw [topOrderPairing_inner (I := I) (M := M) g]

omit [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPairing_green
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    (⟪T, (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ
          qA qB q epsilon s) T)⟫_ℝ : Real) =
      -⟪covDivergence (I := I) (M := M) g 3
          (ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            qA qB q epsilon s),
        CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T⟫_ℝ := by
  let P : SmoothCcTensor g 0 4 :=
    ricciDeTurckTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
      qA qB q epsilon s
  let T₁ : SmoothCcTensor g 0 3 := CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T
  have hjet : CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T =
      CovariantGradient.covGrad (I := I) (M := M) g 0 3 T₁ := by
    simp only [T₁]
    exact (CovariantGradient.iteratedCovGrad_succ g 0 2 1 T).symm
  have hgreen :
      (⟪CovariantGradient.covGrad (I := I) (M := M) g 0 3 T₁, P⟫_ℝ : Real) =
        -⟪T₁, covDivergence (I := I) (M := M) g 3 P⟫_ℝ := by
    rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) g 3 T₁ P
  calc
    (⟪T, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPairingCoefficient (I := I) (M := M) g T hdelta hdeltaZ
          qA qB q epsilon s) T⟫_ℝ : Real) =
        ⟪P, CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T⟫_ℝ := by
      exact ricciDeTurckTopOrderPairing_inner (I := I) (M := M) g T hdelta hdeltaZ
        qA qB q epsilon s
    _ = ⟪CovariantGradient.covGrad (I := I) (M := M) g 0 3 T₁, P⟫_ℝ := by
      rw [hjet, real_inner_comm]
    _ = -⟪T₁, covDivergence (I := I) (M := M) g 3 P⟫_ℝ := hgreen
    _ = -⟪covDivergence (I := I) (M := M) g 3 P, T₁⟫_ℝ := by
      rw [real_inner_comm]

theorem exists_ricciDeTurck_top_order_pairing_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (hWsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x v w =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x w v)
    {delta : Real} (hdelta_nn : 0 ≤ delta) (hdelta_half : delta ≤ 1 / 2)
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g W) delta) :
    ∃ B₀ : Real, 0 ≤ B₀ ∧
      ∃ (C₀ : Real → SmoothCcTensor g 2 2)
        (C₂ : Real → SmoothCcTensor g 4 2),
        (∀ s ∈ Set.Icc (0 : Real) 1,
          metricDependentLowOrderAction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W =
            (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                (ricciPalatiniHalfCoefficient (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (C₀ s) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
                (metricDependentFirstOrderCoefficient (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 (C₂ s)
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            ((C₀ s).toSection x) ≤ B₀ ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              ((C₂ s).toSection x) ≤
            2 * (max (8 * deTurckTermFibreConst (Module.finrank Real E) *
                (delta / (1 - delta))) 0) ^ 2 +
              2 * (max (3 * deTurckTermFibreConst (Module.finrank Real E) *
                (delta / (1 - delta) ^ 2)) 0) ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1,
          (⟪W, (metricDependentLowOrderAction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W)⟫_ℝ : Real) =
            (-2 : Real) *
                ⟪W, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                  (ricciPalatiniHalfCoefficient (I := I) (M := M) g
                    (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W⟫_ℝ +
              ⟪W, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (C₀ s) W⟫_ℝ +
              ⟪W, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W⟫_ℝ +
              ⟪W, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
                (metricDependentFirstOrderCoefficient (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W)⟫_ℝ +
              ⟪W, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 (C₂ s)
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)⟫_ℝ) := by
  classical
  let a : Nat := 2 * Module.finrank Real E + 10
  let R : Real := ∑ j ∈ Finset.range (a + 3),
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖
  have ha : 2 * Module.finrank Real E + 10 ≤ a := by rfl
  have hR : 0 ≤ R := by
    exact Finset.sum_nonneg fun j _ => norm_nonneg _
  have hball : ∀ j : Nat, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ≤ R := by
    intro j hj
    exact Finset.single_le_sum
      (f := fun k => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k W‖)
      (fun k _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hhalf_lt : (1 / 2 : Real) < 1 := by norm_num
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta_half hhalf_lt
  let hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta :=
    metricPerturbation_zero_bound_at (I := I) (M := M) g hdelta_nn
  obtain ⟨LambdaR, hLambdaR, KR, hKR, qA, qB, hq, hRmain⟩ :=
    DifferentialGeometry.Analysis.Parabolic.exists_riemannPalatiniDecomposition (I := I) (M := M)
      g a ha hR hhalf_lt
  obtain ⟨LambdaD, hLambdaD, KD, hKD, q, epsilon, hepsilon, hDmain⟩ :=
    Parabolic.RicciLinearization.PalatiniDecomposition.exists_deTurckLieCovariantDerivativeTerm_decomposition_identity_with_bounds (I := I) (M := M)
      g g_bg a ha hR hhalf_lt
  obtain ⟨C0R, hjR, hidR, hsupR, henvR⟩ :=
    hRmain W hWsymm hdelta_half hdelta hdeltaZ hball
  obtain ⟨C0D, hjD, hidD, hsupD, henvD⟩ :=
    hDmain W hWsymm hdelta_half hdelta hdeltaZ hball
  obtain ⟨K2D, hK2D, hDcap⟩ :=
    Parabolic.RicciLinearization.PalatiniDecomposition.exists_deTurckLieCovariantDerivativeDecompositionC2Family_cap_l2JetWindow
      (I := I) (M := M) g a ha hR hhalf_lt q epsilon hepsilon
  obtain ⟨hj2D, hsup2D, henv2D⟩ :=
    hDcap W hdelta_half hdelta hdeltaZ hball
  have hsup2R := Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family_riemannianFiberNormSq_le
    (I := I) (M := M) g W hdelta_lt hdelta_half hdelta hdeltaZ qA qB hq
  let C₀ : Real → SmoothCcTensor g 2 2 := fun s => C0R s + C0D s
  let C₂ : Real → SmoothCcTensor g 4 2 := fun s =>
    (2 : Real) •
        Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family (I := I) (M := M) g W hdelta hdeltaZ qA qB s +
      Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family
        (I := I) (M := M) g W hdelta hdeltaZ q epsilon s
  have hnormal : ∀ s ∈ Set.Icc (0 : Real) 1,
      metricDependentLowOrderAction (I := I) (M := M) g
          (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W =
        (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (ricciPalatiniHalfCoefficient (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (C₀ s) W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
            (metricDependentFirstOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 (C₂ s)
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W) := by
    intro s hs
    have hmetric := metricComparisonEndomorphism_pairing_balance (I := I) (M := M) g W hdelta_lt hdelta hdeltaZ hs
    have hriem := hidR s hs
    have hlie := hidD s hs
    simp only [CovariantGradient.iteratedCovGrad_zero] at hriem hlie
    rw [hmetric]
    have hriemInsert :
        (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
              (I := I) (M := M) g
              (metricPerturbationPath (I := I) g W 0 hdelta hdeltaZ s)) W =
          (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
              (ricciPalatiniHalfCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g W 0 hdelta hdeltaZ s)) W +
            (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (C0R s) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2
                ((2 : Real) • Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
                  (I := I) (M := M) g W hdelta hdeltaZ qA qB s)
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)) := by
      symm
      rw [← hriem]
      simp only [ricciPalatiniHalfCoefficient, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
      module
    simp only [metricDependentLowOrderAction, firstOrderCoefficientAction, metricDependentZeroOrderCoefficient,
      Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm,
      OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
    rw [hriemInsert, hlie]
    simp only [ricciPalatiniZeroOrderContraction, C₀, C₂,
      OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
    module
  have hBsq : 0 ≤ 2 * LambdaR ^ 2 + 2 * LambdaD ^ 2 := by positivity
  refine ⟨Real.sqrt (2 * LambdaR ^ 2 + 2 * LambdaD ^ 2), Real.sqrt_nonneg _,
    C₀, C₂, ?_, ?_, ?_, ?_⟩
  · exact hnormal
  · intro s hs x
    dsimp only [C₀]
    change riemannianFiberNormSq (I := I) (M := M) g 2 2 x
        ((C0R s).toSection x + (C0D s).toSection x) ≤ _
    have hadd := riemannianFiberNormSq_add_le
      (I := I) (M := M) g 2 2 x ((C0R s).toSection x) ((C0D s).toSection x)
    have hR0 := hsupR s hs x
    have hD0 := hsupD s hs x
    rw [Real.sq_sqrt hBsq]
    exact le_trans (by simpa only [mul_add] using hadd)
      (add_le_add (mul_le_mul_of_nonneg_left hR0 (by norm_num))
        (mul_le_mul_of_nonneg_left hD0 (by norm_num)))
  · intro s hs x
    dsimp only [C₂]
    change riemannianFiberNormSq (I := I) (M := M) g 4 2 x
        (((2 : Real) • Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
            (I := I) (M := M) g W hdelta hdeltaZ qA qB s).toSection x +
          (Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family
            (I := I) (M := M) g W hdelta hdeltaZ q epsilon s).toSection x) ≤ _
    have hadd := riemannianFiberNormSq_add_le (I := I) (M := M) g 4 2 x
      (((2 : Real) •
        Parabolic.RicciLinearization.PalatiniDecomposition.riemannPalatiniDecompositionC2Family
          (I := I) (M := M) g W hdelta hdeltaZ qA qB s).toSection x)
      ((Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCovariantDerivativeDecompositionC2Family
        (I := I) (M := M) g W hdelta hdeltaZ q epsilon s).toSection x)
    have hR2 := hsup2R s hs x
    have hD2 := hsup2D s hs x
    exact le_trans (by simpa only [mul_add] using hadd)
      (add_le_add (mul_le_mul_of_nonneg_left hR2 (by norm_num))
        (mul_le_mul_of_nonneg_left hD2 (by norm_num)))
  · intro s hs
    have hid := hnormal s hs
    rw [hid]
    simp only [inner_add_right, real_inner_smul_right]

theorem exists_ricciDeTurck_top_order_pairing_lipschitz_bound
    (g g_bg : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (hWsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x v w =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x w v)
    {delta : Real} (hdelta_nn : 0 ≤ delta) (hdelta_half : delta ≤ 1 / 2)
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g W) delta) :
    ∃ B₀ : Real, 0 ≤ B₀ ∧
      ∃ (C₀ : Real → SmoothCcTensor g 2 2)
        (C₂ : Real → SmoothCcTensor g 4 2),
        (∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            ((C₀ s).toSection x) ≤ B₀ ^ 2) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 4 2 x
              ((C₂ s).toSection x) ≤
            2 * (max (8 * deTurckTermFibreConst (Module.finrank Real E) *
                (delta / (1 - delta))) 0) ^ 2 +
              2 * (max (3 * deTurckTermFibreConst (Module.finrank Real E) *
                (delta / (1 - delta) ^ 2)) 0) ^ 2) ∧
        ∀ (x : M) (v w : TangentSpace I x) {s : Real},
          s ∈ Set.Ioo (0 : Real) 1 →
          Intrinsic.DeTurckCoefficients.RHS.rhsSumSlope (I := I) g g_bg W 0
              (lt_of_le_of_lt hdelta_half (by norm_num : (1 / 2 : Real) < 1)) hdelta
              (show (0 : Real) < 1 by norm_num)
              (Intrinsic.MetricRealization.Reconstruction.gFibreOpBound_ccTensorBilinSymm_zero (I := I) (M := M) g) x v w s =
            unitModel (I := I) (M := M) g 2
              ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 2 W +
                  Intrinsic.DeTurck.PrincipalCometric.deTurckPrincipalCometricTerm (I := I) (M := M) g
                    (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) W) +
                (backgroundLowOrderAction (I := I) (M := M) g g_bg W +
                  ricciPalatiniTopOrderDecomposition (I := I) (M := M) g
                    (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W
                    (C₀ s) (C₂ s))) x ![v, w] := by
  obtain ⟨B₀, hB₀, C₀, C₂, hquad, hC₀, hC₂, hpair⟩ :=
    exists_ricciDeTurck_top_order_pairing_decomposition (I := I) (M := M) g g_bg W hWsymm hdelta_nn hdelta_half hdelta
  refine ⟨B₀, hB₀, C₀, C₂, hC₀, hC₂, ?_⟩
  intro x v w s hs
  have hscc : s ∈ Set.Icc (0 : Real) 1 := ⟨le_of_lt hs.1, le_of_lt hs.2⟩
  have hslope := ricciDeTurckRhsSlope_decomposition (I := I) (M := M) g g_bg W hWsymm
    (lt_of_le_of_lt hdelta_half (by norm_num : (1 / 2 : Real) < 1)) hdelta x v w hs
  rw [hslope, hquad s hscc]
  rfl

end Spectral
end Analysis
end DifferentialGeometry

end

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (
  riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold DifferentialGeometry.Geometry.TensorField
open scoped BigOperators Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem riemannTopOrderPairing_cancellation
    (g gm : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (C₀ : SmoothCcTensor g 2 2) (C₂ : SmoothCcTensor g 4 2)
    (hdecomposition :
      OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
          (Tensor.CovGrad.RicciDeTurck.SectionDifference.ricciOrderZeroRiemannCoeff (I := I) (M := M) g gm) W =
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C₂
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)) :
    (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (ricciPalatiniHalfCoefficient (I := I) (M := M) g gm) W +
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 C₀ W +
        OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C₂
          (CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)) =
      (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
          (I := I) (M := M) g gm) W := by
  rw [← hdecomposition]
  simp only [ricciPalatiniHalfCoefficient, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
  module

omit [I.Boundaryless] in
omit [BoundarylessManifold I M] in
theorem deTurckLieTopOrderPairing_inner
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    (⟪T, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          q epsilon s) T⟫_ℝ : Real) =
      ⟪deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s,
        CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T⟫_ℝ := by
  rw [deTurckLieTopOrderPairingFamily, deTurckLieTopOrderPairingAdjoint,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left,
    inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  simp_rw [topOrderPairing_inner (I := I) (M := M) g]

omit [BoundarylessManifold I M] in
theorem deTurckLieTopOrderPairing_green
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real)
    (s : Real) :
    (⟪T, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          q epsilon s) T⟫_ℝ : Real) =
      -⟪covDivergence (I := I) (M := M) g 3
          (deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ
            q epsilon s),
        CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T⟫_ℝ := by
  let P : SmoothCcTensor g 0 4 :=
    deTurckLieTopOrderPairingAdjoint (I := I) (M := M) g T hdelta hdeltaZ q epsilon s
  let T₁ : SmoothCcTensor g 0 3 := CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 T
  have hjet : CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T =
      CovariantGradient.covGrad (I := I) (M := M) g 0 3 T₁ := by
    dsimp only [T₁]
    exact (CovariantGradient.iteratedCovGrad_succ g 0 2 1 T).symm
  have hgreen :
      (⟪CovariantGradient.covGrad (I := I) (M := M) g 0 3 T₁, P⟫_ℝ : Real) =
        -⟪T₁, covDivergence (I := I) (M := M) g 3 P⟫_ℝ := by
    rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
    exact tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence
      (I := I) (M := M) g 3 T₁ P
  calc
    (⟪T, OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
        (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ
          q epsilon s) T⟫_ℝ : Real) =
        ⟪P, CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 T⟫_ℝ := by
      exact deTurckLieTopOrderPairing_inner (I := I) (M := M) g T hdelta hdeltaZ
        q epsilon s
    _ = ⟪CovariantGradient.covGrad (I := I) (M := M) g 0 3 T₁, P⟫_ℝ := by
      rw [hjet, real_inner_comm]
    _ = -⟪T₁, covDivergence (I := I) (M := M) g 3 P⟫_ℝ := hgreen
    _ = -⟪covDivergence (I := I) (M := M) g 3 P, T₁⟫_ℝ := by
      rw [real_inner_comm]

theorem exists_deTurckLie_top_order_pairing_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    (hWsymm : ∀ (x : M) (v w : TangentSpace I x),
      Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x v w =
        Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g W x w v)
    {delta : Real} (hdelta_nn : 0 ≤ delta) (hdelta_half : delta ≤ 1 / 2)
    (hdelta : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g W) delta) :
    ∃ B₀ : Real, 0 ≤ B₀ ∧
      ∃ (C₀ : Real → SmoothCcTensor g 2 2)
        (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real),
        (∀ i, |epsilon i| ≤ 1) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1,
          metricDependentLowOrderAction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W =
            (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
                  (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (C₀ s) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
                (metricDependentFirstOrderCoefficient (I := I) (M := M) g
                  (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
                (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) +
              OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
                (deTurckLieTopOrderPairingFamily (I := I) (M := M) g W hdelta
                  (metricPerturbation_zero_bound_at (I := I) (M := M) g hdelta_nn)
                  q epsilon s) W) ∧
        (∀ s ∈ Set.Icc (0 : Real) 1, ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
            ((C₀ s).toSection x) ≤ B₀ ^ 2) := by
  classical
  let a : Nat := 2 * Module.finrank Real E + 10
  let R : Real := ∑ j ∈ Finset.range (a + 3),
    ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖
  have ha : 2 * Module.finrank Real E + 10 ≤ a := by rfl
  have hR : 0 ≤ R :=
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hball : ∀ j : Nat, j ≤ a + 2 →
      ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ≤ R := by
    intro j hj
    exact Finset.single_le_sum
      (f := fun k => ‖CovariantGradient.iteratedCovGrad (I := I) g 0 2 k W‖)
      (fun k _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hhalf_lt : (1 / 2 : Real) < 1 := by norm_num
  have hdelta_lt : delta < 1 := lt_of_le_of_lt hdelta_half hhalf_lt
  let hdeltaZ : metricCauchySchwarzBound (I := I) (M := M) g
      (Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta :=
    metricPerturbation_zero_bound_at (I := I) (M := M) g hdelta_nn
  obtain ⟨LambdaD, hLambdaD, KD, hKD, q, epsilon, hepsilon, hDmain⟩ :=
    Parabolic.RicciLinearization.PalatiniDecomposition.exists_deTurckLieCovariantDerivativeTerm_decomposition_identity_with_bounds (I := I) (M := M)
      g g_bg a ha hR hhalf_lt
  obtain ⟨C0D, hjD, hidD, hsupD, henvD⟩ :=
    hDmain W hWsymm hdelta_half hdelta hdeltaZ hball
  have hnormal : ∀ s ∈ Set.Icc (0 : Real) 1,
      metricDependentLowOrderAction (I := I) (M := M) g
          (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg W =
        (-2 : Real) • OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (Parabolic.RicciLinearization.ConnectionDifference.linearizedRicciConnectionDifferenceOrder0CoeffField
              (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s)) W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2 (C0D s) W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (ricciPalatiniZeroOrderContraction (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg) W +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 3 2
            (metricDependentFirstOrderCoefficient (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hdelta s) g_bg)
            (CovariantGradient.iteratedCovGrad (I := I) g 0 2 1 W) +
          OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 2 2
            (deTurckLieTopOrderPairingFamily (I := I) (M := M) g W hdelta hdeltaZ
              q epsilon s) W := by
    intro s hs
    have hmetric := metricComparisonEndomorphism_pairing_balance (I := I) (M := M)
      g W hdelta_lt hdelta hdeltaZ hs
    have hlie := hidD s hs
    simp only [CovariantGradient.iteratedCovGrad_zero] at hlie
    have hlieApply := deTurckLieTopOrderPairing_apply (I := I) (M := M)
      g W hdelta hdeltaZ q epsilon s
    rw [hmetric]
    simp only [metricDependentLowOrderAction, firstOrderCoefficientAction, metricDependentZeroOrderCoefficient,
      Parabolic.RicciLinearization.PalatiniDecomposition.deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm,
      OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left, OperatorField.Basic.Spectral.operatorFieldApplication_smul_left]
    rw [hlie, ← hlieApply]
    simp only [ricciPalatiniZeroOrderContraction, OperatorField.Basic.Spectral.operatorFieldApplication_add_left, OperatorField.Basic.Spectral.operatorFieldApplication_sub_left]
    module
  refine ⟨LambdaD, hLambdaD, C0D, q, epsilon, hepsilon, hnormal, ?_⟩
  exact hsupD

end Spectral
end Analysis
end DifferentialGeometry

end

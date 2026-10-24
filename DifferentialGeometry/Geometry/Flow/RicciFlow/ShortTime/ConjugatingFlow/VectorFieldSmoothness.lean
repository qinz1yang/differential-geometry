import Mathlib
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.ChartComponentFrameTrace
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalSecondDerivativeFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Weitzenbock.IntegratedCovariantTensor
import DifferentialGeometry.Analysis.Elliptic.Regularity.FChartResidual.MemW1pResidual
import DifferentialGeometry.Analysis.Elliptic.Regularity.SmoothFChartResidual.BilinearBoundChartInvGramPartialCoeff
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SmoothExtensionExpansion
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.NirenbergH2
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.InteriorRegularity.TensorAllOrdersRegularity
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.LocalSecondCovariantDerivativeProjection
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.SecondCovDerivExpansion.SmoothExtensionComponent
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderExistence
import DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.LinearMapSmoothness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Bijective.ChartCoverBijective
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartLocalPicard
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.ChartOverlapUniqueness
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth
import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.LieDerivative.Pairing
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.MildSolutionExistence
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.FiberNormGradientDecomp
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicCovAtomL2Fiber
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChristoffelCorrectionL2.IntrinsicSlotOpNormRiem
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Curvature.DifferentialOperatorProportionalBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Bilinear
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Tensor
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.DeTurckLieBicontraction
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.QuantitativeH2Estimate
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.Basic
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.CarrierBounds
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.EnergyBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.NumeratorBound
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.UniformBound
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent.ComponentSobolevBoundPerSection
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.WeakPartial.PartialL2Transfer
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FiberNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.Pointwise
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Bounds.Uniform.SmoothTensor
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.SlotZeroFrameTrace
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.ConnectionDifference.CovariantDerivative
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.CurvatureOperator.CovariantDerivativeGrid
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.CurvatureOperator.DifferentiatedCurvature
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Weitzenbock.IntegratedSecondOrder
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.FrameComponentBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula
import DifferentialGeometry.Geometry.Metric.DeTurck.PullbackEvaluation
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldSmoothness
import DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair
import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.ChainRule

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal _root_.Topology BigOperators
open DifferentialGeometry.RicciFlow.DeTurck
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.RicciFlow.DeTurck.DeTurckLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

namespace DeTurckVFSmoothnessKeystone

open Set Function

private abbrev Idx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    := Fin (Module.finrank ℝ E)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointDet {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p i j) s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).det) s := by
  classical
  have heq : (fun p : ℝ × E => (A p).det)
      = fun p : ℝ × E =>
        ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, A p (σ i) i := by
    funext p; rw [Matrix.det_apply']
  rw [heq]
  refine ContDiffOn.sum (fun σ _ => ?_)
  refine (contDiffOn_const).mul ?_
  exact contDiffOn_prod (fun i _ => hA (σ i) i)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointAdjugate {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p i j) s) (a b : n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).adjugate a b) s := by
  classical
  have heq : (fun p : ℝ × E => (A p).adjugate a b)
      = fun p : ℝ × E => ((A p).updateRow b (Pi.single a 1)).det := by
    funext p; rw [Matrix.adjugate_apply]
  rw [heq]
  refine contDiffOn_jointDet (A := fun p => (A p).updateRow b (Pi.single a 1)) ?_
  intro i j
  by_cases hij : i = b
  · have hcongr : (fun p : ℝ × E =>
          ((A p).updateRow b (Pi.single a 1)) i j)
        = fun _ : ℝ × E => (Pi.single a 1 : n → ℝ) j := by
      funext p; rw [hij, Matrix.updateRow_self]
    rw [hcongr]; exact contDiffOn_const
  · have hcongr : (fun p : ℝ × E =>
          ((A p).updateRow b (Pi.single a 1)) i j)
        = fun p : ℝ × E => A p i j := by
      funext p; rw [Matrix.updateRow_ne hij]
    rw [hcongr]; exact hA i j

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointMatrixInv_entry {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (a b : n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p)⁻¹ a b) s := by
  classical
  have hexp : (fun p : ℝ × E => (A p)⁻¹ a b)
      = fun p : ℝ × E => (A p).det⁻¹ * (A p).adjugate a b := by
    funext p
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hexp]
  have hdet_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).det) s :=
    contDiffOn_jointDet hA
  have hinv_sm : ContDiffOn ℝ ∞ (fun p : ℝ × E => (A p).det⁻¹) s :=
    hdet_sm.inv hdet
  exact hinv_sm.mul (contDiffOn_jointAdjugate hA a b)

omit [NeZero (Module.finrank ℝ E)] in
private lemma contDiffOn_jointPartialDeriv {sI : Set ℝ} {U : Set E}
    (hsI : IsOpen sI) (hU : IsOpen U)
    {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (sI ×ˢ U))
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun y : E => F (p.1, y)) p.2)
      (sI ×ˢ U) := by
  classical
  have hprod_open : IsOpen (sI ×ˢ U) := hsI.prod hU
  have hF' : ContDiffOn ℝ ∞ (fun p : ℝ × E => fderiv ℝ F p) (sI ×ˢ U) :=
    hF.fderiv_of_isOpen hprod_open (by rw [ENat.coe_top_add_one])
  have hcomp : ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)) (sI ×ˢ U) := by
    have hL : ContDiff ℝ ∞
        (fun M : (ℝ × E) →L[ℝ] ℝ => M.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
      (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ E) |>.contDiff
    exact hL.comp_contDiffOn hF'
  have hcomp_apply : ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E))
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)) (sI ×ˢ U) :=
    hcomp.clm_apply contDiffOn_const
  refine hcomp_apply.congr ?_
  intro p hp
  have hp_open : (sI ×ˢ U) ∈ 𝓝 p := hprod_open.mem_nhds hp
  have hdiff_joint : DifferentiableAt ℝ F p :=
    (hF.contDiffAt hp_open).differentiableAt (by simp)
  have hcurry : fderiv ℝ (fun y : E => F (p.1, y)) p.2
      = (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hg : HasFDerivAt (fun y : E => ((p.1 : ℝ), y))
        (ContinuousLinearMap.inr ℝ ℝ E) p.2 := by
      have h1 : HasFDerivAt (fun _ : E => (p.1 : ℝ)) (0 : E →L[ℝ] ℝ) p.2 :=
        hasFDerivAt_const _ _
      have h2 : HasFDerivAt (fun y : E => y) (ContinuousLinearMap.id ℝ E) p.2 :=
        hasFDerivAt_id _
      have h3 := h1.prodMk h2
      have hcl : (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
          = ContinuousLinearMap.inr ℝ ℝ E := by ext y <;> simp
      rw [hcl] at h3; exact h3
    have hp_eq : ((p.1 : ℝ), p.2) = p := by ext <;> rfl
    have hfd_joint' : HasFDerivAt F (fderiv ℝ F p)
        ((fun y : E => ((p.1 : ℝ), y)) p.2) := by
      change HasFDerivAt F (fderiv ℝ F p) ((p.1, p.2))
      rw [hp_eq]; exact hdiff_joint.hasFDerivAt
    have hcomp_raw : HasFDerivAt ((F) ∘ (fun y : E => ((p.1 : ℝ), y)))
        ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E)) p.2 :=
      HasFDerivAt.comp p.2 hfd_joint' hg
    have huncurry_eq : (F) ∘ (fun y : E => ((p.1 : ℝ), y))
        = fun y : E => F (p.1, y) := by funext y; rfl
    rw [huncurry_eq] at hcomp_raw
    exact hcomp_raw.fderiv
  rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv, hcurry]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma symm_mem_baseSet_of_mem_interior {α : M} {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    (extChartAt I α).symm y ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
  have hy_target : y ∈ (extChartAt I α).target := interior_subset hy
  have hsource : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_target
  rw [extChartAt_source_eq_chartAt_source (I := I)] at hsource
  rw [trivializationAt_baseSet_eq_chartAt_source]
  exact hsource

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma gramOnE_matrix_eq (g : SmoothRiemannianMetric I M) (α : M) (y : E) :
    (Matrix.of fun i j => chartGramOnE (I := I) g α i j y)
      = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) g α ((extChartAt I α).symm y) := by
  ext i j; rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartInvGramOnE_eq_matrixInv
    (g : SmoothRiemannianMetric I M) (α : M) (a b : Fin (Module.finrank ℝ E)) (y : E) :
    chartInvGramOnE (I := I) g α a b y
      = (Matrix.of fun i j => chartGramOnE (I := I) g α i j y)⁻¹ a b := by
  rw [chartInvGramOnE_def, gramOnE_matrix_eq (I := I) g α y]
  rfl

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartInvGramOnE_joint_contDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram_E : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartInvGramOnE (I := I) (g_DT p.1) α a b p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun p => Matrix.of fun i j => chartGramOnE (I := I) (g_DT p.1) α i j p.2
  have hcongr : (fun p : ℝ × E => chartInvGramOnE (I := I) (g_DT p.1) α a b p.2)
      = fun p : ℝ × E => (A p)⁻¹ a b := by
    funext p
    exact chartInvGramOnE_eq_matrixInv (I := I) (g_DT p.1) α a b p.2
  rw [hcongr]
  refine contDiffOn_jointMatrixInv_entry (A := A) (fun i j => ?_) ?_ a b
  · exact h_gram_E i j
  · intro p hp
    have hy_int : p.2 ∈ interior (extChartAt I α).target := hp.2
    have hbase := symm_mem_baseSet_of_mem_interior (I := I) (α := α) hy_int
    have hpos : 0 < (A p).det := by
      have : (A p) = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((extChartAt I α).symm p.2) :=
        gramOnE_matrix_eq (I := I) (g_DT p.1) α p.2
      rw [this]
      exact DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT p.1) α hbase
    exact ne_of_gt hpos

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_joint_contDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram_E : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E =>
        chartChristoffel (I := I) (g_DT p.1) α i j k p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrewrite : (fun p : ℝ × E =>
        chartChristoffel (I := I) (g_DT p.1) α i j k p.2)
      = fun p : ℝ × E =>
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT p.1) α k l p.2 *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT p.1) α l j) p.2 +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT p.1) α l i) p.2 -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2) := by
    funext p
    rw [chartChristoffel_def]
    refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rfl
  rw [hrewrite]
  have hsI : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  have hU : IsOpen (interior (extChartAt I α).target) := isOpen_interior
  have hpd : ∀ a b c : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) (g_DT p.1) α b c) p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro a b c
    have := contDiffOn_jointPartialDeriv (E := E) hsI hU (h_gram_E b c) a
    exact this
  refine (contDiffOn_const).mul ?_
  refine ContDiffOn.sum (fun l _ => ?_)
  refine ContDiffOn.mul (chartInvGramOnE_joint_contDiffOn (I := I) g_DT α T h_gram_E k l) ?_
  exact ((hpd i l j).add (hpd j l i)).sub (hpd l i j)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma contDiffOn_snd_of_contDiffOn_interior {α : M} (T : ℝ)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F (interior (extChartAt I α).target)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => F p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  have hsnd : ContDiffOn ℝ ∞ (fun p : ℝ × E => p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    contDiffOn_snd
  refine hF.comp hsnd ?_
  intro p hp; exact hp.2

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_joint_contDiffOn_E
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gram_E : ∀ i j : Fin (Module.finrank ℝ E),
      ContDiffOn ℝ ∞
        (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartDeTurckVFComp (I := I) (g_DT p.1) g_bg α k p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrewrite : (fun p : ℝ × E => chartDeTurckVFComp (I := I) (g_DT p.1) g_bg α k p.2)
      = fun p : ℝ × E =>
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g_DT p.1) α a b p.2 *
            (chartChristoffel (I := I) (g_DT p.1) α a b k p.2 -
              chartChristoffel (I := I) g_bg α a b k p.2) := by
    funext p; rw [chartDeTurckVFComp_def]
  rw [hrewrite]
  refine ContDiffOn.sum (fun a _ => ?_)
  refine ContDiffOn.sum (fun b _ => ?_)
  refine ContDiffOn.mul (chartInvGramOnE_joint_contDiffOn (I := I) g_DT α T h_gram_E a b) ?_
  refine ContDiffOn.sub (chartChristoffel_joint_contDiffOn (I := I) g_DT α T h_gram_E a b k) ?_
  exact contDiffOn_snd_of_contDiffOn_interior (I := I) T
    (chartChristoffel_contDiffOn_interior (I := I) g_bg α a b k)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartGramOnE_joint_contDiffOn_of_manifold
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gDT : ∀ (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (i j : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  set Ψ : ℝ × E → ℝ × M := fun p => (p.1, (extChartAt I α).symm p.2) with hΨ
  have hΨ_smooth : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) ((𝓘(ℝ, ℝ)).prod I) ∞ Ψ
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    refine ContMDiffOn.prodMk ?_ ?_
    · exact contMDiffOn_fst
    · have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I α).symm
          (extChartAt I α).target := contMDiffOn_extChartAt_symm (I := I) α
      refine hsymm.comp contMDiffOn_snd ?_
      intro p hp; exact Set.mem_preimage.mpr (interior_subset hp.2)
  have hmaps : Set.MapsTo Ψ
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
    intro p hp
    exact ⟨hp.1, Set.mem_univ _⟩
  have hcomp : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      ((fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) ∘ Ψ)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    (h_gDT i j).comp hΨ_smooth hmaps
  have hcongr : Set.EqOn
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      ((fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) ∘ Ψ)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro p hp
    have hy_target : p.2 ∈ (extChartAt I α).target := interior_subset hp.2
    simp only [Function.comp_apply, hΨ]
    rw [(extChartAt I α).right_inv hy_target]
  have hcomp' : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    hcomp.congr hcongr
  rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hcomp'

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_joint_contMDiffOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gDT : ∀ (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (p : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α p (extChartAt I α q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have h_gram_E := chartGramOnE_joint_contDiffOn_of_manifold (I := I) g_DT α T h_gDT
  have hE := chartDeTurckVFComp_joint_contDiffOn_E (I := I) g_DT g_bg α T h_gram_E p
  have hE' : ContMDiffOn ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α p q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    rw [← contMDiffOn_iff_contDiffOn, modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod] at hE
    exact hE
  set Φ : ℝ × M → ℝ × E := fun q => (q.1, extChartAt I α q.2) with hΦ
  have hΦ_smooth : ContMDiffOn ((𝓘(ℝ, ℝ)).prod I) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)) ∞ Φ
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    refine ContMDiffOn.prodMk contMDiffOn_fst ?_
    have hext : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α) (chartAt H α).source :=
      contMDiffOn_extChartAt (I := I) (x := α)
    refine hext.comp contMDiffOn_snd ?_
    intro q hq
    exact Set.mem_preimage.mpr (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)
  have hmaps : Set.MapsTo Φ
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (Set.Ioo (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact ⟨hq.1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hcomp := hE'.comp hΦ_smooth hmaps
  exact hcomp

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma deTurckVF_trivSnd_eq_chartModelBasis_sum
    (g g_bg : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    (trivializationAt E (TangentSpace I) α
        ⟨x, (deTurckVF (I := I) g g_bg :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x⟩).2
      = ∑ p : Fin (Module.finrank ℝ E),
          chartDeTurckVFComp (I := I) g g_bg α p (extChartAt I α x) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  set L : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) α).continuousLinearEquivAt ℝ x hbase with hL
  have hL_apply : ∀ v : TangentSpace I x,
      (trivializationAt E (TangentSpace I) α ⟨x, v⟩).2 = L v := fun _ => rfl
  rw [deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) g g_bg α hx]
  rw [hL_apply, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_smul]
  congr 1
  rw [← hL_apply (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x)]
  exact DifferentialGeometry.Tensor.Coordinates.trivializationAt_chartBasisVec_snd (I := I) α p hbase

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma continuousOn_jointDet {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContinuousOn (fun p : ℝ × E => A p i j) s) :
    ContinuousOn (fun p : ℝ × E => (A p).det) s := by
  classical
  have heq : (fun p : ℝ × E => (A p).det)
      = fun p : ℝ × E =>
        ∑ σ : Equiv.Perm n, (Equiv.Perm.sign σ : ℝ) * ∏ i, A p (σ i) i := by
    funext p; rw [Matrix.det_apply']
  rw [heq]
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine (continuousOn_const).mul ?_
  exact continuousOn_finsetProd _ (fun i _ => hA (σ i) i)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma continuousOn_jointAdjugate {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContinuousOn (fun p : ℝ × E => A p i j) s) (a b : n) :
    ContinuousOn (fun p : ℝ × E => (A p).adjugate a b) s := by
  classical
  have heq : (fun p : ℝ × E => (A p).adjugate a b)
      = fun p : ℝ × E => ((A p).updateRow b (Pi.single a 1)).det := by
    funext p; rw [Matrix.adjugate_apply]
  rw [heq]
  refine continuousOn_jointDet (A := fun p => (A p).updateRow b (Pi.single a 1)) ?_
  intro i j
  by_cases hij : i = b
  · have hcongr : (fun p : ℝ × E => ((A p).updateRow b (Pi.single a 1)) i j)
        = fun _ : ℝ × E => (Pi.single a 1 : n → ℝ) j := by
      funext p; rw [hij, Matrix.updateRow_self]
    rw [hcongr]; exact continuousOn_const
  · have hcongr : (fun p : ℝ × E => ((A p).updateRow b (Pi.single a 1)) i j)
        = fun p : ℝ × E => A p i j := by
      funext p; rw [Matrix.updateRow_ne hij]
    rw [hcongr]; exact hA i j

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma continuousOn_jointMatrixInv_entry {s : Set (ℝ × E)}
    {A : ℝ × E → Matrix n n ℝ}
    (hA : ∀ i j, ContinuousOn (fun p : ℝ × E => A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (a b : n) :
    ContinuousOn (fun p : ℝ × E => (A p)⁻¹ a b) s := by
  classical
  have hexp : (fun p : ℝ × E => (A p)⁻¹ a b)
      = fun p : ℝ × E => (A p).det⁻¹ * (A p).adjugate a b := by
    funext p
    rw [Matrix.inv_def]
    simp [Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hexp]
  exact ((continuousOn_jointDet hA).inv₀ hdet).mul (continuousOn_jointAdjugate hA a b)

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartInvGramOnE_joint_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (a b : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p : ℝ × E => chartInvGramOnE (I := I) (g_DT p.1) α a b p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  let A : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun p => Matrix.of fun i j => chartGramOnE (I := I) (g_DT p.1) α i j p.2
  have hcongr : (fun p : ℝ × E => chartInvGramOnE (I := I) (g_DT p.1) α a b p.2)
      = fun p : ℝ × E => (A p)⁻¹ a b := by
    funext p
    exact chartInvGramOnE_eq_matrixInv (I := I) (g_DT p.1) α a b p.2
  rw [hcongr]
  refine continuousOn_jointMatrixInv_entry (A := A) (fun i j => ?_) ?_ a b
  · exact h_gram0 i j
  · intro p hp
    have hbase := symm_mem_baseSet_of_mem_interior (I := I) (α := α) hp.2
    have hpos : 0 < (A p).det := by
      have : (A p) = DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α ((extChartAt I α).symm p.2) :=
        gramOnE_matrix_eq (I := I) (g_DT p.1) α p.2
      rw [this]
      exact DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_det_pos (I := I) (g_DT p.1) α hbase
    exact ne_of_gt hpos

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartChristoffel_joint_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun p : ℝ × E => chartChristoffel (I := I) (g_DT p.1) α i j k p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrewrite : (fun p : ℝ × E =>
        chartChristoffel (I := I) (g_DT p.1) α i j k p.2)
      = fun p : ℝ × E =>
          (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT p.1) α k l p.2 *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT p.1) α l j) p.2 +
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT p.1) α l i) p.2 -
               DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2) := by
    funext p
    rw [chartChristoffel_def]
    refine congrArg (fun t => (1 / 2 : ℝ) * t) ?_
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rfl
  rw [hrewrite]
  refine (continuousOn_const).mul ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.mul (chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 k l) ?_
  exact ((h_partial i l j).add (h_partial j l i)).sub (h_partial l i j)

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_joint_continuousOn_E
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun p : ℝ × E => chartDeTurckVFComp (I := I) (g_DT p.1) g₀ α k p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrewrite : (fun p : ℝ × E => chartDeTurckVFComp (I := I) (g_DT p.1) g₀ α k p.2)
      = fun p : ℝ × E =>
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (g_DT p.1) α a b p.2 *
            (chartChristoffel (I := I) (g_DT p.1) α a b k p.2 -
              chartChristoffel (I := I) g₀ α a b k p.2) := by
    funext p; rw [chartDeTurckVFComp_def]
  rw [hrewrite]
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.mul (chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 a b) ?_
  refine ContinuousOn.sub
    (chartChristoffel_joint_continuousOn (I := I) g_DT α T h_gram0 h_partial a b k) ?_
  have hbg : ContinuousOn (chartChristoffel (I := I) g₀ α a b k)
      (interior (extChartAt I α).target) :=
    (chartChristoffel_contDiffOn_interior (I := I) g₀ α a b k).continuousOn
  have hsnd : ContinuousOn (fun p : ℝ × E => p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := continuousOn_snd
  exact hbg.comp hsnd (fun p hp => hp.2)

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma chartDeTurckVFComp_joint_continuousOn_M
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × M =>
        chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k (extChartAt I α q.2))
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  classical
  have hE := chartDeTurckVFComp_joint_continuousOn_E (I := I) g_DT g₀ α T h_gram0 h_partial k
  set Φ : ℝ × M → ℝ × E := fun q => (q.1, extChartAt I α q.2) with hΦdef
  have hΦ : ContinuousOn Φ
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    rw [hΦdef]
    refine ContinuousOn.prodMk continuousOn_fst ?_
    have hext : ContinuousOn (extChartAt I α) (extChartAt I α).source :=
      continuousOn_extChartAt (I := I) α
    refine hext.comp continuousOn_snd ?_
    intro q hq
    have : q.2 ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      exact chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2
    exact this
  have hmaps : Set.MapsTo Φ
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact ⟨hq.1, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hcomp := hE.comp hΦ hmaps
  exact hcomp

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_mul_eq {f h : E → ℝ} {y : E}
    (l : Fin (Module.finrank ℝ E))
    (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun x => f x * h x) y
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l f y * h y + f y * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l h y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [show (fun x => f x * h x) = f * h from rfl, fderiv_mul hf hh]
  simp [mul_comm, add_comm]

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartInvGramOnE_joint_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (l j' p' : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartInvGramOnE (I := I) (g_DT q.1) α j' p') q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrw : Set.EqOn
      (fun q : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartInvGramOnE (I := I) (g_DT q.1) α j' p') q.2)
      (fun q : ℝ × E =>
        -∑ a : Fin (Module.finrank ℝ E),
          ∑ b : Fin (Module.finrank ℝ E),
            chartInvGramOnE (I := I) (g_DT q.1) α j' a q.2 *
              chartInvGramOnE (I := I) (g_DT q.1) α b p' q.2 *
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α a b) q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact partialDeriv_chartInvGramOnE_eq (I := I) (g_DT q.1) α q.2 l j' p' hq.2
  refine ContinuousOn.congr ?_ hrw
  refine ContinuousOn.neg ?_
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · exact chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 j' a
  · exact chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 b p'
  · exact h_partial l a b

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_const_mul_eq {f : E → ℝ} {y : E} (c : ℝ)
    (l : Fin (Module.finrank ℝ E)) (hf : DifferentiableAt ℝ f y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun x => c * f x) y = c * DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l f y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv; rw [fderiv_const_mul hf]; simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_finset_sum_eq {ι : Type*} (t : Finset ι)
    {F : ι → E → ℝ} {y : E} (l : Fin (Module.finrank ℝ E))
    (hF : ∀ i ∈ t, DifferentiableAt ℝ (F i) y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun x => ∑ i ∈ t, F i x) y
      = ∑ i ∈ t, DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (F i) y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
  rw [fderiv_fun_sum hF]; simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_add_eq {f h : E → ℝ} {y : E}
    (l : Fin (Module.finrank ℝ E))
    (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun x => f x + h x) y
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l f y + DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l h y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv; rw [fderiv_fun_add hf hh]; simp

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_sub_eq {f h : E → ℝ} {y : E}
    (l : Fin (Module.finrank ℝ E))
    (hf : DifferentiableAt ℝ f y) (hh : DifferentiableAt ℝ h y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (fun x => f x - h x) y
      = DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l f y - DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l h y := by
  unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv; rw [fderiv_fun_sub hf hh]; simp

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartChristoffel_eq
    (g : SmoothRiemannianMetric I M) (α : M) (y : E)
    (m i j k : Fin (Module.finrank ℝ E))
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (chartChristoffel (I := I) g α i j k) y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) g α k l) y *
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (chartGramOnE (I := I) g α l j) y +
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
              (chartGramOnE (I := I) g α l i) y -
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (chartGramOnE (I := I) g α i j) y) +
          chartInvGramOnE (I := I) g α k l y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
                  (chartGramOnE (I := I) g α l j)) y +
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
                  (chartGramOnE (I := I) g α l i)) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
                  (chartGramOnE (I := I) g α i j)) y)) := by
  classical
  let inv : Idx E → E → ℝ := chartInvGramOnE (I := I) g α k
  let dg : Idx E → Idx E → Idx E → E → ℝ :=
    fun a b c => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) a
      (chartGramOnE (I := I) g α b c)
  let B : Idx E → E → ℝ :=
    fun l z => dg i l j z + dg j l i z - dg l i j z
  let dB : Idx E → E → ℝ :=
    fun l z =>
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (dg i l j) z +
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (dg j l i) z -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (dg l i j) z
  have hInv : ∀ l : Idx E, DifferentiableAt ℝ (inv l) y := by
    intro l
    exact (((chartInvGramOnE_contDiffOn (I := I) g α k l).mono
      interior_subset).contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hParG : ∀ a b c : Idx E, DifferentiableAt ℝ (dg a b c) y := by
    intro a b c
    have hGr : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α b c)
        (interior (extChartAt I α).target) :=
      (chartGramOnE_contDiffOn (I := I) g α b c).mono interior_subset
    have hG : ContDiffOn ℝ ∞ (dg a b c)
        (interior (extChartAt I α).target) :=
      (hGr.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])).clm_apply
        contDiffOn_const
    exact (hG.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hB : ∀ l : Idx E, DifferentiableAt ℝ (B l) y := fun l =>
    ((hParG i l j).fun_add (hParG j l i)).fun_sub (hParG l i j)
  have hF : ∀ l : Idx E,
      DifferentiableAt ℝ (fun z : E => inv l z * B l z) y :=
    fun l => (hInv l).mul (hB l)
  have hΓfun : chartChristoffel (I := I) g α i j k =
      fun z : E => (1 / 2 : ℝ) * ∑ l : Idx E, inv l z * B l z := by
    funext z
    rw [chartChristoffel_def]
    rfl
  change DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
    (chartChristoffel (I := I) g α i j k) y =
      (1 / 2 : ℝ) * ∑ l : Idx E,
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (inv l) y *
          B l y + inv l y * dB l y)
  rw [hΓfun, partialDeriv_const_mul_eq (1 / 2 : ℝ) m
    (DifferentiableAt.fun_sum (fun l _ => hF l))]
  refine congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) ?_
  rw [partialDeriv_finset_sum_eq (F := fun (l : Idx E) (z : E) =>
    inv l z * B l z) Finset.univ m (fun l _ => hF l)]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [partialDeriv_mul_eq m (hInv l) (hB l)]
  have hdB : DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
      (B l) y = dB l y := by
    dsimp only [B, dB]
    rw [partialDeriv_sub_eq m ((hParG i l j).fun_add (hParG j l i)) (hParG l i j),
      partialDeriv_add_eq m (hParG i l j) (hParG j l i)]
  rw [hdB]

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartChristoffel_joint_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial2 : ∀ m l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j)) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (m i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT q.1) α i j k) q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrw : Set.EqOn
      (fun q : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT q.1) α i j k) q.2)
      (fun q : ℝ × E =>
        (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α k l) q.2 *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT q.1) α l j) q.2 +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT q.1) α l i) q.2 -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α i j) q.2)
          + chartInvGramOnE (I := I) (g_DT q.1) α k l q.2 *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i (chartGramOnE (I := I) (g_DT q.1) α l j)) q.2 +
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j (chartGramOnE (I := I) (g_DT q.1) α l i)) q.2 -
             DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT q.1) α i j)) q.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact partialDeriv_chartChristoffel_eq (I := I) (g_DT q.1) α q.2 m i j k hq.2
  refine ContinuousOn.congr ?_ hrw
  refine (continuousOn_const).mul ?_
  refine continuousOn_finsetSum _ (fun l _ => ?_)
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul
      (partialDeriv_chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 h_partial m k l)
      ?_
    exact ((h_partial i l j).add (h_partial j l i)).sub (h_partial l i j)
  · refine ContinuousOn.mul (chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 k l) ?_
    exact ((h_partial2 m i l j).add (h_partial2 m j l i)).sub (h_partial2 m l i j)

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_sum_mul_sub_eq
    (A B C : Idx E → Idx E → E → ℝ) {y : E} (m : Idx E)
    (hA : ∀ a b, DifferentiableAt ℝ (A a b) y)
    (hB : ∀ a b, DifferentiableAt ℝ (B a b) y)
    (hC : ∀ a b, DifferentiableAt ℝ (C a b) y) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (fun z : E => ∑ a : Idx E, ∑ b : Idx E,
          A a b z * (B a b z - C a b z)) y =
      ∑ a : Idx E, ∑ b : Idx E,
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (A a b) y *
            (B a b y - C a b y) +
          A a b y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (B a b) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (C a b) y)) := by
  classical
  have hF : ∀ a b, DifferentiableAt ℝ
      (fun z : E => A a b z * (B a b z - C a b z)) y :=
    fun a b => (hA a b).mul ((hB a b).fun_sub (hC a b))
  rw [partialDeriv_finset_sum_eq
    (F := fun a z => ∑ b : Idx E, A a b z * (B a b z - C a b z))
    Finset.univ m (fun a _ => DifferentiableAt.fun_sum (fun b _ => hF a b))]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [partialDeriv_finset_sum_eq
    (F := fun b z => A a b z * (B a b z - C a b z))
    Finset.univ m (fun b _ => hF a b)]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [partialDeriv_mul_eq m (hA a b) ((hB a b).fun_sub (hC a b)),
    partialDeriv_sub_eq m (hB a b) (hC a b)]

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartDeTurckVFComp_eq
    (g g₀ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (m k : Idx E) (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartDeTurckVFComp (I := I) g g₀ α k) y =
      ∑ a : Idx E, ∑ b : Idx E,
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (chartInvGramOnE (I := I) g α a b) y *
          (chartChristoffel (I := I) g α a b k y -
            chartChristoffel (I := I) g₀ α a b k y) +
          chartInvGramOnE (I := I) g α a b y *
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartChristoffel (I := I) g α a b k) y -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartChristoffel (I := I) g₀ α a b k) y)) := by
  have hInv : ∀ a b, DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y :=
    fun a b => (((chartInvGramOnE_contDiffOn (I := I) g α a b).mono
      interior_subset).contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hΓ : ∀ a b, DifferentiableAt ℝ (chartChristoffel (I := I) g α a b k) y :=
    fun a b => ((chartChristoffel_contDiffOn_interior (I := I) g α a b k).contDiffAt
      (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hΓbg : ∀ a b, DifferentiableAt ℝ (chartChristoffel (I := I) g₀ α a b k) y :=
    fun a b => ((chartChristoffel_contDiffOn_interior (I := I) g₀ α a b k).contDiffAt
      (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)
  have hcomp : chartDeTurckVFComp (I := I) g g₀ α k =
      fun z : E => ∑ a : Idx E, ∑ b : Idx E,
        chartInvGramOnE (I := I) g α a b z *
          (chartChristoffel (I := I) g α a b k z -
            chartChristoffel (I := I) g₀ α a b k z) := by
    funext z
    rw [chartDeTurckVFComp_def]
  rw [hcomp]
  exact partialDeriv_sum_mul_sub_eq
    (chartInvGramOnE (I := I) g α)
    (fun a b => chartChristoffel (I := I) g α a b k)
    (fun a b => chartChristoffel (I := I) g₀ α a b k) m hInv hΓ hΓbg

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartDeTurckVFComp_joint_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial2 : ∀ m l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j)) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (m k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k) q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrw : Set.EqOn
      (fun q : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k) q.2)
      (fun q : ℝ × E =>
        ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) (g_DT q.1) α a b) q.2 *
              (chartChristoffel (I := I) (g_DT q.1) α a b k q.2 -
                chartChristoffel (I := I) g₀ α a b k q.2)
            + chartInvGramOnE (I := I) (g_DT q.1) α a b q.2 *
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) (g_DT q.1) α a b k) q.2 -
                DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₀ α a b k) q.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact partialDeriv_chartDeTurckVFComp_eq (I := I) (g_DT q.1) g₀ α q.2 m k hq.2
  refine ContinuousOn.congr ?_ hrw
  refine continuousOn_finsetSum _ (fun a _ => ?_)
  refine continuousOn_finsetSum _ (fun b _ => ?_)
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.mul
      (partialDeriv_chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 h_partial m a b)
      ?_
    refine ContinuousOn.sub
      (chartChristoffel_joint_continuousOn (I := I) g_DT α T h_gram0 h_partial a b k) ?_
    have hbg : ContinuousOn (chartChristoffel (I := I) g₀ α a b k)
        (interior (extChartAt I α).target) :=
      (chartChristoffel_contDiffOn_interior (I := I) g₀ α a b k).continuousOn
    exact hbg.comp continuousOn_snd (fun p hp => hp.2)
  · refine ContinuousOn.mul (chartInvGramOnE_joint_continuousOn (I := I) g_DT α T h_gram0 a b) ?_
    refine ContinuousOn.sub
      (partialDeriv_chartChristoffel_joint_continuousOn (I := I) g_DT α T h_gram0 h_partial
        h_partial2 m a b k) ?_
    have hbg : ContinuousOn (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₀ α a b k))
        (interior (extChartAt I α).target) := by
      unfold DifferentialGeometry.Tensor.Coordinates.partialDeriv
      have hΓ : ContDiffOn ℝ ∞ (chartChristoffel (I := I) g₀ α a b k)
          (interior (extChartAt I α).target) :=
        chartChristoffel_contDiffOn_interior (I := I) g₀ α a b k
      exact ((hΓ.fderiv_of_isOpen isOpen_interior (by rw [ENat.coe_top_add_one])).clm_apply
        contDiffOn_const).continuousOn
    exact hbg.comp continuousOn_snd (fun p hp => hp.2)

omit [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_eq_partialDeriv_sum (F : E → ℝ) (y : E) :
    fderiv ℝ F y = ∑ m : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m F y) •
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord m).toContinuousLinearMap := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  simp only [sum_apply, smul_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  conv_lhs => rw [← (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).sum_repr v]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_smul, Module.Basis.coord_apply, smul_eq_mul, DifferentialGeometry.Tensor.Coordinates.partialDeriv]
  ring

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma fderiv_chartDeTurckVFComp_joint_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g₀ : SmoothRiemannianMetric I M)
    (α : M) (T : ℝ)
    (h_gram0 : ∀ i j : Fin (Module.finrank ℝ E),
      ContinuousOn (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial2 : ∀ m l i j : Fin (Module.finrank ℝ E),
      ContinuousOn
        (fun p : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j)) p.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun q : ℝ × E =>
        fderiv ℝ (fun y : E => chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k y) q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  classical
  have hrw : Set.EqOn
      (fun q : ℝ × E =>
        fderiv ℝ (fun y : E => chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k y) q.2)
      (fun q : ℝ × E =>
        ∑ m : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k) q.2) •
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord m).toContinuousLinearMap)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    exact fderiv_eq_partialDeriv_sum
      (fun y : E => chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k y) q.2
  refine ContinuousOn.congr ?_ hrw
  refine continuousOn_finsetSum _ (fun m _ => ?_)
  have hs : ContinuousOn
      (fun q : ℝ × E => DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k) q.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    partialDeriv_chartDeTurckVFComp_joint_continuousOn
      (I := I) g_DT g₀ α T h_gram0 h_partial h_partial2 m k
  exact hs.smul
    (continuousOn_const : ContinuousOn
      (fun _ : ℝ × E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord m).toContinuousLinearMap)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma psi_continuousOn_Icc (α : M) (T : ℝ) :
    ContinuousOn (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) ∧
    Set.MapsTo (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  refine ⟨ContinuousOn.prodMk continuousOn_fst ?_, ?_⟩
  · have hsymm : ContinuousOn (extChartAt I α).symm (extChartAt I α).target :=
      continuousOn_extChartAt_symm (I := I) α
    refine hsymm.comp continuousOn_snd ?_
    intro p hp; exact interior_subset hp.2
  · intro p hp
    refine ⟨hp.1, ?_⟩
    rw [mem_chartLeviCivitaGoodSet_iff]
    have hy_target : p.2 ∈ (extChartAt I α).target := interior_subset hp.2
    refine ⟨(extChartAt I α).map_target hy_target, ?_, ?_⟩
    · exact symm_mem_baseSet_of_mem_interior (I := I) (α := α) hp.2
    · rw [(extChartAt I α).right_inv hy_target]; exact hp.2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma chartGramOnE_joint_continuousOn_of_manifold_Icc
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (h_gram0 : ∀ (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun p : ℝ × E => chartGramOnE (I := I) (g_DT p.1) α i j p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  obtain ⟨hΨ_cont, hΨ_maps⟩ := psi_continuousOn_Icc (I := I) α T
  have hmaps' : Set.MapsTo (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hcomp : ContinuousOn
      ((fun q : ℝ × M => chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2)) ∘
        (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    (h_gram0 i j).comp hΨ_cont hmaps'
  refine hcomp.congr (fun p hp => ?_)
  have hy_target : p.2 ∈ (extChartAt I α).target := interior_subset hp.2
  simp only [Function.comp_apply]
  rw [(extChartAt I α).right_inv hy_target]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma iteratedFDeriv_chartGramOnE_joint_continuousOn_of_manifold_Icc
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ) (k : ℕ)
    (i j : Fin (Module.finrank ℝ E))
    (hC2 : ContinuousOn
      (fun q : ℝ × M => iteratedFDeriv ℝ k (chartGramOnE (I := I) (g_DT q.1) α i j)
        (extChartAt I α q.2))
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    ContinuousOn
      (fun p : ℝ × E => iteratedFDeriv ℝ k (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  obtain ⟨hΨ_cont, hΨ_maps⟩ := psi_continuousOn_Icc (I := I) α T
  have hcomp : ContinuousOn
      ((fun q : ℝ × M => iteratedFDeriv ℝ k (chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2)) ∘
        (fun p : ℝ × E => (p.1, (extChartAt I α).symm p.2)))
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) :=
    hC2.comp hΨ_cont hΨ_maps
  refine hcomp.congr (fun p hp => ?_)
  have hy_target : p.2 ∈ (extChartAt I α).target := interior_subset hp.2
  simp only [Function.comp_apply]
  rw [(extChartAt I α).right_inv hy_target]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma partialDeriv_chartGramOnE_eq_iteratedFDeriv_one
    (g : SmoothRiemannianMetric I M) (α : M) (i j l : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j) y =
      iteratedFDeriv ℝ 1 (chartGramOnE (I := I) g α i j) y ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l] := by
  rw [iteratedFDeriv_one_apply]; rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma partialDeriv2_chartGramOnE_eq_iteratedFDeriv_two
    (g : SmoothRiemannianMetric I M) (α : M) (i j m l : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j)) y =
      iteratedFDeriv ℝ 2 (chartGramOnE (I := I) g α i j) y
        ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l] := by
  have hcd : ContDiffOn ℝ ∞ (chartGramOnE (I := I) g α i j)
      ((extChartAt I α).target) := chartGramOnE_contDiffOn (I := I) g α i j
  have hfderiv_diff : DifferentiableAt ℝ
      (fun z : E => fderiv ℝ (chartGramOnE (I := I) g α i j) z) y := by
    have hcdAt : ContDiffAt ℝ ∞ (chartGramOnE (I := I) g α i j) y :=
      (hcd.mono interior_subset).contDiffAt
        (isOpen_interior.mem_nhds hy)
    have hderiv := hcdAt.fderiv_right (m := ∞) le_rfl
    exact hderiv.differentiableAt (by simp)
  have hl : (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j))
      = fun z : E => fderiv ℝ (chartGramOnE (I := I) g α i j) z ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l) := by
    funext z; rfl
  rw [show DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) g α i j)) y
      = fderiv ℝ (fun z : E => fderiv ℝ (chartGramOnE (I := I) g α i j) z
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l)) y ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m) from by rw [hl]; rfl]
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply hfderiv_diff (differentiableAt_const _)]
  simp [ContinuousLinearMap.flip_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma partialDeriv_chartGramOnE_joint_continuousOn_of_manifold_Icc
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (l i j : Fin (Module.finrank ℝ E))
    (hC2 : ContinuousOn
      (fun q : ℝ × M => iteratedFDeriv ℝ 1 (chartGramOnE (I := I) (g_DT q.1) α i j)
        (extChartAt I α q.2))
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    ContinuousOn
      (fun p : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j) p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  have hjet := iteratedFDeriv_chartGramOnE_joint_continuousOn_of_manifold_Icc
    (I := I) g_DT α T 1 i j hC2
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E) ℝ
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn hjet).congr (fun p _ => ?_)
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [partialDeriv_chartGramOnE_eq_iteratedFDeriv_one (I := I) (g_DT p.1) α i j l p.2]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
private lemma partialDeriv2_chartGramOnE_joint_continuousOn_of_manifold_Icc
    (g_DT : ℝ → SmoothRiemannianMetric I M) (α : M) (T : ℝ)
    (m l i j : Fin (Module.finrank ℝ E))
    (hC2 : ContinuousOn
      (fun q : ℝ × M => iteratedFDeriv ℝ 2 (chartGramOnE (I := I) (g_DT q.1) α i j)
        (extChartAt I α q.2))
      (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    ContinuousOn
      (fun p : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l (chartGramOnE (I := I) (g_DT p.1) α i j)) p.2)
      (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target) := by
  have hjet := iteratedFDeriv_chartGramOnE_joint_continuousOn_of_manifold_Icc
    (I := I) g_DT α T 2 i j hC2
  have hL := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
    ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) m, (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) l]).continuous
  refine (hL.comp_continuousOn hjet).congr (fun p hp => ?_)
  simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply]
  rw [partialDeriv2_chartGramOnE_eq_iteratedFDeriv_two (I := I) (g_DT p.1) α i j m l hp.2]

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem deturck_vf_chartFrame_continuousOn
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ)
    (h_gram0 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × M =>
          chartGramOnE (I := I) (g_DT q.1) α i j (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    (hC2 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
      ContinuousOn
        (fun q : ℝ × M => iteratedFDeriv ℝ k (chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2))
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) ∧
    (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          fderiv ℝ (fun w : E => chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α k w) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) := by
  have h_gram_E := fun α i j =>
    chartGramOnE_joint_continuousOn_of_manifold_Icc (I := I) g_DT α T (h_gram0 α) i j
  have h_partial_E := fun α l i j =>
    partialDeriv_chartGramOnE_joint_continuousOn_of_manifold_Icc (I := I) g_DT α T l i j
      (hC2 α i j 1 (by norm_num))
  have h_partial2_E := fun α m l i j =>
    partialDeriv2_chartGramOnE_joint_continuousOn_of_manifold_Icc (I := I) g_DT α T m l i j
      (hC2 α i j 2 (by norm_num))
  refine ⟨fun α k => ?_, fun α k => ?_⟩
  · exact chartDeTurckVFComp_joint_continuousOn_E (I := I) g_DT g_bg α T
      (h_gram_E α) (fun l i j => h_partial_E α l i j) k
  · exact fderiv_chartDeTurckVFComp_joint_continuousOn (I := I) g_DT g_bg α T
      (h_gram_E α) (fun l i j => h_partial_E α l i j)
      (fun m l i j => h_partial2_E α m l i j) k

end DeTurckVFSmoothnessKeystone

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deturck_vf_joint_smoothness
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_gDT : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  classical
  intro q₀ hq₀
  set α : M := q₀.2 with hα
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_snd, ?_⟩
  simp only [← hα]
  have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
    chartLeviCivitaGoodSet_isOpen (I := I) α
  have hα_mem : α ∈ chartLeviCivitaGoodSet (I := I) α :=
    self_mem_chartLeviCivitaGoodSet (I := I) α
  have hcoeff := fun p =>
    DeTurckVFSmoothnessKeystone.chartDeTurckVFComp_joint_contMDiffOn
      (I := I) g_DT g_bg α T (h_gDT α) p
  set F : ℝ × M → E := fun q : ℝ × M =>
    ∑ p : Fin (Module.finrank ℝ E),
      chartDeTurckVFComp (I := I) (g_DT q.1) g_bg α p (extChartAt I α q.2) •
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p : E) with hF
  set G : ℝ × M → E := fun q : ℝ × M =>
    (trivializationAt E (TangentSpace I) α
      ⟨q.2, (deTurckVF (I := I) (g_DT q.1) g_bg) q.2⟩).2 with hG
  have hsum_within : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ F
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) q₀ := by
    rw [hF]
    refine contMDiffWithinAt_finsetSum (fun p _ => ?_)
    have hq₀_mem : q₀ ∈ Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
      ⟨hq₀.1, hα ▸ hα_mem⟩
    have hconst : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞
        (fun _ : ℝ × M => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) p : E))
        (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) q₀ :=
      contMDiffWithinAt_const
    exact ((hcoeff p) q₀ hq₀_mem).smul hconst
  have hnhds : Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α
      ∈ nhdsWithin q₀ (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
    have hsub : Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α
        ⊆ Set.Ioo (0 : ℝ) T ×ˢ Set.univ :=
      Set.prod_mono_right (Set.subset_univ _)
    have hopen : IsOpen (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) :=
      isOpen_Ioo.prod hgood_open
    have hmemq₀ : q₀ ∈ Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
      ⟨hq₀.1, hα ▸ hα_mem⟩
    exact Filter.mem_of_superset
      (nhdsWithin_le_nhds (hopen.mem_nhds hmemq₀)) (by intro x hx; exact hx)
  have hsum_within' : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ F
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) q₀ :=
    hsum_within.mono_of_mem_nhdsWithin hnhds
  have heqOn : Set.EqOn G F
      (Set.Ioo (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
    intro q hq
    exact DeTurckVFSmoothnessKeystone.deTurckVF_trivSnd_eq_chartModelBasis_sum
      (I := I) (g_DT q.1) g_bg α hq.2
  have hev : G =ᶠ[nhdsWithin q₀ (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)] F := by
    filter_upwards [hnhds] with q hq using heqOn hq
  have hxeq : G q₀ = F q₀ :=
    heqOn (by exact ⟨hq₀.1, hα ▸ hα_mem⟩)
  exact hsum_within'.congr_of_eventuallyEq hev hxeq

omit [CompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deturck_vf_continuous_up_to_zero
    (g₀ : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_gram0 : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial : ∀ (α : M) (l i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_partial2 : ∀ (α : M) (m l i j : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun q : ℝ × E =>
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
              (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)) q.2)
        (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target))
    (h_frame : ∀ (α : M) (p : Fin (Module.finrank ℝ E)),
      ContinuousOn
        (fun x : M =>
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p x : E))
        (chartLeviCivitaGoodSet (I := I) α)) :
    (ContinuousOn (fun q : ℝ × M => (deTurckVF (I := I) (g_DT q.1) g₀ q.2 : TangentSpace I q.2))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ))
    ∧ (∀ (α : M) (k : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun q : ℝ × E =>
          fderiv ℝ (fun y : E =>
            DeTurckLinearization.chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α k y) q.2)
          (Set.Icc (0 : ℝ) T ×ˢ interior (extChartAt I α).target)) := by
  refine ⟨?_, ?_⟩
  · intro q₀ hq₀
    set α : M := q₀.2 with hα
    have hgood_open : IsOpen (chartLeviCivitaGoodSet (I := I) α) :=
      chartLeviCivitaGoodSet_isOpen (I := I) α
    have hα_mem : α ∈ chartLeviCivitaGoodSet (I := I) α :=
      self_mem_chartLeviCivitaGoodSet (I := I) α
    set G : ℝ × M → E := fun q : ℝ × M =>
      (deTurckVF (I := I) (g_DT q.1) g₀ q.2 : TangentSpace I q.2) with hG
    set F : ℝ × M → E := fun q : ℝ × M =>
      ∑ p : Fin (Module.finrank ℝ E),
        chartDeTurckVFComp (I := I) (g_DT q.1) g₀ α p (extChartAt I α q.2) •
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p q.2 : E) with hF
    have hscalar := fun p =>
      DeTurckVFSmoothnessKeystone.chartDeTurckVFComp_joint_continuousOn_M
        (I := I) g_DT g₀ α T (h_gram0 α) (h_partial α) p
    have hframe_joint : ∀ p : Fin (Module.finrank ℝ E),
        ContinuousOn
          (fun q : ℝ × M =>
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α p q.2 : E))
          (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      intro p
      exact (h_frame α p).comp continuousOn_snd (fun q hq => hq.2)
    have hsum : ContinuousOn F
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      rw [hF]
      refine continuousOn_finsetSum _ (fun p _ => ?_)
      exact (hscalar p).smul (hframe_joint p)
    have heqOn : Set.EqOn G F
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
      intro q hq
      exact deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I) (g_DT q.1) g₀ α hq.2
    have hraw : ContinuousOn G
        (Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α) :=
      hsum.congr heqOn
    have hmemq₀ : q₀ ∈ Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α :=
      ⟨hq₀.1, hα ▸ hα_mem⟩
    have hnhds : Set.Icc (0 : ℝ) T ×ˢ chartLeviCivitaGoodSet (I := I) α
        ∈ nhdsWithin q₀ (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
      have hopen_in_dom : (Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α)
          ∈ nhdsWithin q₀ (Set.Icc (0 : ℝ) T ×ˢ Set.univ) := by
        refine nhdsWithin_le_nhds ?_
        exact (isOpen_univ.prod hgood_open).mem_nhds ⟨Set.mem_univ _, hα ▸ hα_mem⟩
      refine Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin hopen_in_dom) ?_
      intro x hx
      exact ⟨hx.1.1, hx.2.2⟩
    exact (hraw.continuousWithinAt hmemq₀).mono_of_mem_nhdsWithin hnhds
  · intro α k
    exact DeTurckVFSmoothnessKeystone.fderiv_chartDeTurckVFComp_joint_continuousOn
      (I := I) g_DT g₀ α T (h_gram0 α) (h_partial α) (h_partial2 α) k

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deturck_solution_joint_smooth
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (h_smooth : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M =>
          DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) x₀ i j
            (extChartAt I x₀ q.2))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2
        (deTurckVF (I := I) (g_DT q.1) (g_DT 0) q.2) : TangentBundle I M))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) :=
  deturck_vf_joint_smoothness (I := I) (g_DT 0) g_DT T h_smooth

end DifferentialGeometry.RicciFlow

module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.WeakSolutionDirichlet
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.RotatedTestCrossTerms
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.SourceRotationCoefficientLimits
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.TensorChartBilinearData
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.Real.Basic
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Hilbert

open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Elliptic.Operator

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma setIntegral_seven_term_decomposition
    {s : Set EuclN} (hs : MeasurableSet s) (μ : ℝ)
    {F FU FCL FCRV FPRC FLOV FGD FCRGD : EuclN → ℝ}
    (hF : Set.EqOn F
      (fun y => μ⁻¹ *
        (FU y - FCL y + FCRV y - FPRC y - FLOV y + FGD y - FCRGD y)) s)
    (hint_U : Integrable FU ((volume : Measure EuclN).restrict s))
    (hint_CL : Integrable FCL ((volume : Measure EuclN).restrict s))
    (hint_CRV : Integrable FCRV ((volume : Measure EuclN).restrict s))
    (hint_PRC : Integrable FPRC ((volume : Measure EuclN).restrict s))
    (hint_LOV : Integrable FLOV ((volume : Measure EuclN).restrict s))
    (hint_GD : Integrable FGD ((volume : Measure EuclN).restrict s))
    (hint_CRGD : Integrable FCRGD ((volume : Measure EuclN).restrict s)) :
    (∫ y in s, F y ∂(volume : Measure EuclN)) =
      μ⁻¹ * ((∫ y in s, FU y ∂(volume : Measure EuclN)) -
        (∫ y in s, FCL y ∂(volume : Measure EuclN)) +
        (∫ y in s, FCRV y ∂(volume : Measure EuclN)) -
        (∫ y in s, FPRC y ∂(volume : Measure EuclN)) -
        (∫ y in s, FLOV y ∂(volume : Measure EuclN)) +
        (∫ y in s, FGD y ∂(volume : Measure EuclN)) -
        (∫ y in s, FCRGD y ∂(volume : Measure EuclN))) := by
  rw [MeasureTheory.setIntegral_congr_fun hs hF]
  rw [MeasureTheory.integral_const_mul]
  congr 1
  have e1 : (∫ y in s,
        (FU y - FCL y + FCRV y - FPRC y - FLOV y + FGD y - FCRGD y)
        ∂(volume : Measure EuclN)) =
      (∫ y in s,
        (FU y - FCL y + FCRV y - FPRC y - FLOV y + FGD y)
        ∂(volume : Measure EuclN)) -
      ∫ y in s, FCRGD y ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_sub
      (((((hint_U.sub hint_CL).add hint_CRV).sub hint_PRC).sub
        hint_LOV).add hint_GD) hint_CRGD
  have e2 : (∫ y in s,
        (FU y - FCL y + FCRV y - FPRC y - FLOV y + FGD y)
        ∂(volume : Measure EuclN)) =
      (∫ y in s,
        (FU y - FCL y + FCRV y - FPRC y - FLOV y)
        ∂(volume : Measure EuclN)) +
      ∫ y in s, FGD y ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_add
      ((((hint_U.sub hint_CL).add hint_CRV).sub hint_PRC).sub hint_LOV)
      hint_GD
  have e3 : (∫ y in s,
        (FU y - FCL y + FCRV y - FPRC y - FLOV y)
        ∂(volume : Measure EuclN)) =
      (∫ y in s, (FU y - FCL y + FCRV y - FPRC y)
        ∂(volume : Measure EuclN)) -
      ∫ y in s, FLOV y ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_sub
      (((hint_U.sub hint_CL).add hint_CRV).sub hint_PRC) hint_LOV
  have e4 : (∫ y in s, (FU y - FCL y + FCRV y - FPRC y)
        ∂(volume : Measure EuclN)) =
      (∫ y in s, (FU y - FCL y + FCRV y)
        ∂(volume : Measure EuclN)) -
      ∫ y in s, FPRC y ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_sub
      ((hint_U.sub hint_CL).add hint_CRV) hint_PRC
  have e5 : (∫ y in s, (FU y - FCL y + FCRV y)
        ∂(volume : Measure EuclN)) =
      (∫ y in s, (FU y - FCL y) ∂(volume : Measure EuclN)) +
      ∫ y in s, FCRV y ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_add (hint_U.sub hint_CL) hint_CRV
  have e6 : (∫ y in s, (FU y - FCL y) ∂(volume : Measure EuclN)) =
      (∫ y in s, FU y ∂(volume : Measure EuclN)) -
      ∫ y in s, FCL y ∂(volume : Measure EuclN) :=
    MeasureTheory.integral_sub hint_U hint_CL
  rw [e1, e2, e3, e4, e5, e6]

omit [CompleteSpace E] in
private lemma eigenvectorPrincipalForm_eq_pouIntegral
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∀ n : ℕ,
      (tensorPrincipalForm (I := I) (M := M) g α
          (chartPouKernel_isCompact (I := I) (M := M) α)
          (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)).bilin
        (tensorComponentEuclid (I := I) (M := M) g r s
          (eigenvectorPouApprox (I := I) (M := M)
            g r s i α n) α P₀)
        ψ =
      ((∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
            (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
              hψ hψ_cs hψ_support)) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
      (∫ x, CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r s
          (chartAtlasPOU I M α)
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor
          (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
            hψ hψ_cs hψ_support) x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
      ((∫ y in chartTargetEuclid (I := I) (M := M) α,
        Elliptic.densityOnEuclid (I := I) g α y *
          (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                  crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
                ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                  (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                      g r s i n).toCcTensor) : TensorL2 r s g)
                  α P' :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
          ψ y ∂(volume : Measure EuclN)) +
      ∑ l : Fin (Module.finrank ℝ E),
        ∫ y in chartTargetEuclid (I := I) (M := M) α,
          Elliptic.densityOnEuclid (I := I) g α y *
              EigenvectorWeakSolution.Cross.crossRightTestGradTerm (I := I) (M := M) g r s
                (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor α P₀ l y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l ψ y ∂(volume : Measure EuclN))) -
      (∫ y, Elliptic.densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s
            (eigenvectorPouApprox (I := I) (M := M)
              g r s i α n)
            α P₀ y * ψ y ∂(volume : Measure EuclN)) -
      (∫ y, Elliptic.densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s
            (eigenvectorPouApprox (I := I) (M := M)
              g r s i α n)
            α P₀ y * ψ y ∂(volume : Measure EuclN)) +
      ∫ y, (∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s
              (eigenvectorPouApprox (I := I) (M := M)
                g r s i α n)
              α P₀ l) y) * ψ y ∂(volume : Measure EuclN) := by
    intro n
    rw [tensorComponent_chartBilinIdentity_of_dirichlet (I := I) (M := M) g r s
      (eigenvectorPouApprox (I := I) (M := M) g r s i α n) α
      (chartPouKernel_isCompact (I := I) (M := M) α)
      (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α) P₀
      (eigenvectorPouApprox_tsupport_subset_source (I := I) (M := M)
        g r s i α n)
      (eigenvectorPouApprox_component_tsupport_subset (I := I) (M := M)
        g r s i α P₀ n) hψ hψ_cs hψ_support]
    rw [show (∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
            (eigenvectorPouApprox (I := I) (M := M) g r s i α n)
            (Elliptic.TensorRegularity.DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀
              (chartTestPullback (I := I) (M := M) α ψ)
              (chartTestPullback_contMDiffOn (I := I) (M := M) α hψ)
              (chartTestPullback_tsupport_subset_source (I := I) (M := M) α
                hψ_cs hψ_support)) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
        ∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
            (eigenvectorPouApprox (I := I) (M := M) g r s i α n)
            (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
              hψ hψ_cs hψ_support) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) from rfl]
    rw [eigenvectorSource_integral_split (I := I) (M := M) g r s i
      α P₀ hψ hψ_cs hψ_support n,
      eigenvectorCrossRight_integral_eq_value_plus_grad (I := I) (M := M)
        g r s i α P₀ hψ hψ_cs hψ_support n]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma eigenvectorChartRHS_integrand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {ψ : EuclN → ℝ} (φ : TensorL2 r s g)
    (hφ : φ = Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
    (fU : EuclN → ℝ)
    (hfU : fU = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s φ α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y * ψ y)
    (fCL : EuclN → ℝ)
    (hfCL : fCL = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r (s + 1) α P' Q y *
                crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
        ψ y)
    (fCRV : EuclN → ℝ)
    (hfCRV : fCRV = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
        ψ y)
    (fPRC : EuclN → ℝ)
    (hfPRC : fPRC = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
          g r s i α P₀ y * ψ y)
    (fLOV : EuclN → ℝ)
    (hfLOV : fLOV = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
          g r s i α P₀ y * ψ y)
    (fGD : EuclN → ℝ)
    (hfGD : fGD = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
          ∑ l : Fin (Module.finrank ℝ E),
            LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ l y) * ψ y)
    (fCRGD : EuclN → ℝ)
    (hfCRGD : fCRGD = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
          EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ y) * ψ y) :
    Set.EqOn
      (fun y => Elliptic.densityOnEuclid (I := I) g α y *
        RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀ y * ψ y)
      (fun y => (i.fst.val)⁻¹ *
        (fU y - fCL y + fCRV y - fPRC y - fLOV y + fGD y - fCRGD y))
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y _hy
  simp only [RightHandSide.Chart.eigenvectorChartRHS, RightHandSide.Chart.eigenvectorChartRHSNumerator,
    RightHandSide.Chart.eigenvectorChartComponentFun, RightHandSide.Chart.eigenvectorChartCrossLeftContraction,
    RightHandSide.Chart.eigenvectorChartCrossRightContraction, RightHandSide.Chart.eigenvectorChartWeightedDivergence,
    RightHandSide.Chart.eigenvectorChartCrossRightDivergence, Pi.add_apply, Pi.sub_apply, hφ,
    hfU, hfCL, hfCRV, hfPRC, hfLOV, hfGD, hfCRGD]
  ring

omit [CompleteSpace E] in
private lemma eigenvectorRHS_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (φ : TensorL2 r s g)
    (hφ : φ = Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
    (μ : ℝ) (hμ : μ = i.fst.val)
    (rhsApprox : ℕ → ℝ)
    (hrhsApprox : rhsApprox = fun n => ((∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
                hψ hψ_cs hψ_support)) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
        (∫ x, CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r s
            (chartAtlasPOU I M α)
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor
            (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
              hψ hψ_cs hψ_support) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        ((∫ y in chartTargetEuclid (I := I) (M := M) α,
          Elliptic.densityOnEuclid (I := I) g α y *
            (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                    crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
                  ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                    (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                        g r s i n).toCcTensor) : TensorL2 r s g)
                    α P' :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) y) *
            ψ y ∂(volume : Measure EuclN)) +
        ∑ l : Fin (Module.finrank ℝ E),
          ∫ y in chartTargetEuclid (I := I) (M := M) α,
            Elliptic.densityOnEuclid (I := I) g α y *
                EigenvectorWeakSolution.Cross.crossRightTestGradTerm (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                    g r s i n).toCcTensor α P₀ l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l ψ y ∂(volume : Measure EuclN))) -
        (∫ y, Elliptic.densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s
              (eigenvectorPouApprox (I := I) (M := M)
                g r s i α n)
              α P₀ y * ψ y ∂(volume : Measure EuclN)) -
        (∫ y, Elliptic.densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s
              (eigenvectorPouApprox (I := I) (M := M)
                g r s i α n)
              α P₀ y * ψ y ∂(volume : Measure EuclN)) +
        ∫ y, (∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (weightedGradCoeff (I := I) (M := M) g r s
                (eigenvectorPouApprox (I := I) (M := M)
                  g r s i α n)
                α P₀ l) y) * ψ y ∂(volume : Measure EuclN))
    (fU : EuclN → ℝ)
    (hfU : fU = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s φ α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y * ψ y)
    (fCL : EuclN → ℝ)
    (hfCL : fCL = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r (s + 1) α P' Q y *
                crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
        ψ y)
    (fCRV : EuclN → ℝ)
    (hfCRV : fCRV = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
        ψ y)
    (fPRC : EuclN → ℝ)
    (hfPRC : fPRC = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
          g r s i α P₀ y * ψ y)
    (fLOV : EuclN → ℝ)
    (hfLOV : fLOV = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
          g r s i α P₀ y * ψ y)
    (fGDcore : EuclN → ℝ)
    (hfGDcore : fGDcore = fun y =>
      (∑ l : Fin (Module.finrank ℝ E),
        LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
          g r s i α P₀ l y) * ψ y)
    (fCRGDcore : EuclN → ℝ)
    (hfCRGDcore : fCRGDcore = fun y =>
      EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ y * ψ y) :
    Filter.Tendsto rhsApprox atTop
      (𝓝 ((1 - μ) * (∫ y in chartTargetEuclid (I := I) (M := M) α, fU y
              ∂(volume : Measure EuclN)) -
        (∫ y in chartTargetEuclid (I := I) (M := M) α, fCL y
              ∂(volume : Measure EuclN)) +
        ((∫ y in chartTargetEuclid (I := I) (M := M) α, fCRV y
              ∂(volume : Measure EuclN)) +
          -(∫ y in chartTargetEuclid (I := I) (M := M) α, fCRGDcore y
              ∂(volume : Measure EuclN))) -
        (∫ y, fPRC y ∂(volume : Measure EuclN)) -
        (∫ y, fLOV y ∂(volume : Measure EuclN)) +
        ∫ y, fGDcore y ∂(volume : Measure EuclN))) := by
  rw [hrhsApprox, hfU, hfCL, hfCRV, hfPRC, hfLOV, hfGDcore, hfCRGDcore, hφ, hμ]
  dsimp only
  have h_md := eigenvectorMainDir_tendsto (I := I) (M := M) g r s i
    α P₀ hψ hψ_cs hψ_support
  convert (((((h_md.sub
    (eigenvectorCrossLeft_tendsto (I := I) (M := M) g r s i
      α P₀ hψ hψ_cs hψ_support)).add
    ((eigenvectorCrossRight_tendsto (I := I) (M := M) g r s i
      α P₀ hψ hψ_cs hψ_support).add
      (eigenvectorCrossRightGrad_tendsto (I := I) (M := M) g r s i
        α P₀ hψ hψ_cs hψ_support))).sub
    (covPrincipalRotationCoeff_source_tendsto (I := I) (M := M) g r s
      i α P₀ hψ hψ_cs hψ_support)).sub
    (covLowerOrderRotationValueCoeff_source_tendsto (I := I) (M := M)
      g r s i α P₀ hψ hψ_cs hψ_support)).add
    (weightedGradCoeffDivSum_source_tendsto (I := I) (M := M) g r s
      i α P₀ hψ hψ_cs hψ_support)) using 1

omit [CompleteSpace E] in
private lemma eigenvectorChartRHS_integral
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α)
    (φ : TensorL2 r s g)
    (hφ : φ = Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
    (hs : MeasurableSet (chartTargetEuclid (I := I) (M := M) α))
    (h_one_div : ContDiffOn ℝ ∞
      (fun y => 1 / Elliptic.densityOnEuclid (I := I) g α y)
      (chartTargetEuclid (I := I) (M := M) α))
    (fU : EuclN → ℝ)
    (hfU : fU = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s φ α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y * ψ y)
    (fCL : EuclN → ℝ)
    (hfCL : fCL = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r (s + 1) α P' Q y *
                crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
        ψ y)
    (fCRV : EuclN → ℝ)
    (hfCRV : fCRV = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
        ψ y)
    (fPRC : EuclN → ℝ)
    (hfPRC : fPRC = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
          g r s i α P₀ y * ψ y)
    (fLOV : EuclN → ℝ)
    (hfLOV : fLOV = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
          g r s i α P₀ y * ψ y)
    (fGD : EuclN → ℝ)
    (hfGD : fGD = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
          ∑ l : Fin (Module.finrank ℝ E),
            LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ l y) * ψ y)
    (fGDcore : EuclN → ℝ)
    (hfGDcore : fGDcore = fun y =>
      (∑ l : Fin (Module.finrank ℝ E),
        LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
          g r s i α P₀ l y) * ψ y)
    (fCRGD : EuclN → ℝ)
    (hfCRGD : fCRGD = fun y =>
      Elliptic.densityOnEuclid (I := I) g α y *
        ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
          EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ y) * ψ y)
    (fCRGDcore : EuclN → ℝ)
    (hfCRGDcore : fCRGDcore = fun y =>
      EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ y * ψ y)
    (U CL CRV PRC LOV GD CRGdiv : ℝ)
    (hU : U = ∫ y in chartTargetEuclid (I := I) (M := M) α, fU y
      ∂(volume : Measure EuclN))
    (hCL : CL = ∫ y in chartTargetEuclid (I := I) (M := M) α, fCL y
      ∂(volume : Measure EuclN))
    (hCRV : CRV = ∫ y in chartTargetEuclid (I := I) (M := M) α, fCRV y
      ∂(volume : Measure EuclN))
    (hPRC : PRC = ∫ y, fPRC y ∂(volume : Measure EuclN))
    (hLOV : LOV = ∫ y, fLOV y ∂(volume : Measure EuclN))
    (hGD : GD = ∫ y, fGDcore y ∂(volume : Measure EuclN))
    (hCRGdiv : CRGdiv = ∫ y in chartTargetEuclid (I := I) (M := M) α,
      fCRGDcore y ∂(volume : Measure EuclN)) :
      (∫ y in chartTargetEuclid (I := I) (M := M) α,
        Elliptic.densityOnEuclid (I := I) g α y *
          RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀ y * ψ y
        ∂(volume : Measure EuclN)) =
      (i.fst.val)⁻¹ * (U - CL + CRV - PRC - LOV + GD - CRGdiv) := by
    have hint_U : Integrable fU
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      simpa only [hfU, hφ] using density_memLp2_test_integrable (I := I) (M := M) g α
        (Lp.memLp (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s φ α P₀))
        hψ hψ_cs hψ_support
    have hint_CLsum : Integrable fCL
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      have h_sum : Integrable (fun y => ∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
          Elliptic.densityOnEuclid (I := I) g α y *
            (Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r (s + 1) α P' Q y *
                crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
            ψ y)
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) :=
        MeasureTheory.integrable_finsetSum _ (fun P' _ =>
          MeasureTheory.integrable_finsetSum _ (fun Q _ =>
            crossLeftLimitPairing_integrable (I := I) (M := M) g r s i
              α P₀ P' Q hψ hψ_cs hψ_support))
      refine h_sum.congr (Filter.Eventually.of_forall (fun y => ?_))
      rw [hfCL]
      simp only [Finset.mul_sum, Finset.sum_mul]
    have hint_CRVsum : Integrable fCRV
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      have h_sum : Integrable (fun y => ∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          Elliptic.densityOnEuclid (I := I) g α y *
            (Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
              ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
                g r s i α P' :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
            ψ y)
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) :=
        MeasureTheory.integrable_finsetSum _ (fun P' _ =>
          MeasureTheory.integrable_finsetSum _ (fun Q _ =>
            crossRightValueLimitPairing_integrable (I := I) (M := M)
              g r s i α P₀ P' Q hψ hψ_cs hψ_support))
      refine h_sum.congr (Filter.Eventually.of_forall (fun y => ?_))
      rw [hfCRV]
      simp only [Finset.mul_sum, Finset.sum_mul]
    have hint_PRC : Integrable fPRC
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      simpa only [hfPRC] using density_memLp2_test_integrable (I := I) (M := M) g α
        (LowerOrder.covPrincipalRotationCoeffLimit_memLp (I := I) (M := M)
          g r s i α P₀)
        hψ hψ_cs hψ_support
    have hint_LOV : Integrable fLOV
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      simpa only [hfLOV] using density_memLp2_test_integrable (I := I) (M := M) g α
        (LowerOrder.covLowerOrderRotationValueCoeffLimit_memLp (I := I) (M := M)
          g r s i α P₀)
        hψ hψ_cs hψ_support
    have hint_GD : Integrable fGD
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      simpa only [hfGD] using density_coeff_memLp2_test_integrable (I := I) (M := M) g α
        h_one_div
        (memLp_finsetSum (μ := (volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
          (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
          (fun l _ => LowerOrder.weightedGradCoeffDivLimit_memLp (I := I) (M := M)
            g r s i α P₀ l))
        hψ hψ_cs hψ_support
    have hint_CRGD : Integrable fCRGD
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) := by
      simpa only [hfCRGD] using density_coeff_memLp2_test_integrable (I := I) (M := M) g α
        h_one_div
        (EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit_memLp (I := I) (M := M)
          g r s i α P₀)
        hψ hψ_cs hψ_support
    have h_integrand := eigenvectorChartRHS_integrand (I := I) (M := M)
      g r s i α P₀ φ hφ fU hfU fCL hfCL fCRV hfCRV fPRC hfPRC
      fLOV hfLOV fGD hfGD fCRGD hfCRGD
    have hψ_zero : ∀ y, y ∉ chartTargetEuclid (I := I) (M := M) α → ψ y = 0 :=
      fun y hy => image_eq_zero_of_notMem_tsupport (fun h => hy (hψ_support h))
    have hD4 : (∫ y in chartTargetEuclid (I := I) (M := M) α, fPRC y
          ∂(volume : Measure EuclN)) = PRC := by
      rw [hPRC]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp only [hfPRC, hψ_zero y hy, mul_zero])
    have hD5 : (∫ y in chartTargetEuclid (I := I) (M := M) α, fLOV y
          ∂(volume : Measure EuclN)) = LOV := by
      rw [hLOV]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun y hy => by simp only [hfLOV, hψ_zero y hy, mul_zero])
    have hD6 : (∫ y in chartTargetEuclid (I := I) (M := M) α, fGD y
          ∂(volume : Measure EuclN)) = GD := by
      rw [hGD]
      rw [show (∫ y, fGDcore y ∂(volume : Measure EuclN)) =
          ∫ y in chartTargetEuclid (I := I) (M := M) α, fGDcore y
            ∂(volume : Measure EuclN)
        from (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
          (fun y hy => by simp only [hfGDcore, hψ_zero y hy, mul_zero])).symm]
      refine MeasureTheory.setIntegral_congr_fun hs (fun y hy => ?_)
      simp only [hfGD, hfGDcore]
      rw [show Elliptic.densityOnEuclid (I := I) g α y *
            ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
              ∑ l : Fin (Module.finrank ℝ E),
                LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
                  g r s i α P₀ l y) * ψ y =
          (Elliptic.densityOnEuclid (I := I) g α y *
              (1 / Elliptic.densityOnEuclid (I := I) g α y)) *
            ((∑ l : Fin (Module.finrank ℝ E),
              LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
                g r s i α P₀ l y) * ψ y) from by ring]
      rw [mul_one_div, div_self (Elliptic.densityOnEuclid_pos (I := I) g α hy).ne',
        one_mul]
    have hD7 : (∫ y in chartTargetEuclid (I := I) (M := M) α, fCRGD y
          ∂(volume : Measure EuclN)) = CRGdiv := by
      rw [hCRGdiv]
      refine MeasureTheory.setIntegral_congr_fun hs (fun y hy => ?_)
      simp only [hfCRGD, hfCRGDcore]
      rw [show Elliptic.densityOnEuclid (I := I) g α y *
            ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
              EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
                g r s i α P₀ y) * ψ y =
          (Elliptic.densityOnEuclid (I := I) g α y *
              (1 / Elliptic.densityOnEuclid (I := I) g α y)) *
            (EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ y * ψ y) from by ring]
      rw [mul_one_div, div_self (Elliptic.densityOnEuclid_pos (I := I) g α hy).ne',
        one_mul]
    rw [hU, hCL, hCRV, ← hD4, ← hD5, ← hD6, ← hD7]
    exact setIntegral_seven_term_decomposition hs (i.fst.val) h_integrand
      hint_U hint_CLsum hint_CRVsum hint_PRC hint_LOV hint_GD hint_CRGD
open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorChartVariationalIdentity
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {ψ : EuclN → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_support : tsupport ψ ⊆ chartTargetEuclid (I := I) (M := M) α) :
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      (∑ i' : Fin (Module.finrank ℝ E),
        ∑ j' : Fin (Module.finrank ℝ E),
          Elliptic.weightedInvGramOnEuclid (I := I) g α i' j' y *
            ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
              g r s i α P₀ i' y *
            (fderiv ℝ ψ y) (EuclideanSpace.single j' 1))
      ∂(volume : Measure EuclN)) +
    (∫ y in chartTargetEuclid (I := I) (M := M) α,
      Elliptic.densityOnEuclid (I := I) g α y *
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y * ψ y
      ∂(volume : Measure EuclN)) =
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
      Elliptic.densityOnEuclid (I := I) g α y *
        RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀ y * ψ y
      ∂(volume : Measure EuclN) := by
  classical
  set μ : ℝ := i.fst.val with hμ_def
  have hμ_ne : μ ≠ 0 := i.fst.val_ne_zero
  set φ : TensorL2 r s g :=
    Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i
    with hφ_def
  let fU : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s φ α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y * ψ y
  let fCL : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
          Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r (s + 1) α P' Q y *
              crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y *
            ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
              g r s i α P' :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
      ψ y
  let fCRV : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
              crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
            ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α P' :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) *
      ψ y
  let fPRC : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
        g r s i α P₀ y * ψ y
  let fLOV : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M)
        g r s i α P₀ y * ψ y
  let fGD : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
        ∑ l : Fin (Module.finrank ℝ E),
          LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l y) * ψ y
  let fGDcore : EuclN → ℝ := fun y =>
    (∑ l : Fin (Module.finrank ℝ E),
      LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ l y) * ψ y
  let fCRGD : EuclN → ℝ := fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
      ((1 / Elliptic.densityOnEuclid (I := I) g α y) *
        EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
          g r s i α P₀ y) * ψ y
  let fCRGDcore : EuclN → ℝ := fun y =>
    EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
      g r s i α P₀ y * ψ y
  set P : ℝ := ∫ y in chartTargetEuclid (I := I) (M := M) α,
    (∑ i' : Fin (Module.finrank ℝ E),
      ∑ j' : Fin (Module.finrank ℝ E),
        Elliptic.weightedInvGramOnEuclid (I := I) g α i' j' y *
          ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
            g r s i α P₀ i' y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j' 1))
    ∂(volume : Measure EuclN) with hP_def
  set U : ℝ := ∫ y in chartTargetEuclid (I := I) (M := M) α, fU y
    ∂(volume : Measure EuclN) with hU_def
  set CL : ℝ := ∫ y in chartTargetEuclid (I := I) (M := M) α, fCL y
    ∂(volume : Measure EuclN) with hCL_def
  set CRV : ℝ := ∫ y in chartTargetEuclid (I := I) (M := M) α, fCRV y
    ∂(volume : Measure EuclN) with hCRV_def
  set CRGdiv : ℝ := ∫ y in chartTargetEuclid (I := I) (M := M) α,
    fCRGDcore y ∂(volume : Measure EuclN) with hCRGdiv_def
  set PRC : ℝ := ∫ y, fPRC y ∂(volume : Measure EuclN) with hPRC_def
  set LOV : ℝ := ∫ y, fLOV y ∂(volume : Measure EuclN) with hLOV_def
  set GD : ℝ := ∫ y, fGDcore y ∂(volume : Measure EuclN) with hGD_def
  have hcTE_meas : MeasurableSet (chartTargetEuclid (I := I) (M := M) α) :=
    Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α
  have h_per_n := eigenvectorPrincipalForm_eq_pouIntegral (I := I) (M := M)
    g r s i α P₀ hψ hψ_cs hψ_support
  set L : ℝ := ((1 - μ) * U - CL + (CRV + -CRGdiv) - PRC - LOV + GD) with hL_def
  let rhsApprox : ℕ → ℝ := fun n => ((∫ x, Variational.tensorCovDerivPointwiseInner (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor
            (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α
              (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
                hψ hψ_cs hψ_support)) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) -
        (∫ x, CovGrad.Product.tensorCovDerivCrossLeft (I := I) (M := M) g r s
            (chartAtlasPOU I M α)
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor
            (eigenvectorRotatedTestSection (I := I) (M := M) g r s α P₀
              hψ hψ_cs hψ_support) x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) +
        ((∫ y in chartTargetEuclid (I := I) (M := M) α,
          Elliptic.densityOnEuclid (I := I) g α y *
            (∑ P' : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P' Q y *
                    crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y *
                  ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                    (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                        g r s i n).toCcTensor) : TensorL2 r s g)
                    α P' :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) y) *
            ψ y ∂(volume : Measure EuclN)) +
        ∑ l : Fin (Module.finrank ℝ E),
          ∫ y in chartTargetEuclid (I := I) (M := M) α,
            Elliptic.densityOnEuclid (I := I) g α y *
                EigenvectorWeakSolution.Cross.crossRightTestGradTerm (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                    g r s i n).toCcTensor α P₀ l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l ψ y ∂(volume : Measure EuclN))) -
        (∫ y, Elliptic.densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s
              (eigenvectorPouApprox (I := I) (M := M)
                g r s i α n)
              α P₀ y * ψ y ∂(volume : Measure EuclN)) -
        (∫ y, Elliptic.densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s
              (eigenvectorPouApprox (I := I) (M := M)
                g r s i α n)
              α P₀ y * ψ y ∂(volume : Measure EuclN)) +
        ∫ y, (∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (weightedGradCoeff (I := I) (M := M) g r s
                (eigenvectorPouApprox (I := I) (M := M)
                  g r s i α n)
                α P₀ l) y) * ψ y ∂(volume : Measure EuclN)
  have h_rhs_tendsto : Filter.Tendsto rhsApprox atTop (𝓝 L) := by
    simpa only [← hL_def, ← hU_def, ← hCL_def, ← hCRV_def, ← hPRC_def,
      ← hLOV_def, ← hGD_def, ← hCRGdiv_def]
      using eigenvectorRHS_tendsto (I := I) (M := M)
        g r s i α P₀ hψ hψ_cs hψ_support φ hφ_def μ hμ_def rhsApprox rfl
        fU rfl fCL rfl fCRV rfl fPRC rfl fLOV rfl fGDcore rfl fCRGDcore rfl
  have h_lhs_tendsto : Filter.Tendsto
      (fun n => (tensorPrincipalForm (I := I) (M := M) g α
          (chartPouKernel_isCompact (I := I) (M := M) α)
          (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)).bilin
        (tensorComponentEuclid (I := I) (M := M) g r s
          (eigenvectorPouApprox (I := I) (M := M)
            g r s i α n) α P₀)
        ψ)
      atTop (𝓝 (μ * P)) := by
    rw [hμ_def, hP_def]
    exact bilin_eigenvectorPouApprox_tendsto (I := I) (M := M) g r s i
      α P₀ hψ hψ_cs hψ_support
  have h_mu_P : μ * P = L := by
    refine tendsto_nhds_unique (h_lhs_tendsto.congr ?_) h_rhs_tendsto
    intro n
    exact h_per_n n
  have h_one_div_density : ContDiffOn ℝ ∞
      (fun y => 1 / Elliptic.densityOnEuclid (I := I) g α y)
      (chartTargetEuclid (I := I) (M := M) α) :=
    contDiffOn_const.div (Elliptic.densityOnEuclid_contDiffOn (I := I) g α)
      (fun _ hy => (Elliptic.densityOnEuclid_pos (I := I) g α hy).ne')
  have h_rhs_integral := eigenvectorChartRHS_integral (I := I) (M := M)
    g r s i α P₀ hψ hψ_cs hψ_support φ hφ_def hcTE_meas h_one_div_density
    fU rfl fCL rfl fCRV rfl fPRC rfl fLOV rfl fGD rfl fGDcore rfl fCRGD rfl fCRGDcore rfl
    U CL CRV PRC LOV GD CRGdiv
    hU_def hCL_def hCRV_def hPRC_def hLOV_def hGD_def hCRGdiv_def
  rw [hP_def, hU_def, h_rhs_integral, ← hU_def]
  rw [show U - CL + CRV - PRC - LOV + GD - CRGdiv =
      L + μ * U from by rw [hL_def]; ring]
  rw [← h_mu_P]
  rw [show μ⁻¹ * (μ * P + μ * U) = P + U from by
    rw [mul_add, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hμ_ne, one_mul,
      one_mul]]

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorTensorChartBilinearData
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    TensorChartBilinearH1ComplData (I := I) (M := M) g α :=
  ⟨{ uChart := fun y =>
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
     fChart := RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀
     weakPartial := ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
       g r s i α P₀
     u_chart_memLp_weighted :=
       EnergyBound.tensorL2ChartComponent_memLp_weighted (I := I) (M := M) g r s
         (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
           (tensorResolventL2_isCompactOperator (I := I) (M := M)
             g r s) i) α P₀
     f_chart_memLp_weighted :=
       RightHandSide.Chart.eigenvectorChartRHS_memLp_weighted (I := I) (M := M)
         g r s i α P₀
     weak_partial_locally_memLp := fun k _K _hK hK_in => by
       classical
       have h_memLp : MemLp (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
           g r s i α P₀ k) 2
           (chartLebesgueMeasure (I := I) (M := M) α) := by
         rw [ChartPartial.eigenvectorChartWeakPartial]
         exact Lp.memLp _
       have h_le : (volume : Measure EuclN).restrict _K ≤
           chartLebesgueMeasure (I := I) (M := M) α := by
         rw [chartLebesgueMeasure]
         exact Measure.restrict_mono hK_in (le_refl _)
       exact h_memLp.mono_measure h_le
     weak_partial_isWeakPartial := fun k =>
       ChartPartial.eigenvectorChartWeakPartial_hasWeakPartialDeriv (I := I) (M := M)
         g r s i α P₀ k
     variational_identity := fun _ψ hψ hψ_cs hψ_support =>
       eigenvectorChartVariationalIdentity (I := I) (M := M)
         g r s i α P₀ hψ hψ_cs hψ_support }⟩




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity

end

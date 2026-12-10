module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergence
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedIntegrability
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm

open DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartComponentFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y =>
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) α P₀ :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartCrossLeftContraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => ∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
    ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
      (covChartMetricGram (I := I) (M := M) g r (s + 1) α P Q y *
          VariationalIdentity.crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y) *
        ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartCrossRightContraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => ∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
    ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
      (covChartMetricGram (I := I) (M := M) g r s α P Q y *
          VariationalIdentity.crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y) *
        ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartWeightedDivergence
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
    ∑ l : Fin (Module.finrank ℝ E),
      LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M) g r s i α P₀ l y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartCrossRightDivergence
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
    EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M) g r s i α P₀ y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartRHSNumerator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ -
    eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ +
    eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ -
    LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ -
    LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ +
    eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀ -
    eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀

open DifferentialGeometry.Analysis.Spectral in
noncomputable def eigenvectorChartRHS
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => (i.fst.val)⁻¹ *
    eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀ y

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma eigenvectorChartRHS_eq_eigenvalue_inv_smul_numerator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    eigenvectorChartRHS (I := I) (M := M) g r s i α P₀ =
      (i.fst.val)⁻¹ •
        eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀ := by
  funext y
  simp only [eigenvectorChartRHS, Pi.smul_apply, smul_eq_mul]

omit [CompleteSpace E] in
lemma crossRightGradCoeffDivLimit_eq_zero_off_chartPouKernel
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartPouKernel (I := I) (M := M) α) :
    EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ y = 0 := by
  classical
  rw [EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit,
    Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun P _ =>
      Finset.sum_eq_zero (fun Q _ => by
        rw [Set.indicator_of_notMem hy, zero_mul]))),
    Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun P _ =>
      Finset.sum_eq_zero (fun Q _ => by
        rw [Set.indicator_of_notMem hy, zero_mul]))),
    add_zero]

omit [CompleteSpace E] in
lemma crossRightGradCoeffDivLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
      g r s i α P₀) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit_memLp (I := I) (M := M)
      g r s i α P₀
  exact EnergyBound.memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_measurableSet (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      crossRightGradCoeffDivLimit_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ hy))
    h_plain

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorChartRHS_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    MemLp (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  set μw : Measure EuclN :=
    (chartPulledWeightedMeasure (I := I) g α).restrict
      (chartTargetEuclid (I := I) (M := M) α) with hμw_def
  have h_uchart : MemLp
      (fun y =>
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2 μw := by
    exact EnergyBound.tensorL2ChartComponent_memLp_weighted (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i) α P₀
  have h_crossLeft : ∀ (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1)),
      MemLp
        (fun y => (covChartMetricGram (I := I) (M := M) g r (s + 1) α P Q y *
            VariationalIdentity.crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y) *
          ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
            g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2 μw := by
    intro P Q
    have h_aezero :
        ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)),
          y ∉ EnergyBound.cutoffChartKernelEuclid (I := I) (M := M) α →
            ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
      rw [EigenvectorWeakSolution.Cross.crossLeftLimitComponent]
      exact EnergyBound.tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid_weighted
        (I := I) (M := M) g r (s + 1)
        (Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
          (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i)) α P
    exact EnergyBound.memLp_weighted_contDiffOn_mul (I := I) (M := M) g α
      ((Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r (s + 1) α P Q).mul
        (VariationalIdentity.crossLeftTestCoeff_contDiffOn (I := I) (M := M) g r s α P₀ Q))
      (EnergyBound.cutoffChartKernelEuclid_isCompact (I := I) (M := M) α)
      (EnergyBound.cutoffChartKernelEuclid_measurableSet (I := I) (M := M) α)
      (EnergyBound.cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) (M := M) α)
      (EnergyBound.crossLeftLimitComponent_memLp_weighted (I := I) (M := M)
        g r s i α P)
      h_aezero
  have h_crossRight : ∀ (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemLp
        (fun y => (covChartMetricGram (I := I) (M := M) g r s α P Q y *
            VariationalIdentity.crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y) *
          ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
            g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) 2 μw := by
    intro P Q
    have h_aezero :
        ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)),
          y ∉ EnergyBound.cutoffChartKernelEuclid (I := I) (M := M) α →
            ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
      rw [EigenvectorWeakSolution.Cross.crossRightLimitComponent]
      exact EnergyBound.tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid_weighted
        (I := I) (M := M) g r s
        (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i)) α P
    exact EnergyBound.memLp_weighted_contDiffOn_mul (I := I) (M := M) g α
      ((Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul
        (VariationalIdentity.crossRightTestValueCoeff_contDiffOn (I := I) (M := M) g r s α P₀ Q))
      (EnergyBound.cutoffChartKernelEuclid_isCompact (I := I) (M := M) α)
      (EnergyBound.cutoffChartKernelEuclid_measurableSet (I := I) (M := M) α)
      (EnergyBound.cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) (M := M) α)
      (EnergyBound.crossRightLimitComponent_memLp_weighted (I := I) (M := M)
        g r s i α P)
      h_aezero
  have h_prc : MemLp (LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M)
      g r s i α P₀) 2 μw := by
    exact EnergyBound.covPrincipalRotationCoeffLimit_memLp_weighted
      (I := I) (M := M) g r s i α P₀
  have h_lov : MemLp (LowerOrder.covLowerOrderRotationValueCoeffLimit
      (I := I) (M := M) g r s i α P₀) 2 μw := by
    exact EnergyBound.covLowerOrderRotationValueCoeffLimit_memLp_weighted
      (I := I) (M := M) g r s i α P₀
  have h_gradDiv : MemLp
      (fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
        (∑ l : Fin (Module.finrank ℝ E),
          LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l y)) 2 μw := by
    have h_div_sum : MemLp
        (fun y => ∑ l : Fin (Module.finrank ℝ E),
          LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l y) 2
        ((chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α)) :=
      memLp_finsetSum (μ := (chartPulledWeightedMeasure (I := I) g α).restrict
          (chartTargetEuclid (I := I) (M := M) α))
        (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        (fun l _ => EnergyBound.weightedGradCoeffDivLimit_memLp_weighted
          (I := I) (M := M) g r s i α P₀ l)
    have h_aezero :
        ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)),
          y ∉ chartPouKernel (I := I) (M := M) α →
            (∑ l : Fin (Module.finrank ℝ E),
              LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
                g r s i α P₀ l y) = 0 :=
      Filter.Eventually.of_forall (fun y hy =>
        Finset.sum_eq_zero (fun l _ =>
          EnergyBound.weightedGradCoeffDivLimit_eq_zero_off_chartPouKernel
            (I := I) (M := M) g r s i α P₀ l hy))
    exact EnergyBound.memLp_weighted_contDiffOn_mul (I := I) (M := M) g α
      (Elliptic.one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
      (chartPouKernel_isCompact (I := I) (M := M) α)
      (chartPouKernel_measurableSet (I := I) (M := M) α)
      (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
      h_div_sum h_aezero
  have h_crossRightDiv : MemLp
      (fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
        EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
          g r s i α P₀ y) 2 μw := by
    have h_aezero :
        ∀ᵐ y ∂((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)),
          y ∉ chartPouKernel (I := I) (M := M) α →
            EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ y = 0 :=
      Filter.Eventually.of_forall (fun y hy =>
        crossRightGradCoeffDivLimit_eq_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ hy)
    exact EnergyBound.memLp_weighted_contDiffOn_mul (I := I) (M := M) g α
      (Elliptic.one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
      (chartPouKernel_isCompact (I := I) (M := M) α)
      (chartPouKernel_measurableSet (I := I) (M := M) α)
      (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
      (crossRightGradCoeffDivLimit_memLp_weighted (I := I) (M := M)
        g r s i α P₀)
      h_aezero
  have h_crossLeft_sum : MemLp
      (fun y => ∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
          (covChartMetricGram (I := I) (M := M) g r (s + 1) α P Q y *
              VariationalIdentity.crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y) *
            ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      2 μw :=
    memLp_finsetSum (μ := μw)
      (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1)))
      (fun P _ => memLp_finsetSum (μ := μw)
        (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1)))
        (fun Q _ => h_crossLeft P Q))
  have h_crossRight_sum : MemLp
      (fun y => ∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          (covChartMetricGram (I := I) (M := M) g r s α P Q y *
              VariationalIdentity.crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y) *
            ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      2 μw :=
    memLp_finsetSum (μ := μw)
      (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      (fun P _ => memLp_finsetSum (μ := μw)
        (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
        (fun Q _ => h_crossRight P Q))
  have h_bracket :=
    ((((((h_uchart.sub h_crossLeft_sum).add h_crossRight_sum).sub h_prc).sub
      h_lov).add h_gradDiv).sub h_crossRightDiv)
  exact h_bracket.const_mul (i.fst.val)⁻¹




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart

end

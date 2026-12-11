module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartSobolevBounds.PerEigenvector
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.UniformBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.EigenIdxPos
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

section MainBound

end MainBound

section MainResults

section TermBounds

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
  (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K : ℕ)

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_wkpNorm_le :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  refine ⟨1, by norm_num, ?_⟩
  rw [_root_.ENNReal.ofReal_one, one_mul]
  exact le_trans (le_of_eq rfl)
    (eigenvectorChartComponentWkpNorm_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)

omit [CompleteSpace E] in
private lemma eigenvectorChartCrossLeftContraction_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set F : (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1) ×
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1)) → EuclN → ℝ :=
    fun x y => (covChartMetricGram (I := I) (M := M) g r (s + 1) α x.1 x.2 y *
        VariationalIdentity.crossLeftTestCoeff (I := I) (M := M) g r s α P₀ x.2 y) *
      ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M) g r s i α x.1 :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hF_def
  have h_data : ∀ x : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1) ×
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1),
      MemWkp (d := Module.finrank ℝ E) K 2 (F x) Ω ∧
        ∃ C : ℝ, 0 ≤ C ∧
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (F x) Ω
            ≤ ENNReal.ofReal C *
              eigenvectorChartRHSWkpControl (I := I) (M := M)
                g r s i α P₀ K := by
    intro x
    have h_factor : MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
            g r s i α x.1 :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
      crossLeftLimitComponent_memWkp (I := I) (M := M)
        g r s i α x.1 K h_pou
    have hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => covChartMetricGram (I := I) (M := M) g r (s + 1) α x.1 x.2 y *
          VariationalIdentity.crossLeftTestCoeff (I := I) (M := M) g r s α P₀ x.2 y) Ω :=
      (Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M)
          g r (s + 1) α x.1 x.2).mul
        (VariationalIdentity.crossLeftTestCoeff_contDiffOn (I := I) (M := M) g r s α P₀ x.2)
    have h_factor_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ EnergyBound.cutoffChartKernelEuclid (I := I) (M := M) α →
          ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
              g r s i α x.1 :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
      rw [EigenvectorWeakSolution.Cross.crossLeftLimitComponent]
      exact EnergyBound.tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
        (I := I) (M := M) g r (s + 1)
        (Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
          (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i)) α x.1
    obtain ⟨h_summand_memWkp, C, hC_nn, hC_bd⟩ :=
      wkpNorm_smooth_coef_mul_ae_zero_factor_le
        (I := I) (M := M) α K
        (EnergyBound.cutoffChartKernelEuclid_isCompact (I := I) (M := M) α)
        (EnergyBound.cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) (M := M) α)
        hcoef_chart h_factor h_factor_ae_zero
    refine ⟨?_, ?_⟩
    · rw [hF_def]; exact h_summand_memWkp
    obtain ⟨C', hC'_nn, hC'_bd⟩ := EigenvectorWeakSolution.Cross.wkpNorm_crossLeftLimitComponent_le
      (I := I) (M := M) g r s i K h_pou α x.1
    refine ⟨C * C', by positivity, ?_⟩
    rw [hF_def]
    have h_aggr_eq :
        (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
            ((∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                  (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                      (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β))
              + ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
                  ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                            (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                              g r s i))
                          β' Q :
                          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                          EuclN → ℝ) y)
                      (chartTargetEuclid (I := I) (M := M) β')))
          = eigenvectorCrossLeftWkpControl (I := I) (M := M) g r s i α K := by
      rw [eigenvectorCrossLeftWkpControl]; rfl
    calc
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => (covChartMetricGram (I := I) (M := M)
              g r (s + 1) α x.1 x.2 y *
            VariationalIdentity.crossLeftTestCoeff (I := I) (M := M) g r s α P₀ x.2 y) *
          ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
              g r s i α x.1 :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
          ≤ ENNReal.ofReal C *
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((EigenvectorWeakSolution.Cross.crossLeftLimitComponent (I := I) (M := M)
                    g r s i α x.1 :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                  EuclN → ℝ) y) Ω := hC_bd
      _ ≤ ENNReal.ofReal C *
            (ENNReal.ofReal C' *
              eigenvectorChartRHSWkpControl (I := I) (M := M)
                g r s i α P₀ K) := by
          gcongr
          rw [hΩ_def]
          refine hC'_bd.trans ?_
          rw [h_aggr_eq]
          gcongr
          exact eigenvectorCrossLeftWkpControl_le_rhsWkpControl (I := I) (M := M)
            g r s i α P₀ K
      _ = ENNReal.ofReal (C * C') *
            eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K := by
          rw [ENNReal.ofReal_mul hC_nn, mul_assoc]
  obtain ⟨C, hC_nn, hC_bd⟩ := wkpNorm_sum_le_of_le_ofReal_mul
    (Ω := Ω) (by norm_num) hΩ_open F
    (eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K)
    (fun x => (h_data x).1) (fun x => (h_data x).2)
  refine ⟨C, hC_nn, ?_⟩
  have h_eq : eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀
      = fun y => ∑ x : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1) ×
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r (s + 1), F x y := by
    funext y
    simp only [eigenvectorChartCrossLeftContraction, hF_def, Fintype.sum_prod_type]
  rw [h_eq, hΩ_def]
  exact hC_bd

omit [CompleteSpace E] in
private lemma eigenvectorChartCrossRightContraction_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set F : (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s ×
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) → EuclN → ℝ :=
    fun x y => (covChartMetricGram (I := I) (M := M) g r s α x.1 x.2 y *
        VariationalIdentity.crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ x.2 y) *
      ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M) g r s i α x.1 :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y
    with hF_def
  have h_data : ∀ x : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s ×
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
      MemWkp (d := Module.finrank ℝ E) K 2 (F x) Ω ∧
        ∃ C : ℝ, 0 ≤ C ∧
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (F x) Ω
            ≤ ENNReal.ofReal C *
              eigenvectorChartRHSWkpControl (I := I) (M := M)
                g r s i α P₀ K := by
    intro x
    have h_factor : MemWkp (d := Module.finrank ℝ E) K 2
        (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
            g r s i α x.1 :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
      crossRightLimitComponent_memWkp (I := I) (M := M)
        g r s i α x.1 K h_pou
    have hcoef_chart : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => covChartMetricGram (I := I) (M := M) g r s α x.1 x.2 y *
          VariationalIdentity.crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ x.2 y) Ω :=
      (Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α x.1 x.2).mul
        (VariationalIdentity.crossRightTestValueCoeff_contDiffOn (I := I) (M := M) g r s α P₀ x.2)
    have h_factor_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
        y ∉ EnergyBound.cutoffChartKernelEuclid (I := I) (M := M) α →
          ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α x.1 :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y = 0 := by
      rw [EigenvectorWeakSolution.Cross.crossRightLimitComponent]
      exact EnergyBound.tensorL2ChartComponentCutoff_ae_zero_off_cutoffChartKernelEuclid
        (I := I) (M := M) g r s
        (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
          (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i)) α x.1
    obtain ⟨h_summand_memWkp, C, hC_nn, hC_bd⟩ :=
      wkpNorm_smooth_coef_mul_ae_zero_factor_le
        (I := I) (M := M) α K
        (EnergyBound.cutoffChartKernelEuclid_isCompact (I := I) (M := M) α)
        (EnergyBound.cutoffChartKernelEuclid_subset_chartTargetEuclid (I := I) (M := M) α)
        hcoef_chart h_factor h_factor_ae_zero
    refine ⟨?_, ?_⟩
    · rw [hF_def]; exact h_summand_memWkp
    obtain ⟨C', hC'_nn, hC'_bd⟩ := EigenvectorWeakSolution.Cross.wkpNorm_crossRightLimitComponent_le
      (I := I) (M := M) g r s i K
      (fun β Q => (h_pou β Q).le_of_le (Nat.le_succ K)) α x.1
    refine ⟨C * C', by positivity, ?_⟩
    rw [hF_def]
    have h_aggr_eq :
        (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
            ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                    (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                        g r s i))
                    β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β))
          = eigenvectorCrossRightWkpControl (I := I) (M := M) g r s i α K := by
      rw [eigenvectorCrossRightWkpControl]; rfl
    calc
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => (covChartMetricGram (I := I) (M := M) g r s α x.1 x.2 y *
            VariationalIdentity.crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ x.2 y) *
          ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α x.1 :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
          ≤ ENNReal.ofReal C *
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
                    g r s i α x.1 :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                  EuclN → ℝ) y) Ω := hC_bd
      _ ≤ ENNReal.ofReal C *
            (ENNReal.ofReal C' *
              eigenvectorChartRHSWkpControl (I := I) (M := M)
                g r s i α P₀ K) := by
          gcongr
          rw [hΩ_def]
          refine hC'_bd.trans ?_
          rw [h_aggr_eq]
          gcongr
          exact eigenvectorCrossRightWkpControl_le_rhsWkpControl (I := I) (M := M)
            g r s i α P₀ K
      _ = ENNReal.ofReal (C * C') *
            eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K := by
          rw [ENNReal.ofReal_mul hC_nn, mul_assoc]
  obtain ⟨C, hC_nn, hC_bd⟩ := wkpNorm_sum_le_of_le_ofReal_mul
    (Ω := Ω) (by norm_num) hΩ_open F
    (eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K)
    (fun x => (h_data x).1) (fun x => (h_data x).2)
  refine ⟨C, hC_nn, ?_⟩
  have h_eq : eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀
      = fun y => ∑ x : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s ×
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s, F x y := by
    funext y
    simp only [eigenvectorChartCrossRightContraction, hF_def, Fintype.sum_prod_type]
  rw [h_eq, hΩ_def]
  exact hC_bd

omit [CompleteSpace E] in
private lemma covPrincipalRotationCoeffLimit_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    LowerOrder.ChartSobolevBounds.wkpNorm_covPrincipalRotationCoeffLimit_le
      (I := I) (M := M) g r s i K α P₀ (fun β Q => h_pou β Q)
  refine ⟨C, hC_nn, ?_⟩
  refine le_trans hC_bd ?_
  gcongr
  exact eigenvectorPartialLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K

omit [CompleteSpace E] in
private lemma covLowerOrderRotationValueCoeffLimit_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  obtain ⟨C, hC_nn, hC_bd⟩ :=
    LowerOrder.ChartSobolevBounds.wkpNorm_covLowerOrderRotationValueCoeffLimit_le
      (I := I) (M := M) g r s i K α P₀ (fun β Q => h_pou β Q)
  refine ⟨2 * C, by positivity, ?_⟩
  have h_sum_le :
      eigenvectorPartialLimitWkpNormSum (I := I) (M := M) g r s i α K
          + eigenvectorComponentLimitWkpNormSum (I := I) (M := M) g r s i α K
        ≤ 2 * eigenvectorChartRHSWkpControl (I := I) (M := M)
            g r s i α P₀ K := by
    rw [two_mul]
    exact add_le_add
      (eigenvectorPartialLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)
      (eigenvectorComponentLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)
  refine le_trans hC_bd ?_
  calc
    ENNReal.ofReal C *
        (eigenvectorPartialLimitWkpNormSum (I := I) (M := M) g r s i α K
          + eigenvectorComponentLimitWkpNormSum (I := I) (M := M) g r s i α K)
        ≤ ENNReal.ofReal C *
            (2 * eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K) := by
          gcongr
    _ = ENNReal.ofReal (2 * C) *
          eigenvectorChartRHSWkpControl (I := I) (M := M)
            g r s i α P₀ K := by
        rw [← ENNReal.ofReal_ofNat 2, ← mul_assoc, ← ENNReal.ofReal_mul hC_nn, mul_comm C 2]

omit [CompleteSpace E] in
private lemma weightedGradCoeffDivLimit_sum_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ∑ l : Fin (Module.finrank ℝ E),
            LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ l y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_data : ∀ l : Fin (Module.finrank ℝ E),
      MemWkp (d := Module.finrank ℝ E) K 2
          (LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l) Ω ∧
        ∃ C : ℝ, 0 ≤ C ∧
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
                g r s i α P₀ l) Ω
            ≤ ENNReal.ofReal C *
              eigenvectorChartRHSWkpControl (I := I) (M := M)
                g r s i α P₀ K := by
    intro l
    refine ⟨?_, ?_⟩
    · rw [hΩ_def]
      exact weightedGradCoeffDivLimit_memWkp (I := I) (M := M)
        g r s i α P₀ l K (fun β Q => h_pou β Q)
    obtain ⟨C, hC_nn, hC_bd⟩ := LowerOrder.ChartSobolevBounds.wkpNorm_weightedGradCoeffDivLimit_le
      (I := I) (M := M) g r s i K α P₀ l (fun β Q => h_pou β Q)
    refine ⟨2 * C, by positivity, ?_⟩
    rw [hΩ_def]
    refine le_trans hC_bd ?_
    have h_sum_le :
        eigenvectorComponentLimitWkpNormSum (I := I) (M := M) g r s i α K
            + eigenvectorPartialLimitWkpNormSum (I := I) (M := M) g r s i α K
          ≤ 2 * eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K := by
      rw [two_mul]
      exact add_le_add
        (eigenvectorComponentLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)
        (eigenvectorPartialLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)
    calc
      ENNReal.ofReal C *
          (eigenvectorComponentLimitWkpNormSum (I := I) (M := M) g r s i α K
            + eigenvectorPartialLimitWkpNormSum (I := I) (M := M) g r s i α K)
          ≤ ENNReal.ofReal C *
              (2 * eigenvectorChartRHSWkpControl (I := I) (M := M)
                g r s i α P₀ K) := by
            gcongr
      _ = ENNReal.ofReal (2 * C) *
            eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K := by
          rw [← ENNReal.ofReal_ofNat 2, ← mul_assoc, ← ENNReal.ofReal_mul hC_nn,
            mul_comm C 2]
  exact wkpNorm_sum_le_of_le_ofReal_mul (Ω := Ω) (by norm_num) hΩ_open
    (fun l => LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
      g r s i α P₀ l)
    (eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K)
    (fun l => (h_data l).1) (fun l => (h_data l).2)

omit [CompleteSpace E] in
private lemma eigenvectorChartWeightedDivergence_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_sum_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ∑ l : Fin (Module.finrank ℝ E),
        LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
          g r s i α P₀ l y) Ω :=
    Sobolev.Euclidean.memWkp_finset_sum (by norm_num) hΩ_open
      (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun l => LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ l)
      (fun l _ => weightedGradCoeffDivLimit_memWkp (I := I) (M := M)
        g r s i α P₀ l K (fun β Q => h_pou β Q))
  have h_sum_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartPouKernel (I := I) (M := M) α →
        (∑ l : Fin (Module.finrank ℝ E),
          LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ l y) = 0 :=
    Filter.Eventually.of_forall (fun _y hy =>
      Finset.sum_eq_zero (fun l _ =>
        EnergyBound.weightedGradCoeffDivLimit_eq_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ l hy))
  obtain ⟨_, C₁, hC₁_nn, hC₁_bd⟩ := wkpNorm_smooth_coef_mul_ae_zero_factor_le
    (I := I) (M := M) α K
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (Elliptic.one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
    h_sum_memWkp h_sum_ae_zero
  obtain ⟨C₂, hC₂_nn, hC₂_bd⟩ :=
    weightedGradCoeffDivLimit_sum_wkpNorm_le
      (I := I) (M := M) g r s i α P₀ K h_pou
  refine ⟨C₁ * C₂, by positivity, ?_⟩
  have h_term6_eq : eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀
      = fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
          (∑ l : Fin (Module.finrank ℝ E),
            LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ l y) := rfl
  rw [h_term6_eq]
  calc
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
          (∑ l : Fin (Module.finrank ℝ E),
            LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
              g r s i α P₀ l y)) Ω
        ≤ ENNReal.ofReal C₁ *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ∑ l : Fin (Module.finrank ℝ E),
                LowerOrder.weightedGradCoeffDivLimit (I := I) (M := M)
                  g r s i α P₀ l y) Ω := hC₁_bd
    _ ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₂ *
            eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K) := by
        gcongr
    _ = ENNReal.ofReal (C₁ * C₂) *
          eigenvectorChartRHSWkpControl (I := I) (M := M)
            g r s i α P₀ K := by
        rw [ENNReal.ofReal_mul hC₁_nn, mul_assoc]

omit [CompleteSpace E] in
private lemma eigenvectorChartCrossRightDivergence_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have h_div_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀) Ω :=
    crossRightGradCoeffDivLimit_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
  have h_div_ae_zero : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      y ∉ chartPouKernel (I := I) (M := M) α →
        EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
          g r s i α P₀ y = 0 :=
    Filter.Eventually.of_forall (fun y hy_imp =>
      crossRightGradCoeffDivLimit_eq_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ hy_imp)
  obtain ⟨_, C₁, hC₁_nn, hC₁_bd⟩ := wkpNorm_smooth_coef_mul_ae_zero_factor_le
    (I := I) (M := M) α K
    (chartPouKernel_isCompact (I := I) (M := M) α)
    (chartPouKernel_subset_chartTargetEuclid (I := I) (M := M) α)
    (Elliptic.one_div_densityOnEuclid_contDiffOn (I := I) (M := M) g α)
    h_div_memWkp h_div_ae_zero
  obtain ⟨C₂, hC₂_nn, hC₂_bd⟩ :=
    EigenvectorWeakSolution.Cross.wkpNorm_crossRightGradCoeffDivLimit_le
      (I := I) (M := M) g r s i α P₀ K (fun β Q => h_pou β Q)
  refine ⟨C₁ * (2 * C₂), by positivity, ?_⟩
  have h_term7_eq : eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀
      = fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
          EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ y := rfl
  rw [h_term7_eq]
  have h_sum_le :
      eigenvectorCrossRightLimitWkpNormSum (I := I) (M := M) g r s i α K
          + eigenvectorCutoffPartialLimitWkpNormSum (I := I) (M := M) g r s i α K
        ≤ 2 * eigenvectorChartRHSWkpControl (I := I) (M := M)
            g r s i α P₀ K := by
    rw [two_mul]
    exact add_le_add
      (eigenvectorCrossRightLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)
      (eigenvectorCutoffPartialLimitWkpNormSum_le_rhsWkpControl (I := I) (M := M) g r s i α P₀ K)
  calc
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun y => (1 / Elliptic.densityOnEuclid (I := I) g α y) *
          EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
            g r s i α P₀ y) Ω
        ≤ ENNReal.ofReal C₁ *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (EigenvectorWeakSolution.Cross.crossRightGradCoeffDivLimit (I := I) (M := M)
                g r s i α P₀) Ω := hC₁_bd
    _ ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₂ *
            (2 * eigenvectorChartRHSWkpControl (I := I) (M := M)
              g r s i α P₀ K)) := by
        rw [hΩ_def]
        gcongr
        refine le_trans hC₂_bd ?_
        gcongr
        exact h_sum_le
    _ = ENNReal.ofReal (C₁ * (2 * C₂)) *
          eigenvectorChartRHSWkpControl (I := I) (M := M)
            g r s i α P₀ K := by
        rw [ENNReal.ofReal_mul hC₁_nn,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat 2]
        ring

end TermBounds

section BracketBound

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
  (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K : ℕ)

omit [CompleteSpace E] in
private lemma eigenvectorChartRHSNumerator_wkpNorm_le
    (h_pou : eigenvectorResolventChartWkpRegularity (I := I) (M := M) g r s i K) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal C *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hM1 := eigenvectorChartComponentFun_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  have hM2 := eigenvectorChartCrossLeftContraction_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  have hM3 := eigenvectorChartCrossRightContraction_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  have hM4 := covPrincipalRotationCoeffLimit_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  have hM5 := covLowerOrderRotationValueCoeffLimit_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  have hM6 := eigenvectorChartWeightedDivergence_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  have hM7 := eigenvectorChartCrossRightDivergence_memWkp (I := I) (M := M)
    g r s i α P₀ K h_pou
  rw [← hΩ_def] at hM1 hM2 hM3 hM4 hM5 hM6 hM7
  have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hB12 : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
        - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y) Ω :=
    MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open hM1 hM2
  have hB123 : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
          - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
        + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y) Ω :=
    MemWkp.add (d := Module.finrank ℝ E) hp2 hΩ_open hB12 hM3
  have hB1234 : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
            - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
          + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y)
        - LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ y) Ω :=
    MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open hB123 hM4
  have hB12345 : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => (((eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
              - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
            + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y)
          - LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ y)
        - LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ y) Ω :=
    MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open hB1234 hM5
  have hB123456 : MemWkp (d := Module.finrank ℝ E) K 2
      (fun y => ((((eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
                - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
              + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y)
            - LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ y)
          - LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ y)
        + eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀ y) Ω :=
    MemWkp.add (d := Module.finrank ℝ E) hp2 hΩ_open hB12345 hM6
  obtain ⟨D1, hD1_nn, hD1⟩ := eigenvectorChartComponentFun_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K
  obtain ⟨D2, hD2_nn, hD2⟩ := eigenvectorChartCrossLeftContraction_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  obtain ⟨D3, hD3_nn, hD3⟩ := eigenvectorChartCrossRightContraction_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  obtain ⟨D4, hD4_nn, hD4⟩ := covPrincipalRotationCoeffLimit_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  obtain ⟨D5, hD5_nn, hD5⟩ := covLowerOrderRotationValueCoeffLimit_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  obtain ⟨D6, hD6_nn, hD6⟩ := eigenvectorChartWeightedDivergence_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  obtain ⟨D7, hD7_nn, hD7⟩ := eigenvectorChartCrossRightDivergence_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  rw [← hΩ_def] at hD1 hD2 hD3 hD4 hD5 hD6 hD7
  refine ⟨D1 + D2 + D3 + D4 + D5 + D6 + D7, by positivity, ?_⟩
  have h_tri :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀) Ω
        ≤ iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀) Ω
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀) Ω
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀) Ω
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀) Ω
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀) Ω
          + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀) Ω := by
    have h_bracket_eq :
        eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀
        = fun y =>
            (((((eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
                  - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
                + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y)
              - LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ y)
            - LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ y)
          + eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀ y)
          - eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀ y := by
      funext y
      simp only [eigenvectorChartRHSNumerator, Pi.sub_apply, Pi.add_apply]
    rw [h_bracket_eq]
    refine le_trans (wkpNorm_sub_le (k := K) (by norm_num) hΩ_open hB123456 hM7) ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans (wkpNorm_add_le (d := Module.finrank ℝ E)
      (by norm_num) hΩ_open hB12345 hM6) ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans (wkpNorm_sub_le (k := K) (by norm_num) hΩ_open hB1234 hM5) ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans (wkpNorm_sub_le (k := K) (by norm_num) hΩ_open hB123 hM4) ?_
    refine add_le_add ?_ (le_refl _)
    refine le_trans (wkpNorm_add_le (d := Module.finrank ℝ E)
      (by norm_num) hΩ_open hB12 hM3) ?_
    refine add_le_add ?_ (le_refl _)
    exact wkpNorm_sub_le (k := K) (by norm_num) hΩ_open hM1 hM2
  refine le_trans h_tri ?_
  have h_seven :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀) Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀) Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀) Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀) Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀) Ω
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀) Ω
      ≤ ENNReal.ofReal D1 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K
          + ENNReal.ofReal D2 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K
          + ENNReal.ofReal D3 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K
          + ENNReal.ofReal D4 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K
          + ENNReal.ofReal D5 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K
          + ENNReal.ofReal D6 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K
          + ENNReal.ofReal D7 *
            eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K :=
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hD1 hD2) hD3) hD4) hD5) hD6) hD7
  refine le_trans h_seven ?_
  rw [ENNReal.ofReal_add (by positivity) hD7_nn,
    ENNReal.ofReal_add (by positivity) hD6_nn,
    ENNReal.ofReal_add (by positivity) hD5_nn,
    ENNReal.ofReal_add (by positivity) hD4_nn,
    ENNReal.ofReal_add (by positivity) hD3_nn,
    ENNReal.ofReal_add hD1_nn hD2_nn]
  rw [add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]

end BracketBound

section MainBound

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_wkpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          (iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I)
                      (M := M) g r s) i) α P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α)
            + (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
                ((∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                            (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                              g r s i))
                          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                          EuclN → ℝ) y)
                      (chartTargetEuclid (I := I) (M := M) β))
                  + ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
                      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                          (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M)
                              g r s
                              (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                                (ChartPartial.eigenvectorResolvent (I := I)
                                  (M := M) g r s i))
                              β' Q :
                              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                              EuclN → ℝ) y)
                          (chartTargetEuclid (I := I) (M := M) β')))
            + (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
                ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                        (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                          (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                            g r s i))
                        β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                        EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) β))
            + (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                ∑ k : Fin (Module.finrank ℝ E),
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
                        g r s i α P k :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                      EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) α))
            + (∑ p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                  (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
                      g r s i α p :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) α))
            + (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                  (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I)
                      (M := M) g r s i α P :
                    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                    EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) α))
            + (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                ∑ l : Fin (Module.finrank ℝ E),
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I)
                        (M := M) g r s i α P l :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                      EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) α))) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hμ_pos : 0 < i.fst.val := SmoothRepresentative.tensorEigenIdx_val_pos (I := I) (M := M) i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  have h_bracket_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀) Ω := by
    have hM1 := eigenvectorChartComponentFun_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    have hM2 := eigenvectorChartCrossLeftContraction_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    have hM3 := eigenvectorChartCrossRightContraction_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    have hM4 := covPrincipalRotationCoeffLimit_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    have hM5 := covLowerOrderRotationValueCoeffLimit_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    have hM6 := eigenvectorChartWeightedDivergence_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    have hM7 := eigenvectorChartCrossRightDivergence_memWkp (I := I) (M := M)
      g r s i α P₀ K h_pou
    rw [← hΩ_def] at hM1 hM2 hM3 hM4 hM5 hM6 hM7
    have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have h_bracket_eq :
        eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀
        = fun y =>
            (((((eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
                  - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
                + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y)
              - LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ y)
            - LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ y)
          + eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀ y)
          - eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀ y := by
      funext y
      simp only [eigenvectorChartRHSNumerator, Pi.sub_apply, Pi.add_apply]
    rw [h_bracket_eq]
    exact MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open
      (MemWkp.add (d := Module.finrank ℝ E) hp2 hΩ_open
        (MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open
          (MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open
            (MemWkp.add (d := Module.finrank ℝ E) hp2 hΩ_open
              (MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open hM1 hM2) hM3)
            hM4) hM5) hM6) hM7
  obtain ⟨C, hC_nn, hC_bd⟩ := eigenvectorChartRHSNumerator_wkpNorm_le
    (I := I) (M := M) g r s i α P₀ K h_pou
  rw [← hΩ_def] at hC_bd
  refine ⟨C, hC_nn, ?_⟩
  have h_smul_eq :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHS (I := I) (M := M)
            g r s i α P₀) Ω
        = ENNReal.ofReal (i.fst.val)⁻¹ *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀) Ω := by
    rw [eigenvectorChartRHS_eq_eigenvalue_inv_smul_numerator (I := I) (M := M)
      g r s i α P₀]
    have h := wkpNorm_const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_bracket_memWkp (i.fst.val)⁻¹
    change iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun x => (i.fst.val)⁻¹ *
          eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀ x) Ω = _
    rw [h, Real.eNorm_of_nonneg hμ_inv_nn]
  rw [h_smul_eq]
  have h_step :
      ENNReal.ofReal (i.fst.val)⁻¹ *
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀) Ω
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
    rw [ENNReal.ofReal_mul hμ_inv_nn, mul_assoc]
    gcongr
  refine le_trans h_step (le_of_eq ?_)
  simp only [hΩ_def, eigenvectorChartRHSWkpControl, eigenvectorChartComponentWkpNorm,
    eigenvectorCrossLeftWkpControl, eigenvectorCrossRightWkpControl,
    eigenvectorPartialLimitWkpNormSum, eigenvectorComponentLimitWkpNormSum,
    eigenvectorCrossRightLimitWkpNormSum, eigenvectorCutoffPartialLimitWkpNormSum,
    resolventH1ComplChartWkpNorm]

end MainBound

section UniformMainBound

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_wkpNorm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
            (iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                    (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                      (tensorResolventL2_isCompactOperator (I := I)
                        (M := M) g r s) i) α P₀ :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) α)
              + (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
                  ((∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M)
                            g r s
                            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                              (ChartPartial.eigenvectorResolvent (I := I)
                                (M := M) g r s i))
                            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                            EuclN → ℝ) y)
                        (chartTargetEuclid (I := I) (M := M) β))
                    + ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
                        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
                            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M)
                                g r s
                                (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                                  (ChartPartial.eigenvectorResolvent (I := I)
                                    (M := M) g r s i))
                                β' Q :
                                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                                EuclN → ℝ) y)
                            (chartTargetEuclid (I := I) (M := M) β')))
              + (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
                  ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                            (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                              g r s i))
                          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                          EuclN → ℝ) y)
                      (chartTargetEuclid (I := I) (M := M) β))
              + (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                  ∑ k : Fin (Module.finrank ℝ E),
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                      (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
                          g r s i α P k :
                        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                        EuclN → ℝ) y)
                      (chartTargetEuclid (I := I) (M := M) α))
              + (∑ p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
                        g r s i α p :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                      EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) α))
              + (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                  iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                    (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I)
                        (M := M) g r s i α P :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                      EuclN → ℝ) y)
                    (chartTargetEuclid (I := I) (M := M) α))
              + (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                  ∑ l : Fin (Module.finrank ℝ E),
                    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
                      (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I)
                          (M := M) g r s i α P l :
                        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                        EuclN → ℝ) y)
                      (chartTargetEuclid (I := I) (M := M) α))) := by
  classical
  obtain ⟨C, hC_nn, hC_bd⟩ := eigenvectorChartRHSNumerator_wkpNorm_le_uniform
    (I := I) (M := M) g r s α P₀ K h_pou
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hscale (f : EuclN → ℝ) (a : ℝ) (B : ℝ≥0∞)
      (hf : MemWkp (d := Module.finrank ℝ E) K 2 f Ω)
      (ha : 0 ≤ a)
      (hB : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 f Ω ≤ B) :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun x => a * f x) Ω ≤ ENNReal.ofReal a * B := by
    rw [wkpNorm_const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open hf a,
      Real.eNorm_of_nonneg ha]
    exact mul_le_mul' le_rfl hB
  refine ⟨C, hC_nn, fun i => ?_⟩
  have hμ_pos : 0 < i.fst.val := SmoothRepresentative.tensorEigenIdx_val_pos (I := I) (M := M) i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  have h_bracket_memWkp : MemWkp (d := Module.finrank ℝ E) K 2
      (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀) Ω := by
    have hM1 := eigenvectorChartComponentFun_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    have hM2 := eigenvectorChartCrossLeftContraction_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    have hM3 := eigenvectorChartCrossRightContraction_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    have hM4 := covPrincipalRotationCoeffLimit_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    have hM5 := covLowerOrderRotationValueCoeffLimit_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    have hM6 := eigenvectorChartWeightedDivergence_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    have hM7 := eigenvectorChartCrossRightDivergence_memWkp (I := I) (M := M)
      g r s i α P₀ K (h_pou i)
    rw [← hΩ_def] at hM1 hM2 hM3 hM4 hM5 hM6 hM7
    have hp2 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
    have h_bracket_eq :
        eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀
        = fun y =>
            (((((eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ y
                  - eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ y)
                + eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ y)
              - LowerOrder.covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ y)
            - LowerOrder.covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ y)
          + eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀ y)
          - eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀ y := by
      funext y
      simp only [eigenvectorChartRHSNumerator, Pi.sub_apply, Pi.add_apply]
    rw [h_bracket_eq]
    exact MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open
      (MemWkp.add (d := Module.finrank ℝ E) hp2 hΩ_open
        (MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open
          (MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open
            (MemWkp.add (d := Module.finrank ℝ E) hp2 hΩ_open
              (MemWkp.sub (d := Module.finrank ℝ E) hp2 hΩ_open hM1 hM2) hM3)
            hM4) hM5) hM6) hM7
  have h_step :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀) Ω
        ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * C) *
          eigenvectorChartRHSWkpControl (I := I) (M := M) g r s i α P₀ K := by
    rw [eigenvectorChartRHS_eq_eigenvalue_inv_smul_numerator (I := I) (M := M)
      g r s i α P₀, ENNReal.ofReal_mul hμ_inv_nn, mul_assoc]
    exact hscale (eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀)
      (i.fst.val)⁻¹ _ h_bracket_memWkp hμ_inv_nn (hC_bd i)
  refine le_trans h_step (le_of_eq ?_)
  simp only [hΩ_def, eigenvectorChartRHSWkpControl, eigenvectorChartComponentWkpNorm,
    eigenvectorCrossLeftWkpControl, eigenvectorCrossRightWkpControl,
    eigenvectorPartialLimitWkpNormSum, eigenvectorComponentLimitWkpNormSum,
    eigenvectorCrossRightLimitWkpNormSum, eigenvectorCutoffPartialLimitWkpNormSum,
    resolventH1ComplChartWkpNorm]

end UniformMainBound

end MainResults




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev

end

module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartL2Convergence
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.L2Approximation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder




open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Coordinates


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

def approxComponentLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s) (n : ℕ) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (Integration.L2.Tensor.tensorChartComponent_memLp (I := I) (M := M) g r s
    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    α P.1 P.2).toLp
    (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
      (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor α P.1 P.2)

open DifferentialGeometry.Analysis.Spectral in
def componentLpLimit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  letI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  i.fst.val •
    Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i)
      α P

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma approxComponentLp_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s) :
    Filter.Tendsto
      (fun n => approxComponentLp (I := I) (M := M) g r s i α P n)
      atTop
      (𝓝 (componentLpLimit (I := I) (M := M) g r s i α P)) := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h_tendsto :=
    (ChartPartial.eigenvectorChartComponentL2_tendsto (I := I) (M := M)
      g r s i α P).const_smul i.fst.val
  have h_term : ∀ n : ℕ,
      i.fst.val •
        Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          ((i.fst.val)⁻¹ •
            (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor) : TensorL2 r s g)) α P =
        approxComponentLp (I := I) (M := M) g r s i α P n := by
    intro n
    rw [ChartPartial.eigenvectorChartComponentL2_approx_eq (I := I) (M := M)
      g r s i α P n, smul_smul, mul_inv_cancel₀ i.fst.val_ne_zero,
      one_smul]
    rfl
  rw [show (fun n => i.fst.val •
        Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          ((i.fst.val)⁻¹ •
            (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor) : TensorL2 r s g)) α P) =
      (fun n => approxComponentLp (I := I) (M := M)
        g r s i α P n) from funext h_term] at h_tendsto
  exact h_tendsto

def approxPartialLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (ChartPartial.chosenWeakPartialOrZero_tensorChartComponent_memLp (I := I) (M := M) g r s
    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
    α P.1 P.2 k).toLp
    (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
      (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
        (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor α P.1 P.2)
      (chartTargetEuclid (I := I) (M := M) α))

def partialLpLimit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  i.fst.val •
    ChartPartial.eigenvectorChartPartialLp (I := I) (M := M) g r s i α P k

omit [CompleteSpace E] in
lemma approxPartialLp_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => approxPartialLp (I := I) (M := M) g r s i α P k n)
      atTop
      (𝓝 (partialLpLimit (I := I) (M := M) g r s i α P k)) := by
  classical
  have h_tendsto :=
    (ChartPartial.eigenvectorChartPartialLp_tendsto (I := I) (M := M)
      g r s i α P k).const_smul i.fst.val
  have h_term : ∀ n : ℕ,
      i.fst.val •
        ((i.fst.val)⁻¹ •
          ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k
            (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n))) =
        approxPartialLp (I := I) (M := M) g r s i α P k n := by
    intro n
    rw [ChartPartial.eigenvectorChartPartialLp_approx_eq (I := I) (M := M)
      g r s i α P k n, smul_smul, mul_inv_cancel₀ i.fst.val_ne_zero,
      one_smul]
    rfl
  rw [show (fun n => i.fst.val •
        ((i.fst.val)⁻¹ •
          ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k
            (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n)))) =
      (fun n => approxPartialLp (I := I) (M := M)
        g r s i α P k n) from funext h_term] at h_tendsto
  exact h_tendsto

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_bound_indicator_chartPouKernel
    (α : M) {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ y : EuclN,
        ‖Set.indicator (chartPouKernel (I := I) (M := M) α) c y‖ ≤ C) ∧
      AEStronglyMeasurable
        (Set.indicator (chartPouKernel (I := I) (M := M) α) c)
        (chartLebesgueMeasure (I := I) (M := M) α) := by
  obtain ⟨C, hC_nn, hC⟩ := exists_bound_on_chartPouKernel (I := I) (M := M) α hc
  refine ⟨C, hC_nn, fun y => ?_,
    aestronglyMeasurable_indicator_mul (I := I) (M := M) α hc⟩
  by_cases hy : y ∈ chartPouKernel (I := I) (M := M) α
  · rw [Set.indicator_of_mem hy]
    exact hC y hy
  · rw [Set.indicator_of_notMem hy, norm_zero]
    exact hC_nn

omit [CompleteSpace E] in
lemma tendsto_componentSummand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    (hP_memLp : ∀ n : ℕ,
      MemLp (fun y => c y *
        Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor α P.1 P.2 y) 2
        (chartLebesgueMeasure (I := I) (M := M) α))
    (hlim_memLp : MemLp
      (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α) c y *
        (componentLpLimit (I := I) (M := M) g r s i α P :
          EuclN → ℝ) y) 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    Filter.Tendsto
      (fun n => (hP_memLp n).toLp _)
      atTop
      (𝓝 (hlim_memLp.toLp _)) := by
  classical
  obtain ⟨C, hC_nn, hci_bd₀, hci_meas₀⟩ :=
    exists_bound_indicator_chartPouKernel (I := I) (M := M) α hc
  set ci : EuclN → ℝ := Set.indicator (chartPouKernel (I := I) (M := M) α) c
    with hci_def
  have hci_bd : ∀ y : EuclN, ‖ci y‖ ≤ C := by
    intro y
    rw [hci_def]
    exact hci_bd₀ y
  have hci_meas : AEStronglyMeasurable ci
      (chartLebesgueMeasure (I := I) (M := M) α) := by
    rw [hci_def]
    exact hci_meas₀
  have h_engine := tendsto_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
    (approxComponentLp_tendsto (I := I) (M := M) g r s i α P)
  have h_term : ∀ n : ℕ,
      (memLp_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
        (Lp.memLp (approxComponentLp (I := I) (M := M)
          g r s i α P n))).toLp _ =
        (hP_memLp n).toLp _ := by
    intro n
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (Filter.EventuallyEq.trans ?_
      (MemLp.coeFn_toLp _).symm)
    have hcomp : (approxComponentLp (I := I) (M := M)
        g r s i α P n : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
        Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor α P.1 P.2 := by
      rw [approxComponentLp]; exact MemLp.coeFn_toLp _
    filter_upwards [hcomp] with y hy
    rw [hy]
    by_cases hker : y ∈ chartPouKernel (I := I) (M := M) α
    · rw [hci_def, Set.indicator_of_mem hker]
    · rw [hci_def, Set.indicator_of_notMem hker, zero_mul,
        tensorChartComponent_eq_zero_off_chartPouKernel
          (I := I) (M := M) g r s _ α P.1 P.2 hker, mul_zero]
  have h_lim :
      (memLp_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
        (Lp.memLp (componentLpLimit (I := I) (M := M)
          g r s i α P))).toLp _ = hlim_memLp.toLp _ := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm
  rw [show (fun n => (memLp_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
        (Lp.memLp (approxComponentLp (I := I) (M := M)
          g r s i α P n))).toLp _) =
      (fun n => (hP_memLp n).toLp _) from funext h_term, h_lim] at h_engine
  exact h_engine

omit [CompleteSpace E] in
lemma tendsto_partialSummand
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α))
    (hP_memLp : ∀ n : ℕ,
      MemLp (fun y => c y *
        euclidPartial (E := E) k
          (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α P.1 P.2) y) 2
        (chartLebesgueMeasure (I := I) (M := M) α))
    (hlim_memLp : MemLp
      (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α) c y *
        (partialLpLimit (I := I) (M := M) g r s i α P k :
          EuclN → ℝ) y) 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    Filter.Tendsto
      (fun n => (hP_memLp n).toLp _)
      atTop
      (𝓝 (hlim_memLp.toLp _)) := by
  classical
  obtain ⟨C, hC_nn, hci_bd₀, hci_meas₀⟩ :=
    exists_bound_indicator_chartPouKernel (I := I) (M := M) α hc
  set ci : EuclN → ℝ := Set.indicator (chartPouKernel (I := I) (M := M) α) c
    with hci_def
  have hci_bd : ∀ y : EuclN, ‖ci y‖ ≤ C := by
    intro y
    rw [hci_def]
    exact hci_bd₀ y
  have hci_meas : AEStronglyMeasurable ci
      (chartLebesgueMeasure (I := I) (M := M) α) := by
    rw [hci_def]
    exact hci_meas₀
  have h_engine := tendsto_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
    (approxPartialLp_tendsto (I := I) (M := M) g r s i α P k)
  have h_term : ∀ n : ℕ,
      (memLp_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
        (Lp.memLp (approxPartialLp (I := I) (M := M)
          g r s i α P k n))).toLp _ =
        (hP_memLp n).toLp _ := by
    intro n
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (Filter.EventuallyEq.trans ?_
      (MemLp.coeFn_toLp _).symm)
    have hpart : (approxPartialLp (I := I) (M := M)
        g r s i α P k n : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
        euclidPartial (E := E) k
          (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α P.1 P.2) := by
      refine (MemLp.coeFn_toLp _).trans ?_
      exact chosenWeakPartialOrZero_tensorChartComponent_ae_eq (I := I) (M := M)
        g r s (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor α P.1 P.2 k
    filter_upwards [hpart] with y hy
    rw [hy]
    by_cases hker : y ∈ chartPouKernel (I := I) (M := M) α
    · rw [hci_def, Set.indicator_of_mem hker]
    · rw [hci_def, Set.indicator_of_notMem hker, zero_mul,
        euclidPartial_tensorChartComponent_eq_zero_off_chartPouKernel
          (I := I) (M := M) g r s _ α P.1 P.2 k hker, mul_zero]
  have h_lim :
      (memLp_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
        (Lp.memLp (partialLpLimit (I := I) (M := M)
          g r s i α P k))).toLp _ = hlim_memLp.toLp _ := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (MemLp.coeFn_toLp _).symm
  rw [show (fun n => (memLp_bdd_mul (I := I) (M := M) α hC_nn hci_bd hci_meas
        (Lp.memLp (approxPartialLp (I := I) (M := M)
          g r s i α P k n))).toLp _) =
      (fun n => (hP_memLp n).toLp _) from funext h_term, h_lim] at h_engine
  exact h_engine

omit [CompleteSpace E] in
lemma memLp_factor_mul_componentAtom
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s) (n : ℕ)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    MemLp
      (fun y => c y *
        Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor α P.1 P.2 y) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  obtain ⟨C, hC_nn, hci_bd, hci_meas⟩ :=
    exists_bound_indicator_chartPouKernel (I := I) (M := M) α hc
  have h_eq :
      (fun y => c y *
        Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor α P.1 P.2 y) =
        (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α) c y *
          Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α P.1 P.2 y) := by
    funext y
    by_cases hker : y ∈ chartPouKernel (I := I) (M := M) α
    · rw [Set.indicator_of_mem hker]
    · rw [Set.indicator_of_notMem hker, zero_mul,
        tensorChartComponent_eq_zero_off_chartPouKernel
          (I := I) (M := M) g r s _ α P.1 P.2 hker, mul_zero]
  rw [h_eq]
  have hf := Integration.L2.Tensor.tensorChartComponent_memLp (I := I) (M := M) g r s
    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
      g r s i n).toCcTensor α P.1 P.2
  refine MemLp.of_le_mul (c := C) hf (hci_meas.mul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hci_bd y) (norm_nonneg _)

omit [CompleteSpace E] in
lemma memLp_factor_mul_partialAtom
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ)
    {c : EuclN → ℝ}
    (hc : ContDiffOn ℝ ∞ c (chartTargetEuclid (I := I) (M := M) α)) :
    MemLp
      (fun y => c y *
        euclidPartial (E := E) k
          (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α P.1 P.2) y) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  obtain ⟨C, hC_nn, hci_bd, hci_meas⟩ :=
    exists_bound_indicator_chartPouKernel (I := I) (M := M) α hc
  have h_eq :
      (fun y => c y *
        euclidPartial (E := E) k
          (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor α P.1 P.2) y) =
        (fun y => Set.indicator (chartPouKernel (I := I) (M := M) α) c y *
          euclidPartial (E := E) k
            (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor α P.1 P.2) y) := by
    funext y
    by_cases hker : y ∈ chartPouKernel (I := I) (M := M) α
    · rw [Set.indicator_of_mem hker]
    · rw [Set.indicator_of_notMem hker, zero_mul,
        euclidPartial_tensorChartComponent_eq_zero_off_chartPouKernel
          (I := I) (M := M) g r s _ α P.1 P.2 k hker, mul_zero]
  rw [h_eq]
  have hf := MemLp.ae_eq
    (chosenWeakPartialOrZero_tensorChartComponent_ae_eq (I := I) (M := M) g r s
      (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor α P.1 P.2 k)
    (ChartPartial.chosenWeakPartialOrZero_tensorChartComponent_memLp (I := I) (M := M) g r s
      (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
      α P.1 P.2 k)
  refine MemLp.of_le_mul (c := C) hf (hci_meas.mul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun y => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hci_bd y) (norm_nonneg _)




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder

end

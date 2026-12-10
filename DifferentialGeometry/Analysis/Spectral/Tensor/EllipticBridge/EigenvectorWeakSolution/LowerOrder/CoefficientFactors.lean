module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartL2Convergence
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart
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

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma chartPushedRaw_tensorChartComponentRaw_pouSmul_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    Integration.Measure.Chart.chartPushedRaw I α
        (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α S) α Idx Jdx) =
      Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx := by
  rw [EigenvectorWeakSolution.Component.tensorChartComponentRaw_pouSmul_eq_tensorChartComponentPou
    (I := I) (M := M) g r s α S Idx Jdx, Tensor.tensorChartComponent_def]

def principalRotationFactor
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
        chartInvGramEuclid (I := I) g α k l y *
      euclidPartial (E := E) l (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma principalRotationFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (principalRotationFactor (I := I) (M := M) g r s α P₀ P Q k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  ((Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul
      (chartInvGramEuclid_contDiffOn (I := I) g α k l)).mul
    (Elliptic.TensorRegularity.WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α l
      (Elliptic.TensorRegularity.DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀))

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma covDerivLowerOrderTerm_pouSmul_eqOn_coeffFactors
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (S : SmoothCcTensor g r s)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α S) α m Idx Jdx y =
      ∑ p : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
        Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α m Idx p.1 Jdx p.2 y *
          Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α p.1 p.2 y := by
  classical
  rw [Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm_def]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [EigenvectorWeakSolution.Component.tensorChartComponentRaw_pouSmul_eq_tensorChartComponentPou
    (I := I) (M := M) g r s α S p.1 p.2,
    Tensor.tensorChartComponent_def,
    Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α p.1 p.2) hy]

def weightedGradFactor
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E))
    (P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    (p : Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y =>
    Elliptic.densityOnEuclid (I := I) g α y *
        Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          chartInvGramEuclid (I := I) g α k l y *
        Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k P.1 p.1 P.2 p.2 y *
      Elliptic.TensorRegularity.DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma weightedGradFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E))
    (P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    (p : Tensor.Components.TensorCompIdx (E := E) r s) :
    ContDiffOn ℝ ∞ (weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p)
      (chartTargetEuclid (I := I) (M := M) α) :=
  ((((Elliptic.densityOnEuclid_contDiffOn (I := I) g α).mul
        (Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q)).mul
      (chartInvGramEuclid_contDiffOn (I := I) g α k l)).mul
    (Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
      g r s α k P.1 p.1 P.2 p.2)).mul
    (Elliptic.TensorRegularity.DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma weightedGradCoeff_pouSmul_eqOn_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) (S : SmoothCcTensor g r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Elliptic.TensorRegularity.WeakSolution.weightedGradCoeff (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α S) α P₀ l y =
      ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
              weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p y *
                Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
                  S α p.1 p.2 y := by
  classical
  simp only [Elliptic.TensorRegularity.WeakSolution.weightedGradCoeff, Elliptic.TensorRegularity.WeakSolution.covLowerOrderRotationGradCoeff_def]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [covDerivLowerOrderTerm_pouSmul_eqOn_coeffFactors (I := I) (M := M) g r s α
    S k P.1 P.2 hy]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [weightedGradFactor]
  ring

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
lemma euclidPartial_weightedGradCoeff_pouSmul_eqOn_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E)) (S : SmoothCcTensor g r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) l
        (Elliptic.TensorRegularity.WeakSolution.weightedGradCoeff (I := I) (M := M) g r s
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α S) α P₀ l) y =
      (∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                euclidPartial (E := E) l
                    (weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p) y *
                  Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
                    S α p.1 p.2 y)
        + ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p y *
                    euclidPartial (E := E) l
                      (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
                        S α p.1 p.2) y := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  set wₙ : SmoothCcTensor g r s := S with hwₙ_def
  set Sum4 : EuclN → ℝ := fun z =>
    ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
      ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ k : Fin (Module.finrank ℝ E),
          ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
            weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p z *
              Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α p.1 p.2 z
    with hSum4_def
  have hcoeff_evt :
      Elliptic.TensorRegularity.WeakSolution.weightedGradCoeff (I := I) (M := M) g r s
          (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α wₙ) α P₀ l =ᶠ[𝓝 y] Sum4 := by
    refine Filter.eventually_of_mem (hopen.mem_nhds hy) (fun z hz => ?_)
    rw [hSum4_def]
    exact weightedGradCoeff_pouSmul_eqOn_section (I := I) (M := M)
      g r s α P₀ l wₙ hz
  rw [euclidPartial_def, hcoeff_evt.fderiv_eq, ← euclidPartial_def]
  have hleaf_diff : ∀ P Q : Tensor.Components.TensorCompIdx (E := E) r s,
      ∀ k : Fin (Module.finrank ℝ E), ∀ p : Tensor.Components.TensorCompIdx (E := E) r s,
      DifferentiableAt ℝ
        (fun z => weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p z *
          Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α p.1 p.2 z) y :=
    fun P Q k p =>
      (differentiableAt_of_contDiffOn_chartTarget (I := I) (M := M) α
        (weightedGradFactor_contDiffOn (I := I) (M := M) g r s α P₀ l P Q k p)
        hy).mul
      (differentiableAt_tensorChartComponent (I := I) (M := M) g r s wₙ α
        p.1 p.2 y)
  rw [hSum4_def, euclidPartial_finsetSum (E := E) l Finset.univ
    (fun P _ => DifferentiableAt.fun_sum (fun Q _ =>
      DifferentiableAt.fun_sum (fun k _ =>
        DifferentiableAt.fun_sum (fun p _ => hleaf_diff P Q k p))))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [euclidPartial_finsetSum (E := E) l Finset.univ
    (fun Q _ => DifferentiableAt.fun_sum (fun k _ =>
      DifferentiableAt.fun_sum (fun p _ => hleaf_diff P Q k p)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  rw [euclidPartial_finsetSum (E := E) l Finset.univ
    (fun k _ => DifferentiableAt.fun_sum (fun p _ => hleaf_diff P Q k p))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [euclidPartial_finsetSum (E := E) l Finset.univ
    (fun p _ => hleaf_diff P Q k p)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  exact Elliptic.TensorRegularity.DirichletForm.euclidPartial_mul (E := E) l
    (differentiableAt_of_contDiffOn_chartTarget (I := I) (M := M) α
      (weightedGradFactor_contDiffOn (I := I) (M := M) g r s α P₀ l P Q k p) hy)
    (differentiableAt_tensorChartComponent (I := I) (M := M) g r s wₙ α
      p.1 p.2 y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_weightedGradFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (l : Fin (Module.finrank ℝ E))
    (P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E))
    (p : Tensor.Components.TensorCompIdx (E := E) r s) :
    ContDiffOn ℝ ∞
      (euclidPartial (E := E) l
        (weightedGradFactor (I := I) (M := M) g r s α P₀ l P Q k p))
      (chartTargetEuclid (I := I) (M := M) α) :=
  Elliptic.TensorRegularity.WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α l
    (weightedGradFactor_contDiffOn (I := I) (M := M) g r s α P₀ l P Q k p)

def valuePartialFactor
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
        chartInvGramEuclid (I := I) g α k l y *
      Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma valuePartialFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (valuePartialFactor (I := I) (M := M) g r s α P₀ P Q k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  ((Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul
      (chartInvGramEuclid_contDiffOn (I := I) g α k l)).mul
    (Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff_contDiffOn (I := I) (M := M) g r s α P₀ l Q)

def valueComponentFactor
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k l : Fin (Module.finrank ℝ E))
    (p : Tensor.Components.TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y =>
    Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          chartInvGramEuclid (I := I) g α k l y *
        (euclidPartial (E := E) l
              (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
            Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y) *
      Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α k P.1 p.1 P.2 p.2 y

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma valueComponentFactor_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ P Q : Tensor.Components.TensorCompIdx (E := E) r s)
    (k l : Fin (Module.finrank ℝ E))
    (p : Tensor.Components.TensorCompIdx (E := E) r s) :
    ContDiffOn ℝ ∞ (valueComponentFactor (I := I) (M := M) g r s α P₀ P Q k l p)
      (chartTargetEuclid (I := I) (M := M) α) :=
  (((Elliptic.TensorRegularity.CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul
        (chartInvGramEuclid_contDiffOn (I := I) g α k l)).mul
      ((Elliptic.TensorRegularity.WeakSolution.euclidPartial_contDiffOn_target (I := I) (M := M) α l
          (Elliptic.TensorRegularity.DirichletForm.gramInvEntry_contDiffOn (I := I) (M := M) g r s α Q P₀)).add
        (Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff_contDiffOn (I := I) (M := M)
          g r s α P₀ l Q))).mul
    (Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M) g r s α k P.1 p.1 P.2 p.2)

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma covLowerOrderRotationValueCoeff_pouSmul_eqOn_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s) (S : SmoothCcTensor g r s)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Elliptic.TensorRegularity.WeakSolution.covLowerOrderRotationValueCoeff (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α S) α P₀ y =
      (∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
          ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                valuePartialFactor (I := I) (M := M) g r s α P₀ P Q k l y *
                  euclidPartial (E := E) k
                    (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
                      S α P.1 P.2) y)
        + ∑ P : Tensor.Components.TensorCompIdx (E := E) r s,
            ∑ Q : Tensor.Components.TensorCompIdx (E := E) r s,
              ∑ k : Fin (Module.finrank ℝ E),
                ∑ l : Fin (Module.finrank ℝ E),
                  ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                    valueComponentFactor (I := I) (M := M)
                        g r s α P₀ P Q k l p y *
                      Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
                        S α p.1 p.2 y := by
  classical
  set wₙ : SmoothCcTensor g r s := S with hwₙ_def
  rw [Elliptic.TensorRegularity.WeakSolution.covLowerOrderRotationValueCoeff_def]
  have hbody : ∀ P Q : Tensor.Components.TensorCompIdx (E := E) r s,
      ∀ k l : Fin (Module.finrank ℝ E),
      chartInvGramEuclid (I := I) g α k l y *
          (euclidPartial (E := E) k
                (Integration.Measure.Chart.chartPushedRaw I α
                  (Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                    g r s (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α wₙ) α P.1 P.2)) y *
              Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y
            + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
                  (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α wₙ) α k P.1 P.2 y *
                euclidPartial (E := E) l
                  (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y
            + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
                  (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α wₙ) α k P.1 P.2 y *
                Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y) =
        chartInvGramEuclid (I := I) g α k l y *
            Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y *
            euclidPartial (E := E) k
              (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α P.1 P.2) y
          + ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
              chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) l
                      (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
                    Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                      g r s α P₀ l Q y) *
                  Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M)
                    g r s α k P.1 p.1 P.2 p.2 y *
                Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α p.1 p.2 y := by
    intro P Q k l
    rw [show euclidPartial (E := E) k
            (Integration.Measure.Chart.chartPushedRaw I α
              (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
                (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s α wₙ) α P.1 P.2)) y =
          euclidPartial (E := E) k
            (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α P.1 P.2) y from
        congrArg (fun u : EuclN → ℝ => euclidPartial (E := E) k u y)
          (chartPushedRaw_tensorChartComponentRaw_pouSmul_eq (I := I) (M := M)
            g r s α wₙ P.1 P.2)]
    rw [covDerivLowerOrderTerm_pouSmul_eqOn_coeffFactors (I := I) (M := M) g r s α wₙ
      k P.1 P.2 hy]
    rw [show (∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
              chartInvGramEuclid (I := I) g α k l y *
                  (euclidPartial (E := E) l
                      (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
                    Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                      g r s α P₀ l Q y) *
                  Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M)
                    g r s α k P.1 p.1 P.2 p.2 y *
                Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α p.1 p.2 y) =
          chartInvGramEuclid (I := I) g α k l y *
              ((∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M)
                      g r s α k P.1 p.1 P.2 p.2 y *
                    Tensor.Components.tensorChartComponent (I := I) (M := M)
                      g r s wₙ α p.1 p.2 y) *
                euclidPartial (E := E) l
                  (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y) +
            chartInvGramEuclid (I := I) g α k l y *
              ((∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M)
                      g r s α k P.1 p.1 P.2 p.2 y *
                    Tensor.Components.tensorChartComponent (I := I) (M := M)
                      g r s wₙ α p.1 p.2 y) *
                Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                  g r s α P₀ l Q y) from by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun p _ => ?_); ring]
    ring
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun Q _ => by
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
      (fun l _ => hbody P Q k l))]))]
  have hsplit : ∀ P Q : Tensor.Components.TensorCompIdx (E := E) r s,
      Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            (chartInvGramEuclid (I := I) g α k l y *
                  Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                    g r s α P₀ l Q y *
                  euclidPartial (E := E) k
                    (Tensor.Components.tensorChartComponent (I := I) (M := M)
                      g r s wₙ α P.1 P.2) y
              + ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  chartInvGramEuclid (I := I) g α k l y *
                      (euclidPartial (E := E) l
                          (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y +
                        Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                          g r s α P₀ l Q y) *
                      Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M)
                        g r s α k P.1 p.1 P.2 p.2 y *
                    Tensor.Components.tensorChartComponent (I := I) (M := M)
                      g r s wₙ α p.1 p.2 y)) =
        (∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            valuePartialFactor (I := I) (M := M) g r s α P₀ P Q k l y *
              euclidPartial (E := E) k
                (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s wₙ α P.1 P.2) y)
          + ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
              ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                valueComponentFactor (I := I) (M := M) g r s α P₀ P Q k l p y *
                  Tensor.Components.tensorChartComponent (I := I) (M := M)
                    g r s wₙ α p.1 p.2 y := by
    intro P Q
    rw [Finset.mul_sum]
    rw [show (∑ k : Fin (Module.finrank ℝ E),
              Elliptic.TensorRegularity.CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
                ∑ l : Fin (Module.finrank ℝ E),
                  (chartInvGramEuclid (I := I) g α k l y *
                        Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                          g r s α P₀ l Q y *
                        euclidPartial (E := E) k
                          (Tensor.Components.tensorChartComponent (I := I) (M := M)
                            g r s wₙ α P.1 P.2) y
                    + ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                        chartInvGramEuclid (I := I) g α k l y *
                            (euclidPartial (E := E) l
                                (Elliptic.TensorRegularity.DirichletForm.gramInvEntry (I := I) (M := M)
                                  g r s α Q P₀) y +
                              Elliptic.TensorRegularity.WeakSolution.lowerOrderRotationCoeff (I := I) (M := M)
                                g r s α P₀ l Q y) *
                            Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M)
                              g r s α k P.1 p.1 P.2 p.2 y *
                          Tensor.Components.tensorChartComponent (I := I) (M := M)
                            g r s wₙ α p.1 p.2 y)) =
          ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            (valuePartialFactor (I := I) (M := M) g r s α P₀ P Q k l y *
                euclidPartial (E := E) k
                  (Tensor.Components.tensorChartComponent (I := I) (M := M)
                    g r s wₙ α P.1 P.2) y
              + ∑ p : Tensor.Components.TensorCompIdx (E := E) r s,
                  valueComponentFactor (I := I) (M := M)
                      g r s α P₀ P Q k l p y *
                    Tensor.Components.tensorChartComponent (I := I) (M := M)
                      g r s wₙ α p.1 p.2 y) from by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [mul_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [valuePartialFactor]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [valueComponentFactor]; ring]
    rw [Finset.sum_congr rfl (fun k _ =>
        Finset.sum_add_distrib
          (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))),
      Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl
    (fun Q _ => hsplit P Q))]
  rw [Finset.sum_congr rfl (fun P _ =>
      Finset.sum_add_distrib (s := (Finset.univ : Finset (Tensor.Components.TensorCompIdx (E := E) r s)))),
    Finset.sum_add_distrib]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder

end

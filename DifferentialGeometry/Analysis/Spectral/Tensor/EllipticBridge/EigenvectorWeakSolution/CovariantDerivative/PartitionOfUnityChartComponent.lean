module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.WeakPartials
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.ChartIdentity
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.ChristoffelLimit
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartWeakIdentity
public import DifferentialGeometry.Geometry.Connection.WeakCovariantDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergence
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Geometry.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

abbrev EuclN (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EigenvectorWeakSolution.CovariantDerivative.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx y =
      Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y *
        Integration.Measure.Chart.chartPushedRaw I α
          (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) y := by
  classical
  rw [Tensor.tensorChartComponent_def (I := I) (M := M) g r s S α Idx Jdx]
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
        (Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx) hy,
    Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) hy,
    Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α
      (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem tensorChartComponent_eventuallyEq_chartPushedRaw_pou_mul_chartPushedRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EigenvectorWeakSolution.CovariantDerivative.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx =ᶠ[nhds y]
      (fun z : EigenvectorWeakSolution.CovariantDerivative.EuclN E =>
        Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z *
          Integration.Measure.Chart.chartPushedRaw I α
            (Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
              g r s S α Idx Jdx) z) := by
  classical
  refine Filter.eventually_of_mem
    ((chartTargetEuclid_isOpen (I := I) (M := M) α).mem_nhds hy) ?_
  intro z hz
  exact tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (I := I) (M := M) g r s S α Idx Jdx hz

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem chartPushedRaw_chartAtlasPOU_contDiffOn (α : M) :
    ContDiffOn ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hPOU_global : ContMDiff I 𝓘(ℝ, ℝ) ∞
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff
  have hPOU_source : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
      ((chartAt H α).source) :=
    hPOU_global.contMDiffOn
  exact Elliptic.TensorRegularity.DirichletForm.chartPushedRaw_bump_contDiffOn (I := I) (M := M) α hPOU_source

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem differentiableAt_chartPushedRaw_chartAtlasPOU
    (α : M) {y : EigenvectorWeakSolution.CovariantDerivative.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentiableAt ℝ
      (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y := by
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcontDiffAt : ContDiffAt ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y :=
    (chartPushedRaw_chartAtlasPOU_contDiffOn (I := I) (M := M) α y hy).contDiffAt
      (hopen.mem_nhds hy)
  exact hcontDiffAt.differentiableAt (by decide)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem differentiableAt_chartPushedRaw_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EigenvectorWeakSolution.CovariantDerivative.EuclN E} (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    DifferentiableAt ℝ
      (Integration.Measure.Chart.chartPushedRaw I α
        (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y := by
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  have hcontDiffAt : ContDiffAt ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I α
        (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx)) y :=
    (Elliptic.TensorRegularity.WeakSolution.chartPushedRaw_tensorChartComponentRaw_contDiffOn (I := I) (M := M)
      g r s S α Idx Jdx y hy).contDiffAt (hopen.mem_nhds hy)
  exact hcontDiffAt.differentiableAt (by decide)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem chartPushedRaw_pou_mul_euclidPartial_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E)) {y : EigenvectorWeakSolution.CovariantDerivative.EuclN E}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y
        * euclidPartial (E := E) k
            (Integration.Measure.Chart.chartPushedRaw I α
              (Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                g r s S α Idx Jdx)) y =
      euclidPartial (E := E) k
          (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) y
        - euclidPartial (E := E) k
              (Integration.Measure.Chart.chartPushedRaw I α
                ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y
            * Integration.Measure.Chart.chartPushedRaw I α
                (Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                  g r s S α Idx Jdx) y := by
  classical
  set P : EigenvectorWeakSolution.CovariantDerivative.EuclN E → ℝ :=
    Integration.Measure.Chart.chartPushedRaw I α ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) with hP_def
  set R : EigenvectorWeakSolution.CovariantDerivative.EuclN E → ℝ :=
    Integration.Measure.Chart.chartPushedRaw I α
      (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx) with hR_def
  have h_component_deriv :
      euclidPartial (E := E) k
          (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α Idx Jdx) y =
        euclidPartial (E := E) k (fun z : EigenvectorWeakSolution.CovariantDerivative.EuclN E => P z * R z) y := by
    rw [euclidPartial_def, euclidPartial_def]
    congr 1
    exact Filter.EventuallyEq.fderiv_eq
      (tensorChartComponent_eventuallyEq_chartPushedRaw_pou_mul_chartPushedRaw
        (I := I) (M := M) g r s S α Idx Jdx hy)
  have hP_diff : DifferentiableAt ℝ P y :=
    differentiableAt_chartPushedRaw_chartAtlasPOU (I := I) (M := M) α hy
  have hR_diff : DifferentiableAt ℝ R y :=
    differentiableAt_chartPushedRaw_tensorChartComponentRaw
      (I := I) (M := M) g r s S α Idx Jdx hy
  have h_leibniz :
      euclidPartial (E := E) k (fun z : EigenvectorWeakSolution.CovariantDerivative.EuclN E => P z * R z) y =
        euclidPartial (E := E) k P y * R y +
          P y * euclidPartial (E := E) k R y :=
    Elliptic.TensorRegularity.DirichletForm.euclidPartial_mul (E := E) k hP_diff hR_diff
  rw [h_component_deriv, h_leibniz]
  ring




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative

end
end

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private lemma contDiffOn_euclidPartial_chartPushedRaw_chartAtlasPOU
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))
      (chartTargetEuclid (I := I) (M := M) β) := by
  classical
  have hopen : IsOpen (chartTargetEuclid (I := I) (M := M) β) :=
    chartTargetEuclid_isOpen (I := I) (M := M) β
  have hbase : ContDiffOn ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))
      (chartTargetEuclid (I := I) (M := M) β) :=
    chartPushedRaw_chartAtlasPOU_contDiffOn (I := I) (M := M) β
  intro y hy
  have hcontDiffAt : ContDiffAt ℝ ∞
      (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y :=
    (hbase y hy).contDiffAt (hopen.mem_nhds hy)
  have hfderiv : ContDiffAt ℝ ∞
      (fderiv ℝ (Integration.Measure.Chart.chartPushedRaw I β
        ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ))) y :=
    hcontDiffAt.fderiv_right (m := ∞) le_rfl
  have heval : ContDiffAt ℝ ∞
      (fun z : EuclN => fderiv ℝ (Integration.Measure.Chart.chartPushedRaw I β
          ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z
        (EuclideanSpace.single k 1)) y := by
    have h := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single k 1)).contDiff.comp_contDiffAt y hfderiv
    change ContDiffAt ℝ ∞
      (fun z : EuclN => fderiv ℝ (Integration.Measure.Chart.chartPushedRaw I β
        ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) z
          (EuclideanSpace.single k 1)) y at h
    exact h
  refine (heval.contDiffWithinAt).congr ?_ ?_
  · intro z _; rw [euclidPartial_def]
  · rw [euclidPartial_def]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_euclidPartial_chartPushedRaw_chartAtlasPOU
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ chartPouKernel (I := I) (M := M) β,
      ‖euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β
          ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y‖ ≤ C :=
  exists_bound_on_chartPouKernel (I := I) (M := M) β
    (contDiffOn_euclidPartial_chartPushedRaw_chartAtlasPOU (I := I) (M := M) β k)

private def crossMultiplier
    (β : M) (k : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  Set.indicator (chartPouKernel (I := I) (M := M) β)
    (euclidPartial (E := E) k
      (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma crossMultiplier_eq
    (β : M) (k : Fin (Module.finrank ℝ E)) (y : EuclN) :
    crossMultiplier (I := I) (M := M) β k y =
      euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y := by
  classical
  unfold crossMultiplier
  by_cases hy : y ∈ chartPouKernel (I := I) (M := M) β
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]
    exact (EigenvectorWeakSolution.Cross.euclidPartial_chartPushedRaw_pou_eq_zero_off_chartPouKernel
      (I := I) (M := M) β k hy).symm

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma exists_bound_crossMultiplier
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : EuclN,
      ‖crossMultiplier (I := I) (M := M) β k y‖ ≤ C := by
  classical
  obtain ⟨C, hC0, hC⟩ :=
    exists_bound_euclidPartial_chartPushedRaw_chartAtlasPOU (I := I) (M := M) β k
  refine ⟨C, hC0, fun y => ?_⟩
  unfold crossMultiplier
  by_cases hy : y ∈ chartPouKernel (I := I) (M := M) β
  · rw [Set.indicator_of_mem hy]; exact hC y hy
  · rw [Set.indicator_of_notMem hy, norm_zero]; exact hC0

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma aestronglyMeasurable_crossMultiplier
    (β : M) (k : Fin (Module.finrank ℝ E)) :
    AEStronglyMeasurable (crossMultiplier (I := I) (M := M) β k)
      (chartLebesgueMeasure (I := I) (M := M) β) :=
  aestronglyMeasurable_indicator_mul (I := I) (M := M) β
    (contDiffOn_euclidPartial_chartPushedRaw_chartAtlasPOU (I := I) (M := M) β k)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma crossMultiplier_mul_chartPushedRaw_eq_cutoffComponent
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (β : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (k : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      Integration.Measure.Chart.chartPushedRaw I β
        (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S β Idx Jdx) y =
    euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      cutoffComponentEuclid (I := I) (M := M) g r s S β Idx Jdx y := by
  classical
  set b : M := (extChartAt I β).symm ((toEuclidean (E := E)).symm y) with hb_def
  by_cases hker : y ∈ chartPouKernel (I := I) (M := M) β
  · have hb_support : b ∈ tsupport
        (fun x : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := by
      obtain ⟨e, ⟨z, hz_support, hz_eq⟩, he_eq⟩ := hker
      have hz_source : z ∈ (extChartAt I β).source := by
        rw [extChartAt_source]
        exact (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate
          I M) β hz_support
      have hb_z : b = z := by
        rw [hb_def, ← he_eq, toEuclidean.symm_apply_apply, ← hz_eq,
          (extChartAt I β).left_inv hz_source]
      rw [hb_z]; exact hz_support
    have hcut_one :
        ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) : M → ℝ) b = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) β hb_support
    have hcomp_eq :
        Integration.Measure.Chart.chartPushedRaw I β
            (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S β Idx Jdx) y =
          cutoffComponentEuclid (I := I) (M := M) g r s S β Idx Jdx y := by
      rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy,
        cutoffComponentEuclid_apply_of_mem (I := I) (M := M) g r s S β Idx Jdx hy]
      unfold cutoffComponentScalar
      rw [← hb_def, hcut_one, one_mul]
    rw [hcomp_eq]
  · rw [EigenvectorWeakSolution.Cross.euclidPartial_chartPushedRaw_pou_eq_zero_off_chartPouKernel
      (I := I) (M := M) β k hker, zero_mul, zero_mul]

omit [CompactSpace M] in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_covDerivLowerOrderTerm_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (β : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) (M := M) β) :
    Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) y *
        Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s S β m Idx Jdx y =
      Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s β S) β m Idx Jdx y := by
  classical
  rw [Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm_def, Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm_def,
    Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β _ hy, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [EigenvectorWeakSolution.Component.tensorChartComponentRaw_smul_pou (I := I) (M := M) g r s β S p.1 p.2]
  ring

open DifferentialGeometry.Analysis.Spectral in
noncomputable def covGradPouLeibnizCrossLimit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) β P₀ :
        EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem covGradPouLeibnizCrossLimit_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    MemLp (covGradPouLeibnizCrossLimit (I := I) (M := M)
        g r s i β P₀ k) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_crossMultiplier (I := I) (M := M) β k
  refine (memLp_bdd_mul (I := I) (M := M) β hC0 hC
    (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
    (Lp.memLp (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i) β P₀))).ae_eq ?_
  refine Filter.Eventually.of_forall (fun y => ?_)
  change crossMultiplier (I := I) (M := M) β k y *
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) β P₀ :
        EuclN → ℝ) y =
    covGradPouLeibnizCrossLimit (I := I) (M := M) g r s i β P₀ k y
  unfold covGradPouLeibnizCrossLimit
  rw [crossMultiplier_eq (I := I) (M := M) β k y]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma cutoffComponent_smoothApprox_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s) :
    Filter.Tendsto
      (fun n => tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) : Integration.L2.Hilbert.TensorL2 r s g) β P₀)
      atTop
      (𝓝 (i.fst.val •
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) β P₀)) := by
  classical
  have h_l2 :=
    ((Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s).continuous.tendsto _).comp
      (ChartPartial.eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h_clm :=
    ((tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s β P₀).continuous.tendsto
      _).comp h_l2
  have h_term : ∀ n : ℕ,
      tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s β P₀
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (Variational.H1Compl.smoothToTensorH1Compl (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n))) =
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) : Integration.L2.Hilbert.TensorL2 r s g) β P₀ := by
    intro n
    rw [Variational.TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe (I := I) (M := M)
      g r s (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n),
      tensorL2ChartComponentCutoffCLM_apply]
  have h_lim :
      tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s β P₀
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i)) =
        i.fst.val •
          tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β P₀ := by
    have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
    have h_shadow :
        Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i) =
          i.fst.val •
            Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i := by
      have h_eq :=
        ChartPartial.eigenvector_eq_resolvent_smul (I := I) (M := M) g r s i
      rw [h_eq, smul_smul, mul_inv_cancel₀ hμ_ne, one_smul]
    rw [h_shadow, map_smul, tensorL2ChartComponentCutoffCLM_apply]
  simp only [Function.comp_def] at h_clm
  rw [h_lim] at h_clm
  exact h_clm.congr (fun n => h_term n)

def crossTermApprox
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) : EuclN → ℝ :=
  fun y =>
    euclidPartial (E := E) k
        (Integration.Measure.Chart.chartPushedRaw I β ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ)) y *
      Integration.Measure.Chart.chartPushedRaw I β
        (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor β P₀.1 P₀.2) y

private def crossTermCutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) : EuclN → ℝ :=
  fun y =>
    crossMultiplier (I := I) (M := M) β k y *
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor) : Integration.L2.Hilbert.TensorL2 r s g) β P₀ :
        EuclN → ℝ) y

omit [CompleteSpace E] in
private lemma crossTermCutoff_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    MemLp (crossTermCutoff (I := I) (M := M) g r s i β P₀ k n) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_crossMultiplier (I := I) (M := M) β k
  exact memLp_bdd_mul (I := I) (M := M) β hC0 hC
    (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
    (Lp.memLp (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
      (((ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor) : Integration.L2.Hilbert.TensorL2 r s g) β P₀))

omit [CompleteSpace E] in
private lemma crossTermApprox_ae_eq_crossTermCutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    crossTermApprox (I := I) (M := M) g r s i β P₀ k n
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      crossTermCutoff (I := I) (M := M) g r s i β P₀ k n := by
  classical
  have h_coeFn :=
    tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn (I := I) (M := M)
      g r s (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor β P₀
  have h_mem : ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) β),
      y ∈ chartTargetEuclid (I := I) (M := M) β := by
    rw [chartLebesgueMeasure]
    exact ae_restrict_mem (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) β)
  filter_upwards [h_coeFn, h_mem] with y hy_coe hy
  unfold crossTermApprox crossTermCutoff
  rw [crossMultiplier_mul_chartPushedRaw_eq_cutoffComponent
    (I := I) (M := M) g r s
    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    β P₀.1 P₀.2 k hy, crossMultiplier_eq (I := I) (M := M) β k y, hy_coe]

omit [CompleteSpace E] in
lemma crossTermApprox_memLp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) (n : ℕ) :
    MemLp (crossTermApprox (I := I) (M := M) g r s i β P₀ k n) 2
      (chartLebesgueMeasure (I := I) (M := M) β) :=
  (crossTermCutoff_memLp (I := I) (M := M) g r s i β P₀ k n).ae_eq
    (crossTermApprox_ae_eq_crossTermCutoff (I := I) (M := M)
      g r s i β P₀ k n).symm

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem covGradPouLeibnizCrossLimit_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (P₀ : Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        ((crossTermApprox_memLp (I := I) (M := M)
          g r s i β P₀ k n).toLp
          (crossTermApprox (I := I) (M := M)
            g r s i β P₀ k n) :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)))
      atTop
      (𝓝 ((covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β P₀ k).toLp
        (covGradPouLeibnizCrossLimit (I := I) (M := M)
          g r s i β P₀ k))) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_bound_crossMultiplier (I := I) (M := M) β k
  have h_smul :=
    (tendsto_bdd_mul (I := I) (M := M) β hC0 hC
      (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
      (cutoffComponent_smoothApprox_tendsto (I := I) (M := M)
        g r s i β P₀)).const_smul (i.fst.val)⁻¹
  have h_lim :
      (i.fst.val)⁻¹ •
          (memLp_bdd_mul (I := I) (M := M) β hC0 hC
            (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
            (Lp.memLp (i.fst.val •
              tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) β P₀))).toLp
            (fun y => crossMultiplier (I := I) (M := M) β k y *
              ((i.fst.val •
                tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                  (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i) β P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y) =
        (covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
          g r s i β P₀ k).toLp
          (covGradPouLeibnizCrossLimit (I := I) (M := M)
            g r s i β P₀ k) := by
    apply Lp.ext
    refine (Lp.coeFn_smul (i.fst.val)⁻¹ _).trans ?_
    refine Filter.EventuallyEq.trans ?_
      (MemLp.coeFn_toLp (covGradPouLeibnizCrossLimit_memLp
        (I := I) (M := M) g r s i β P₀ k)).symm
    filter_upwards [MemLp.coeFn_toLp (memLp_bdd_mul (I := I) (M := M) β hC0 hC
      (aestronglyMeasurable_crossMultiplier (I := I) (M := M) β k)
      (Lp.memLp (i.fst.val •
        tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) β P₀))),
      Lp.coeFn_smul (i.fst.val)
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) β P₀)] with y hy_toLp hy_smul
    rw [Pi.smul_apply, hy_toLp, crossMultiplier_eq (I := I) (M := M) β k y,
      hy_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    unfold covGradPouLeibnizCrossLimit
    have hμ_ne : i.fst.val ≠ 0 := i.fst.val_ne_zero
    field_simp
  rw [h_lim] at h_smul
  refine h_smul.congr' (Filter.Eventually.of_forall (fun n => ?_))
  congr 1
  exact (MemLp.toLp_congr _ _
    (crossTermApprox_ae_eq_crossTermCutoff (I := I) (M := M)
      g r s i β P₀ k n)).symm

omit [CompleteSpace E] in
private lemma covGrad_chartComponent_ae_decompose
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : Tensor.Components.TensorCompIdx (E := E) r (s + 1)) (n : ℕ) :
    Tensor.Components.tensorChartComponent (I := I) (M := M) g r (s + 1)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β Q'.1 Q'.2
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      fun y =>
        euclidPartial (E := E) (Q'.2 0)
            (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor β Q'.1
              (Matrix.vecTail Q'.2)) y
          - crossTermApprox (I := I) (M := M) g r s i β
              (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n y
          + Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
              (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s β
                (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor) β (Q'.2 0) Q'.1
              (Matrix.vecTail Q'.2) y := by
  classical
  rw [chartLebesgueMeasure]
  refine (ae_restrict_iff'
    (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) β)).mpr ?_
  refine Filter.Eventually.of_forall (fun y hy => ?_)
  set S : SmoothCcTensor g r s :=
    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n).toCcTensor
    with hS_def
  rw [tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
    (I := I) (M := M) g r (s + 1) (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S) β
    Q'.1 Q'.2 hy]
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) β
      (Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r (s + 1)
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s S) β Q'.1 Q'.2) hy,
    tensorChartComponentRaw_covGrad (I := I) (M := M) g r s S β
      Q'.1 Q'.2 hy, mul_add]
  rw [chartPushedRaw_pou_mul_euclidPartial_eq (I := I) (M := M) g r s S β
    Q'.1 (Matrix.vecTail Q'.2) (Q'.2 0) hy]
  rw [chartPushedRaw_pou_mul_covDerivLowerOrderTerm_eq (I := I) (M := M)
    g r s S β (Q'.2 0) Q'.1 (Matrix.vecTail Q'.2) hy]
  simp only [crossTermApprox]
  ring

omit [CompleteSpace E] in
private lemma principalTerm_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : Tensor.Components.TensorCompIdx (E := E) r (s + 1))
    (hf : ∀ n : ℕ, MemLp
      (euclidPartial (E := E) (Q'.2 0)
        (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor β Q'.1
          (Matrix.vecTail Q'.2))) 2
      (chartLebesgueMeasure (I := I) (M := M) β)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ • (hf n).toLp _)
      atTop
      (𝓝 (ChartPartial.eigenvectorChartPartialLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))) := by
  classical
  refine (ChartPartial.eigenvectorChartPartialLp_tendsto (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).congr'
    (Filter.Eventually.of_forall (fun n => ?_))
  rw [ChartPartial.eigenvectorChartPartialLp_approx_eq (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n]
  congr 1
  exact MemLp.toLp_congr _ _
    (chosenWeakPartialOrZero_tensorChartComponent_ae_eq (I := I) (M := M)
      g r s (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
        g r s i n).toCcTensor β Q'.1 (Matrix.vecTail Q'.2)
      (Q'.2 0))

omit [CompleteSpace E] in
private lemma christoffelTerm_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : Tensor.Components.TensorCompIdx (E := E) r (s + 1))
    (hf : ∀ n : ℕ, MemLp
      (Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s β
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β (Q'.2 0) Q'.1
        (Matrix.vecTail Q'.2)) 2
      (chartLebesgueMeasure (I := I) (M := M) β)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ • (hf n).toLp _)
      atTop
      (𝓝 ((covGradChristoffelLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
        (covGradChristoffelLimit (I := I) (M := M)
          g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))) := by
  classical
  refine (covGradChristoffel_tendsto (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).congr'
    (Filter.Eventually.of_forall (fun n => ?_))
  congr 1

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma covGrad_chartComponent_tendsto
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : Tensor.Components.TensorCompIdx (E := E) r (s + 1)) :
    Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ •
        Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor :
            SmoothCcTensor g r (s + 1)) : Integration.L2.Hilbert.TensorL2 r (s + 1) g) β Q')
      atTop
      (𝓝 ((i.fst.val)⁻¹ •
        Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M)
              g r s i)) β Q')) := by
  classical
  have h1 :=
    ((Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s).continuous.tendsto _).comp
      (ChartPartial.eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
  have h2 :=
    ((Integration.L2.Tensor.tensorL2ChartComponentCLM (I := I) (M := M) g r (s + 1) β Q').continuous.tendsto
      _).comp h1
  have h_smul := h2.const_smul (i.fst.val)⁻¹
  simp only [Function.comp_def] at h_smul
  refine h_smul.congr (fun n => ?_)
  rw [Integration.L2.Tensor.tensorL2ChartComponentCLM_apply,
    Integration.L2.tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe (I := I) (M := M)
      g r s (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n)]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorCovGrad_pou_chartComponent_ae_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q' : Tensor.Components.TensorCompIdx (E := E) r (s + 1)) :
    (((i.fst.val)⁻¹ •
        Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
          (Integration.L2.tensorCovGradL2Compl (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M)
              g r s i)) β Q' :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
      (fun y =>
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M) g r s i β
            (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) y
          - covGradPouLeibnizCrossLimit (I := I) (M := M) g r s i β
              (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) y
          + covGradChristoffelLimit (I := I) (M := M) g r s i β
              (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) y) := by
  classical
  have hf1 : ∀ n : ℕ, MemLp
      (euclidPartial (E := E) (Q'.2 0)
        (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor β Q'.1
          (Matrix.vecTail Q'.2))) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    (ChartPartial.chosenWeakPartialOrZero_tensorChartComponent_memLp (I := I) (M := M) g r s
      (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
      β Q'.1 (Matrix.vecTail Q'.2) (Q'.2 0)).ae_eq
      (chosenWeakPartialOrZero_tensorChartComponent_ae_eq (I := I) (M := M)
        g r s (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
          g r s i n).toCcTensor β Q'.1 (Matrix.vecTail Q'.2)
        (Q'.2 0))
  have hf2 : ∀ n : ℕ, MemLp
      (crossTermApprox (I := I) (M := M) g r s i β
        (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    crossTermApprox_memLp (I := I) (M := M) g r s i β
      (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n
  have hf3 : ∀ n : ℕ, MemLp
      (Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
        (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s β
          (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
            g r s i n).toCcTensor) β (Q'.2 0) Q'.1
        (Matrix.vecTail Q'.2)) 2
      (chartLebesgueMeasure (I := I) (M := M) β) := fun n =>
    covDerivLowerOrderTerm_pouSmul_memLp (I := I) (M := M) g r s i β
      (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n
  have h_term : ∀ n : ℕ,
      (i.fst.val)⁻¹ •
          Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor :
              SmoothCcTensor g r (s + 1)) : Integration.L2.Hilbert.TensorL2 r (s + 1) g) β Q' =
        ((i.fst.val)⁻¹ • (hf1 n).toLp _ -
            (i.fst.val)⁻¹ • (hf2 n).toLp _) +
          (i.fst.val)⁻¹ • (hf3 n).toLp _ := by
    intro n
    apply Lp.ext
    have h_decomp := covGrad_chartComponent_ae_decompose (I := I) (M := M)
      g r s i β Q' n
    have h_lhs :
        (((i.fst.val)⁻¹ •
            Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
              ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
                (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor :
                SmoothCcTensor g r (s + 1)) : Integration.L2.Hilbert.TensorL2 r (s + 1) g) β Q' :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
          =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
          fun y => (i.fst.val)⁻¹ •
            Tensor.Components.tensorChartComponent (I := I) (M := M) g r (s + 1)
              (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
                (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                  g r s i n).toCcTensor) β Q'.1 Q'.2 y := by
      filter_upwards [Lp.coeFn_smul (i.fst.val)⁻¹
          (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r (s + 1)
            ((DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
              (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                g r s i n).toCcTensor :
              SmoothCcTensor g r (s + 1)) : Integration.L2.Hilbert.TensorL2 r (s + 1) g) β Q'),
        Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_coeFn (I := I) (M := M)
          g r (s + 1) (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad (I := I) (M := M) g r s
            (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
              g r s i n).toCcTensor) β Q'] with y hy_smul hy_comp
      rw [hy_smul, Pi.smul_apply, hy_comp]
    have h_rhs :
        ((((i.fst.val)⁻¹ • (hf1 n).toLp _ -
              (i.fst.val)⁻¹ • (hf2 n).toLp _) +
            (i.fst.val)⁻¹ • (hf3 n).toLp _ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ)
          =ᵐ[chartLebesgueMeasure (I := I) (M := M) β]
          fun y => (i.fst.val)⁻¹ •
            ((euclidPartial (E := E) (Q'.2 0)
                  (Tensor.Components.tensorChartComponent (I := I) (M := M) g r s
                    (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                      g r s i n).toCcTensor β Q'.1
                    (Matrix.vecTail Q'.2)) y -
                crossTermApprox (I := I) (M := M) g r s i β
                  (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0) n y) +
              Elliptic.TensorRegularity.CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
                (EigenvectorWeakSolution.Component.pouSmul (I := I) (M := M) g r s β
                  (ChartPartial.eigenvectorSmoothApprox (I := I) (M := M)
                    g r s i n).toCcTensor) β (Q'.2 0) Q'.1
                (Matrix.vecTail Q'.2) y) := by
      filter_upwards [Lp.coeFn_add ((i.fst.val)⁻¹ • (hf1 n).toLp _ -
          (i.fst.val)⁻¹ • (hf2 n).toLp _) ((i.fst.val)⁻¹ • (hf3 n).toLp _),
        Lp.coeFn_sub ((i.fst.val)⁻¹ • (hf1 n).toLp _)
          ((i.fst.val)⁻¹ • (hf2 n).toLp _),
        Lp.coeFn_smul (i.fst.val)⁻¹ ((hf1 n).toLp _),
        Lp.coeFn_smul (i.fst.val)⁻¹ ((hf2 n).toLp _),
        Lp.coeFn_smul (i.fst.val)⁻¹ ((hf3 n).toLp _),
        MemLp.coeFn_toLp (hf1 n), MemLp.coeFn_toLp (hf2 n),
        MemLp.coeFn_toLp (hf3 n)]
        with y ha hs hm1 hm2 hm3 ht1 ht2 ht3
      rw [ha, Pi.add_apply, hs, Pi.sub_apply, hm1, hm2, hm3, Pi.smul_apply,
        Pi.smul_apply, Pi.smul_apply, ht1, ht2, ht3]
      simp only [smul_eq_mul]
      ring
    refine h_lhs.trans (Filter.EventuallyEq.trans ?_ h_rhs.symm)
    filter_upwards [h_decomp] with y hy_decomp
    rw [hy_decomp]
  have h_lim1 := principalTerm_tendsto (I := I) (M := M)
    g r s i β Q' hf1
  have h_lim2 := covGradPouLeibnizCrossLimit_tendsto (I := I) (M := M)
    g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)
  have h_lim3 := christoffelTerm_tendsto (I := I) (M := M)
    g r s i β Q' hf3
  have h_lim2' : Filter.Tendsto
      (fun n => (i.fst.val)⁻¹ • (hf2 n).toLp _) atTop
      (𝓝 ((covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
        (covGradPouLeibnizCrossLimit (I := I) (M := M)
          g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))) := by
    refine h_lim2.congr (fun n => ?_)
    congr 1
  have hmain :=
    DifferentialGeometry.Geometry.Connection.covariantDerivative_chartComponent_ae_eq
      (I := I) (M := M) g r s
      (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i) β Q'
      (fun n => ChartPartial.eigenvectorSmoothApprox (I := I) (M := M) g r s i n)
      (ChartPartial.eigenvectorSmoothApprox_tendsto (I := I) (M := M) g r s i)
      (i.fst.val)⁻¹
      (ChartPartial.eigenvectorChartPartialLp (I := I) (M := M) g r s i β
        (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))
      ((covGradPouLeibnizCrossLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
        (covGradPouLeibnizCrossLimit (I := I) (M := M)
          g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))
      ((covGradChristoffelLimit_memLp (I := I) (M := M)
        g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)).toLp
        (covGradChristoffelLimit (I := I) (M := M)
          g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)))
      (fun n => (i.fst.val)⁻¹ • (hf1 n).toLp _)
      (fun n => (i.fst.val)⁻¹ • (hf2 n).toLp _)
      (fun n => (i.fst.val)⁻¹ • (hf3 n).toLp _)
      h_lim1 h_lim2' h_lim3 h_term
  refine hmain.trans ?_
  filter_upwards [MemLp.coeFn_toLp (covGradPouLeibnizCrossLimit_memLp
      (I := I) (M := M) g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0)),
    MemLp.coeFn_toLp (covGradChristoffelLimit_memLp
      (I := I) (M := M) g r s i β (Q'.1, Matrix.vecTail Q'.2) (Q'.2 0))]
    with y hy_cross hy_christ
  rw [hy_cross, hy_christ]
  rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative

end

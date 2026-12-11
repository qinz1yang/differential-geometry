module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransitionTransport
public import DifferentialGeometry.Analysis.Integration.Lp.Operator
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.CStarAlgebra.Unitization
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.MeasureTheory.Group.Arithmetic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.PouComponentBound




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.Hilbert
open DifferentialGeometry.Analysis.Sobolev.Chart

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

def chartPushedPouWeight (α : M) : EuclN → ℝ :=
  Integration.Measure.Chart.chartPushedRaw I α (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedPouWeight_abs_le_one (α : M) (y : EuclN) :
    |chartPushedPouWeight (I := I) (M := M) α y| ≤ 1 := by
  classical
  unfold chartPushedPouWeight
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
    set x : M := (extChartAt I α).symm (toEuclidean.symm y) with hx_def
    have h_nn : 0 ≤ ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x :=
      (chartAtlasPOU I M).nonneg α x
    have h_le : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x ≤ 1 :=
      (chartAtlasPOU I M).le_one α x
    rw [abs_of_nonneg h_nn]
    exact h_le
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy, abs_zero]
    exact zero_le_one

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedPouWeight_norm_le_one (α : M) (y : EuclN) :
    ‖chartPushedPouWeight (I := I) (M := M) α y‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact chartPushedPouWeight_abs_le_one (I := I) (M := M) α y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma chartPushedPouWeight_measurable (α : M) :
    Measurable (chartPushedPouWeight (I := I) (M := M) α) := by
  classical
  unfold chartPushedPouWeight
  exact Integration.Measure.Chart.chartPushedRaw_measurable (I := I) (M := M) α
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯).contMDiff.continuous).measurable

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma chartPushedPouWeight_mul_memLp
    (α : M) {f : EuclN → ℝ}
    (hf : MemLp f 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    MemLp (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y) 2
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  have hmeas : AEStronglyMeasurable
      (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y)
      (chartLebesgueMeasure (I := I) (M := M) α) :=
    ((chartPushedPouWeight_measurable (I := I) (M := M) α).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hpt : ∀ y : EuclN,
      ‖chartPushedPouWeight (I := I) (M := M) α y * f y‖ ≤ ‖f y‖ := by
    intro y
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (chartPushedPouWeight_norm_le_one (I := I) (M := M) α y)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
  calc eLpNorm (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y) 2
        (chartLebesgueMeasure (I := I) (M := M) α)
      ≤ eLpNorm f 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
        eLpNorm_mono hmeas hpt
    _ < ⊤ := hf

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma eLpNorm_chartPushedPouWeight_mul_le
    (α : M) (f : EuclN → ℝ) :
    eLpNorm (fun y => chartPushedPouWeight (I := I) (M := M) α y * f y) 2
        (chartLebesgueMeasure (I := I) (M := M) α) ≤
      eLpNorm f 2 (chartLebesgueMeasure (I := I) (M := M) α) := by
  classical
  have hpt : ∀ y : EuclN,
      ‖chartPushedPouWeight (I := I) (M := M) α y * f y‖ ≤ ‖f y‖ := by
    intro y
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right
      (chartPushedPouWeight_norm_le_one (I := I) (M := M) α y)
      (norm_nonneg _)).trans ?_
    rw [one_mul]
  by_cases hf : AEStronglyMeasurable f
    (chartLebesgueMeasure (I := I) (M := M) α)
  · exact eLpNorm_mono
      (((chartPushedPouWeight_measurable (I := I) (M := M) α).aestronglyMeasurable).mul hf) hpt
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

def boundedPouMulLp
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  (chartPushedPouWeight_mul_memLp (I := I) (M := M) α (Lp.memLp f)).toLp
    (fun y => chartPushedPouWeight (I := I) (M := M) α y *
      (f : EuclN → ℝ) y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLp_coeFn
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    ((boundedPouMulLp (I := I) (M := M) α f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      fun y => chartPushedPouWeight (I := I) (M := M) α y *
        (f : EuclN → ℝ) y := by
  unfold boundedPouMulLp
  exact MemLp.coeFn_toLp _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLp_add
    (α : M) (f₁ f₂ : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLp (I := I) (M := M) α (f₁ + f₂) =
      boundedPouMulLp (I := I) (M := M) α f₁ +
        boundedPouMulLp (I := I) (M := M) α f₂ := by
  classical
  apply Lp.ext
  refine (boundedPouMulLp_coeFn (I := I) (M := M) α (f₁ + f₂)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
  filter_upwards [Lp.coeFn_add f₁ f₂,
    boundedPouMulLp_coeFn (I := I) (M := M) α f₁,
    boundedPouMulLp_coeFn (I := I) (M := M) α f₂] with y hy_add hy₁ hy₂
  rw [Pi.add_apply, hy₁, hy₂, hy_add, Pi.add_apply, mul_add]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLp_smul
    (α : M) (c : ℝ) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLp (I := I) (M := M) α (c • f) =
      c • boundedPouMulLp (I := I) (M := M) α f := by
  classical
  apply Lp.ext
  refine (boundedPouMulLp_coeFn (I := I) (M := M) α (c • f)).trans ?_
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
  filter_upwards [Lp.coeFn_smul c f,
    boundedPouMulLp_coeFn (I := I) (M := M) α f] with y hy_smul hy
  rw [Pi.smul_apply, hy, hy_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

private def boundedPouMulLpLin (α : M) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) →ₗ[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) where
  toFun f := boundedPouMulLp (I := I) (M := M) α f
  map_add' f₁ f₂ := boundedPouMulLp_add (I := I) (M := M) α f₁ f₂
  map_smul' c f := boundedPouMulLp_smul (I := I) (M := M) α c f

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] private lemma boundedPouMulLpLin_apply
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLpLin (I := I) (M := M) α f =
      boundedPouMulLp (I := I) (M := M) α f := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLpLin_norm_le
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    ‖boundedPouMulLpLin (I := I) (M := M) α f‖ ≤ 1 * ‖f‖ := by
  classical
  rw [one_mul, boundedPouMulLpLin_apply]
  unfold boundedPouMulLp
  rw [MeasureTheory.Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) ?_
  exact eLpNorm_chartPushedPouWeight_mul_le (I := I) (M := M) α _

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma chartPushedPouWeight_mul_aestronglyMeasurable (α : M) (v : ℝ) :
    AEStronglyMeasurable
      (fun y => (ContinuousLinearMap.mul ℝ ℝ
        (chartPushedPouWeight (I := I) (M := M) α y)) v)
      (chartLebesgueMeasure (I := I) (M := M) α) := by
  simpa only [ContinuousLinearMap.mul_apply'] using
    ((chartPushedPouWeight_measurable (I := I) (M := M) α).mul_const v).aestronglyMeasurable

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma chartPushedPouWeight_mul_opNorm_le_one (α : M) :
    ∀ᵐ y ∂(chartLebesgueMeasure (I := I) (M := M) α),
      ‖ContinuousLinearMap.mul ℝ ℝ
        (chartPushedPouWeight (I := I) (M := M) α y)‖ ≤ 1 :=
  Filter.Eventually.of_forall (fun y => by
    rw [ContinuousLinearMap.opNorm_mul_apply]
    exact chartPushedPouWeight_norm_le_one (I := I) (M := M) α y)

def pouWeightMulCLM (α : M) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) →L[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  Lp.multiplicationOperator
    (μ := chartLebesgueMeasure (I := I) (M := M) α) (p := 2)
    (A := fun y => ContinuousLinearMap.mul ℝ ℝ
      (chartPushedPouWeight (I := I) (M := M) α y))
    (chartPushedPouWeight_mul_aestronglyMeasurable (I := I) (M := M) α)
    1
    (chartPushedPouWeight_mul_opNorm_le_one (I := I) (M := M) α)

def boundedPouMulLpCLM (α : M) :
    Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) →L[ℝ]
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
  pouWeightMulCLM (I := I) (M := M) α

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private theorem boundedPouMulLpCLM_old_eq_pouWeightMulCLM (α : M) :
    (boundedPouMulLpLin (I := I) (M := M) α).mkContinuous 1
        (boundedPouMulLpLin_norm_le (I := I) (M := M) α) =
      pouWeightMulCLM (I := I) (M := M) α := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] private lemma boundedPouMulLpCLM_apply
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    boundedPouMulLpCLM (I := I) (M := M) α f =
      boundedPouMulLp (I := I) (M := M) α f := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma boundedPouMulLpCLM_coeFn
    (α : M) (f : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
    ((boundedPouMulLpCLM (I := I) (M := M) α f :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) =ᵐ[
        chartLebesgueMeasure (I := I) (M := M) α]
      fun y => chartPushedPouWeight (I := I) (M := M) α y *
        (f : EuclN → ℝ) y := by
  rw [boundedPouMulLpCLM_apply]
  exact boundedPouMulLp_coeFn (I := I) (M := M) α f

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pou_smul_eq_pou_smul_cutoff_smul
    (α : M) (x : M) (v : ℝ) :
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        (((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          v) := by
  classical
  by_cases hρ : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hρ, zero_mul, zero_mul]
  · have hx_support : x ∈
        tsupport
          (fun y : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) :=
      subset_tsupport _ hρ
    have hχ : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
        M → ℝ) x = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) α hx_support
    rw [hχ, one_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponentPou_eq_pou_mul_cutoffComponentScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (x : M) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2 x := by
  classical
  unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou cutoffComponentScalar
  exact pou_smul_eq_pou_smul_cutoff_smul (I := I) (M := M) α x
    (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPushedRaw_pou_mul_eq_chartPushedPouWeight_mul
    (α : M) (F : M → ℝ) (y : EuclN) :
    Integration.Measure.Chart.chartPushedRaw I α
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * F x)
        y =
      chartPushedPouWeight (I := I) (M := M) α y *
        Integration.Measure.Chart.chartPushedRaw I α F y := by
  classical
  unfold chartPushedPouWeight
  by_cases hy : y ∈ chartTargetEuclid (I := I) (M := M) α
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
      Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy,
      Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  · rw [Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy,
      Integration.Measure.Chart.chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hy, zero_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma tensorChartComponent_eq_chartPushedPouWeight_mul_cutoffComponentEuclid
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (y : EuclN) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponent (I := I) (M := M) g r s S α P₀.1 P₀.2 y =
      chartPushedPouWeight (I := I) (M := M) α y *
        cutoffComponentEuclid (I := I) (M := M) g r s S α P₀.1 P₀.2 y := by
  classical
  rw [DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponent_def, cutoffComponentEuclid_eq_chartPushedRaw]
  have h_scalar :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α P₀.1 P₀.2 =
        fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2 x := by
    funext x
    exact tensorChartComponentPou_eq_pou_mul_cutoffComponentScalar
      (I := I) (M := M) g r s S α P₀ x
  rw [h_scalar]
  exact chartPushedRaw_pou_mul_eq_chartPushedPouWeight_mul (I := I) (M := M) α
    (cutoffComponentScalar (I := I) (M := M) g r s S α P₀.1 P₀.2) y

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma tensorL2ChartComponent_smooth_eq_boundedPouMul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Integration.L2.SmoothSections.SmoothCcTensor g r s) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀ =
      boundedPouMulLpCLM (I := I) (M := M) α
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (S : TensorL2 r s g) α P₀) := by
  classical
  apply Lp.ext
  refine (Integration.L2.Tensor.tensorL2ChartComponent_smoothToTensorL2_coeFn
    (I := I) (M := M) g r s S α P₀).trans ?_
  refine Filter.EventuallyEq.symm (Filter.EventuallyEq.trans
    (boundedPouMulLpCLM_coeFn (I := I) (M := M) α
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s
        (S : TensorL2 r s g) α P₀)) ?_)
  filter_upwards [tensorL2ChartComponentCutoff_smoothToTensorL2_coeFn
    (I := I) (M := M) g r s S α P₀] with y hy
  rw [hy]
  exact (tensorChartComponent_eq_chartPushedPouWeight_mul_cutoffComponentEuclid
    (I := I) (M := M) g r s S α P₀ y).symm

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma continuous_boundedPouMul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    Continuous (fun u : TensorL2 r s g =>
      boundedPouMulLpCLM (I := I) (M := M) α
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)) := by
  classical
  have h_fun :
      (fun u : TensorL2 r s g =>
        boundedPouMulLpCLM (I := I) (M := M) α
          (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)) =
        (fun u : TensorL2 r s g =>
          boundedPouMulLpCLM (I := I) (M := M) α
            (tensorL2ChartComponentCutoffCLM (I := I) (M := M)
              g r s α P₀ u)) := by
    funext u
    rw [tensorL2ChartComponentCutoffCLM_apply]
  rw [h_fun]
  exact (boundedPouMulLpCLM (I := I) (M := M) α).continuous.comp
    (tensorL2ChartComponentCutoffCLM (I := I) (M := M) g r s α P₀).continuous

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
private lemma tensorL2ChartComponent_eq_boundedPouMul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ =
      boundedPouMulLpCLM (I := I) (M := M) α
        (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀) := by
  classical
  set lhs : TensorL2 r s g → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
    fun v => Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s v α P₀
    with hlhs_def
  set rhs : TensorL2 r s g → Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α) :=
    fun v => boundedPouMulLpCLM (I := I) (M := M) α
      (tensorL2ChartComponentCutoff (I := I) (M := M) g r s v α P₀)
    with hrhs_def
  suffices h_eq : lhs = rhs by
    exact congrFun h_eq u
  have h_lhs_cont : Continuous lhs := by
    rw [hlhs_def]
    exact Integration.L2.Tensor.continuous_tensorL2ChartComponent (I := I) (M := M) g r s α P₀
  have h_rhs_cont : Continuous rhs := by
    rw [hrhs_def]
    exact continuous_boundedPouMul_cutoff (I := I) (M := M) g r s α P₀
  have h_denseRange :
      DenseRange ((↑) : Integration.L2.SmoothSections.SmoothCcTensor g r s → TensorL2 r s g) :=
    UniformSpace.Completion.denseRange_coe
  refine h_denseRange.equalizer h_lhs_cont h_rhs_cont ?_
  funext S
  rw [Function.comp_apply, Function.comp_apply, hlhs_def, hrhs_def]
  exact tensorL2ChartComponent_smooth_eq_boundedPouMul_cutoff
    (I := I) (M := M) g r s S α P₀

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem tensorL2ChartComponent_eq_chartPushedPou_mul_cutoff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => Integration.Measure.Chart.chartPushedRaw I α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
  classical
  rw [tensorL2ChartComponent_eq_boundedPouMul_cutoff (I := I) (M := M)
    g r s u α P₀]
  exact boundedPouMulLpCLM_coeFn (I := I) (M := M) α
    (tensorL2ChartComponentCutoff (I := I) (M := M) g r s u α P₀)

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2ChartComponent_ae_eq_pou_transport_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (u : TensorL2 r s g) (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u α P₀ :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => Integration.Measure.Chart.chartPushedRaw I α
          (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) y *
        ∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            ((ChartTransition.chartTransitionTransportCLM (I := I) (M := M) r s β α P₀ Q
                (Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u β Q) :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y) := by
  classical
  refine (tensorL2ChartComponent_eq_chartPushedPou_mul_cutoff
    (I := I) (M := M) g r s u α P₀).trans ?_
  filter_upwards [ChartTransition.tensorL2ChartComponentCutoff_ae_eq_pou_transport_sum
    (I := I) (M := M) g r s u α P₀] with y hy
  rw [hy]




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.PouComponentBound

end

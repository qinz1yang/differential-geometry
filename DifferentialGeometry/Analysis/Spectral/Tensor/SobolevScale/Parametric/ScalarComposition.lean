module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarComposition
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Product.Scalar
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ScalarNorm
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
public import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Composition
public import DifferentialGeometry.Analysis.Calculus.Derivative.CompactOperatorBounds
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Abel
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.EMetricSpace.Pi
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Pi
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin

@[expose] public section

section

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_nonneg
  tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)

section

noncomputable section
open MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem norm_scalarSmul_le
    (q : SmoothRiemannianMetric I M) (r s : ℕ) (ζ : C^∞⟮I, M; Real⟯)
    {C : Real} (hC : 0 ≤ C) (hζ : ∀ x : M, |(ζ : M → Real) x| ≤ C)
    (S : SmoothCcTensor q r s) :
    ‖CovGrad.Product.scalarSmul (I := I) (M := M) q r s ζ S‖ ≤ C * ‖S‖ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) q
  let base : M → Real := fun x =>
    tensorInnerPointwise (I := I) (M := M) q r s x (S.toFun x) (S.toFun x)
  let weighted : M → Real := fun x =>
    tensorInnerPointwise (I := I) (M := M) q r s x
      ((CovGrad.Product.scalarSmul (I := I) (M := M) q r s ζ S).toFun x)
      ((CovGrad.Product.scalarSmul (I := I) (M := M) q r s ζ S).toFun x)
  have hpoint : ∀ x : M, weighted x ≤ C ^ 2 * base x := by
    intro x
    have hsq : ((ζ : M → Real) x) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hC).2 (hζ x)
    have hbase : 0 ≤ base x :=
      tensorInnerPointwise_nonneg (I := I) (M := M) q r s x (S.toFun x)
    dsimp only [weighted, base]
    rw [CovGrad.Product.scalarSmul_toFun_apply, tensorInnerPointwise_smul_left,
      tensorInnerPointwise_smul_right]
    nlinarith [mul_le_mul_of_nonneg_right hsq hbase]
  have hweighted : Integrable weighted μ := by
    exact (SmoothCcTensor.memL2_toFun
      (CovGrad.Product.scalarSmul (I := I) (M := M) q r s ζ S)).integrable_inner_self
  have hbase : Integrable base μ := by
    exact (SmoothCcTensor.memL2_toFun S).integrable_inner_self
  have hint : (∫ x, weighted x ∂μ) ≤ ∫ x, C ^ 2 * base x ∂μ :=
    integral_mono_ae hweighted (hbase.const_mul (C ^ 2))
      (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hint
  have hsq :
      ‖CovGrad.Product.scalarSmul (I := I) (M := M) q r s ζ S‖ ^ 2 ≤
        (C * ‖S‖) ^ 2 := by
    simpa only [← real_inner_self_eq_norm_sq,
      SmoothCcTensor.inner_def, Integration.L2.Pairing.tensorL2Inner, weighted, base, μ, mul_pow] using hint
  have hrhs : 0 ≤ C * ‖S‖ := mul_nonneg hC (norm_nonneg S)
  nlinarith [norm_nonneg
    (CovGrad.Product.scalarSmul (I := I) (M := M) q r s ζ S)]

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
end

end
end

section

open Set
open scoped ContDiff Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

end

section

open Set

variable {ι : Type*} [Fintype ι]

open scoped Classical in
private theorem ContDiffOn.exists_partial_fderiv_bounds_of_isCompact
    {F : (ι → ℝ) → ℝ} {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ 2 F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ z ∈ K, ∀ i : ι, ‖fderiv ℝ F z (Pi.single i 1)‖ ≤ A) ∧
      (∀ z ∈ K, ∀ w ∈ K, ∀ i : ι,
        ‖fderiv ℝ F z (Pi.single i 1) - fderiv ℝ F w (Pi.single i 1)‖ ≤ B * ‖z - w‖) := by
  obtain ⟨A, B, hA, hB, hbound⟩ :=
    hF.exists_norm_fderiv_apply_sub_le_of_isCompact hU hK hKU
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro z hz i
    have h := hbound z hz z hz (Pi.single i 1) 0
    simpa [Pi.norm_single] using h
  · intro z hz w hw i
    have h := hbound z hz w hw (Pi.single i 1) (Pi.single i 1)
    simpa [Pi.norm_single] using h

end

section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

variable {V W α : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
  [MeasurableSpace α]

private theorem LipschitzOnWith.eLpNorm_comp_sub_le
    {F : V → W} {K : Set V} {L : ℝ≥0} (hF : LipschitzOnWith L F K)
    (μ : Measure α) (p : ENNReal) (u v : α → V)
    (hu : ∀ᵐ x ∂μ, u x ∈ K) (hv : ∀ᵐ x ∂μ, v x ∈ K)
    (hfg : AEStronglyMeasurable (fun x => F (u x) - F (v x)) μ) :
    eLpNorm (fun x => F (u x) - F (v x)) p μ ≤
      (L : ENNReal) * eLpNorm (fun x => u x - v x) p μ := by
  have hbound : ∀ᵐ x ∂μ, ‖F (u x) - F (v x)‖ ≤ (L : ℝ) * ‖u x - v x‖ := by
    filter_upwards [hu, hv] with x hux hvx
    exact hF.norm_sub_le hux hvx
  simpa only [ENNReal.ofReal_coe_nnreal] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfg hbound p

end

section

open Bundle Manifold
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_scalar0_apply_eq_mvfderiv (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 0) (x : M) (X : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x from
          (CovariantGradient.covGrad (I := I) (M := M) g 0 0 S).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 => X) =
      mvfderiv (I := I) (TensorRSField.scalar0 S.toSection) x X := by
  rw [CovariantGradient.covGrad_toSection_apply_natural (I := I) (M := M) g 0 0 S x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [CovariantGradient.tensorCovDerivAt_def,
    covDeriv_unit_eval_eq,
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (mvfderiv (I := I)
          (DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M (fun y => S.toSection y
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y))) x X)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  congr 2
  funext y
  rw [DifferentialGeometry.Geometry.Connection.Realization.scalarFn_eq_apply_zero]
  simp only [TensorRSField.scalar0, Tensor0SField.toScalarField,
    TensorRSField.rs0_apply]
  change DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (S.toSection y (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) y)) 0 =
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (S.toSection y
      (Tensor0SField.one0 (I := I) (M := M) ∞ y)) Fin.elim0
  congr 2
  exact Subsingleton.elim _ _

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric

end

section

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
variable {ι : Type*} [Fintype ι]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem norm_scalarCompOn_sub_le_of_lipschitzOnWith
    (g : SmoothRiemannianMetric I M) (u v : ι → SmoothCcTensor g 0 0)
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U)
    (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ U)
    {L : NNReal} (hL : LipschitzOnWith L F K)
    (huK : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
    (hvK : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K) :
    ‖scalarCompOn u F hF hu - scalarCompOn v F hF hv‖ ≤
      (L : ℝ) * ∑ i, ‖u i - v i‖ := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let a : M → ι → ℝ := fun x i => TensorRSField.scalar0 (u i).toSection x
  let b : M → ι → ℝ := fun x i => TensorRSField.scalar0 (v i).toSection x
  let d : ι → M → ℝ := fun i x => a x i - b x i
  have hFa : Continuous (fun x => F (a x)) := by
    simpa [a] using
      (TensorRSField.scalar0_smooth
        (scalarCompOn u F hF hu).toSection).continuous
  have hFb : Continuous (fun x => F (b x)) := by
    simpa [b] using
      (TensorRSField.scalar0_smooth
        (scalarCompOn v F hF hv).toSection).continuous
  have hd (i : ι) : MemLp (d i) 2 μ :=
    (memLp_scalar0 g (u i) 2).sub (memLp_scalar0 g (v i) 2)
  have hpn : ∀ x, ‖a x - b x‖ ≤ ∑ i, ‖d i x‖ := by
    intro x
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (d i x)))).2
    intro i
    exact Finset.single_le_sum (fun j _ => norm_nonneg (d j x)) (Finset.mem_univ i)
  have hab : Continuous (fun x => a x - b x) :=
    (continuous_pi (fun i => (TensorRSField.scalar0_smooth (u i).toSection).continuous)).sub
      (continuous_pi (fun i => (TensorRSField.scalar0_smooth (v i).toSection).continuous))
  have hsum : eLpNorm (fun x => a x - b x) 2 μ ≤ ∑ i, eLpNorm (d i) 2 μ := by
    calc
      _ ≤ eLpNorm (fun x => ∑ i, ‖d i x‖) 2 μ :=
        eLpNorm_mono_ae_real hab.aestronglyMeasurable (Filter.Eventually.of_forall hpn)
      _ ≤ ∑ i, eLpNorm (fun x => ‖d i x‖) 2 μ := by
        have heq : (fun x => ∑ i, ‖d i x‖) = ∑ i, (fun x => ‖d i x‖) := by
          funext x
          simp only [Finset.sum_apply]
        rw [heq]
        exact eLpNorm_sum_le (by norm_num : (1 : ENNReal) ≤ 2)
      _ = _ := Finset.sum_congr rfl (fun i _ =>
        eLpNorm_norm (d i) (hd i).aestronglyMeasurable)
  have hbound := (hL.eLpNorm_comp_sub_le μ 2 a b
    (Filter.Eventually.of_forall huK) (Filter.Eventually.of_forall hvK)
    (hFa.aestronglyMeasurable.sub hFb.aestronglyMeasurable)).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hrhs : (L : ENNReal) * ∑ i, eLpNorm (d i) 2 μ ≠ (∞ : ENNReal) := by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top
    exact ENNReal.sum_ne_top.mpr (fun i _ => (hd i).eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono hrhs hbound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_sum (fun i _ => (hd i).eLpNorm_ne_top)] at hreal
  have hnorm (i : ι) : (eLpNorm (d i) 2 μ).toReal = ‖u i - v i‖ := by
    rw [norm_eq_scalar0_eLpNorm]
    simp only [toSection_sub, TensorRSField.scalar0_sub]
    rfl
  rw [norm_eq_scalar0_eLpNorm]
  simp only [toSection_sub, TensorRSField.scalar0_sub, scalar0_scalarCompOn]
  simpa only [hnorm, a, b, μ, Pi.sub_def] using hreal

theorem exists_norm_scalarCompOn_sub_le_of_isCompact
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g : SmoothRiemannianMetric I M)
      (u v : ι → SmoothCcTensor g 0 0)
      (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
      (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K),
      ‖scalarCompOn u F hF (fun x => hKU (hu x)) -
        scalarCompOn v F hF (fun x => hKU (hv x))‖ ≤
          L * ∑ i, ‖u i - v i‖ := by
  have hF1 : ContDiffOn ℝ 1 F U := hF.of_le (by norm_num)
  have hlocal : LocallyLipschitzOn K F := by
    intro x hx
    obtain ⟨L, s, hs, hL⟩ := (hF1.contDiffAt (hU.mem_nhds (hKU hx))).exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  obtain ⟨L, hL⟩ := hlocal.exists_lipschitzOnWith_of_compact hK
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro g u v hu hv
  exact norm_scalarCompOn_sub_le_of_lipschitzOnWith g u v F hF
    (fun x => hKU (hu x)) (fun x => hKU (hv x)) hL hu hv

end DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor
end

end

section

noncomputable section
open Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {g : SmoothRiemannianMetric I M}
variable {ι : Type*} [Fintype ι]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_pi_apply
    (u : M → (ι → ℝ)) (hu : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ u)
    (x : M) (X : TangentSpace I x) (i : ι) :
    mvfderiv I u x X i = mvfderiv I (fun y => u y i) x X := by
  let P : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := (mdifferentiableAt_const (c := P)).mvfderiv_clm_apply
    (hu.mdifferentiable (by simp) x)
  have h' := congrArg (fun L => L X) h
  simpa only [mvfderiv_const, ContinuousLinearMap.comp_zero, add_zero,
    ContinuousLinearMap.comp_apply, P, ContinuousLinearMap.proj_apply] using h'.symm

open scoped Classical in
private theorem mvfderiv_scalar_compOn
    (u : ι → SmoothCcTensor g 0 0) (F : (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U)
    (x : M) (X : TangentSpace I x) :
    mvfderiv I (fun y => F (fun i => TensorRSField.scalar0 (u i).toSection y)) x X =
      ∑ i, fderiv ℝ F (fun i => TensorRSField.scalar0 (u i).toSection x)
        ((mvfderiv I (TensorRSField.scalar0 (u i).toSection) x X) • Pi.single i 1) := by
  classical
  let v : M → (ι → ℝ) := fun y i => TensorRSField.scalar0 (u i).toSection y
  have hv : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ v :=
    contMDiff_pi_module_iff.mpr (fun i => TensorRSField.scalar0_smooth (u i).toSection)
  have hFx : DifferentiableAt ℝ F (v x) :=
    (hF.contDiffAt (hU.mem_nhds (hu x))).differentiableAt (by simp)
  have hchain := _root_.mvfderiv_comp_apply x hFx.mdifferentiableAt
    (hv.mdifferentiable (by simp) x) X
  change mvfderiv I (F ∘ v) x X = _
  rw [hchain, DifferentialGeometry.mvfderiv_model_apply_eq_fderiv]
  change fderiv ℝ F (v x) (mvfderiv I v x X) = _
  rw [pi_eq_sum_univ' (mvfderiv I v x X), map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, mvfderiv_pi_apply v hv x X i, map_smul]

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
end

end

section

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {ι : Type*} [Fintype ι]

omit [SigmaCompactSpace M] in
open scoped Classical in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem covGrad_scalarCompOn_eval
    (u : ι → SmoothCcTensor g 0 0) (F : (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U)
    (x : M) (X : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      ((CovariantGradient.covGrad (I := I) (M := M) g 0 0
        (DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.scalarCompOn u F hF hu)).toSection x
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
      (fun _ : Fin 1 => X) =
      ∑ i, fderiv ℝ F (fun i => TensorRSField.scalar0 (u i).toSection x)
        ((mvfderiv I (TensorRSField.scalar0 (u i).toSection) x X) • Pi.single i 1) := by
  rw [covGrad_scalar0_apply_eq_mvfderiv, DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.scalar0_scalarCompOn]
  exact mvfderiv_scalar_compOn (u := u) (F := F) hF hU hu x X

end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
end

end

section

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {g : SmoothRiemannianMetric I M}

private theorem ccTensor01_ext {S T : SmoothCcTensor g 0 1}
    (h : ∀ x X, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (S.toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) (fun _ : Fin 1 => X) =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (T.toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)) (fun _ : Fin 1 => X)) : S = T := by
  apply SmoothCcTensor.ext
  rw [← TensorRSField.toRS0_rs0 S.toSection, ← TensorRSField.toRS0_rs0 T.toSection]
  congr 1
  apply ContMDiffSection.ext
  intro x
  apply DifferentialGeometry.Geometry.TensorField.tensor0SSpace_ext 1 x
  intro v
  change (S.toSection x (Tensor0SField.one0 (I := I) (M := M) ∞ x)) v =
    (T.toSection x (Tensor0SField.one0 (I := I) (M := M) ∞ x)) v
  have hv : v = fun _ : Fin 1 => v 0 := funext (fun i => congrArg v (Subsingleton.elim i 0))
  rw [hv]
  exact h x (v 0)
end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
end

end

section

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
variable {g : SmoothRiemannianMetric I M} {ι : Type*} [Fintype ι]

open scoped Classical in
private noncomputable def scalarCompPartial
    (u : ι → SmoothCcTensor g 0 0) (F : (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U) (i : ι) :
    C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => fderiv ℝ F (fun j => TensorRSField.scalar0 (u j).toSection x) (Pi.single i 1),
    ((hF.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).contMDiffOn.comp_contMDiff
      (contMDiff_pi_module_iff.mpr (fun j => TensorRSField.scalar0_smooth (u j).toSection)) hu).clm_apply
        contMDiff_const⟩

omit [BoundarylessManifold I M] [I.Boundaryless] in
private theorem covGrad_scalarCompOn_eq_sum
    (u : ι → SmoothCcTensor g 0 0) (F : (ι → ℝ) → ℝ)
    {U : Set (ι → ℝ)} (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U)
    (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ U) :
    CovariantGradient.covGrad (I := I) (M := M) g 0 0 (SmoothCcTensor.scalarCompOn u F hF hu) =
      ∑ i, CovGrad.Product.scalarSmul (I := I) (M := M) g 0 1 (scalarCompPartial u F hF hU hu i)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 0 (u i)) := by
  classical
  apply ccTensor01_ext
  intro x X
  rw [covGrad_scalarCompOn_eval u F hF hU hu x X]
  have hsum : (∑ i, CovGrad.Product.scalarSmul g 0 1 (scalarCompPartial u F hF hU hu i)
      (CovariantGradient.covGrad g 0 0 (u i))).toSection =
      ∑ i, (CovGrad.Product.scalarSmul g 0 1 (scalarCompPartial u F hF hU hu i)
        (CovariantGradient.covGrad g 0 0 (u i))).toSection :=
    map_sum (SmoothCcTensor.toSectionAddHom) _ _
  rw [hsum]
  have hcoe := map_sum (ContMDiffSection.coeAddHom I (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 1 ℝ E) ∞
    (fun x : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 1 I x))
    (fun i => (CovGrad.Product.scalarSmul g 0 1 (scalarCompPartial u F hF hU hu i)
      (CovariantGradient.covGrad g 0 0 (u i))).toSection) Finset.univ
  change _ = ((ContMDiffSection.coeAddHom I (DifferentialGeometry.Geometry.TensorField.TensorRSModel 0 1 ℝ E) ∞
    (fun x : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 0 1 I x)) _ x _).eval _
  rw [hcoe]
  simp only [Finset.sum_apply, sum_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval_eq, sum_apply]
  change _ = ∑ i, (((scalarCompPartial u F hF hU hu i) x) •
    ((CovariantGradient.covGrad g 0 0 (u i)).toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x))).eval (fun _ => X)
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, smul_eq_mul]
  change _ = (scalarCompPartial u F hF hU hu i x) *
    ((CovariantGradient.covGrad g 0 0 (u i)).toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) x)).eval (fun _ => X)
  rw [covGrad_scalar0_apply_eq_mvfderiv]
  exact mul_comm _ _
end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
end

end

section

noncomputable section
open Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {ι : Type*} [Fintype ι]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem scalarSmul_sub_eq {r s : ℕ} (ζ η : C^∞⟮I, M; ℝ⟯)
    (S T : SmoothCcTensor g r s) :
    CovGrad.Product.scalarSmul g r s ζ S - CovGrad.Product.scalarSmul g r s η T =
      CovGrad.Product.scalarSmul g r s ζ (S - T) + CovGrad.Product.scalarSmul g r s (ζ - η) T := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  change ζ x • S.toSection x - η x • T.toSection x =
    ζ x • (S.toSection x - T.toSection x) + (ζ x - η x) • T.toSection x
  rw [smul_sub, sub_smul]
  abel

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem exists_norm_covGrad_scalarCompOn_sub_le_of_isCompact
    (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (u v : ι → SmoothCcTensor g 0 0)
        (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
        (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K)
        (D : ℝ), 0 ≤ D →
        (∀ x, ‖(fun i => TensorRSField.scalar0 (u i).toSection x) -
          (fun i => TensorRSField.scalar0 (v i).toSection x)‖ ≤ D) →
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
          A * ∑ i, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (u i - v i)‖ +
            (B * D) * ∑ i, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (v i)‖ := by
  classical
  obtain ⟨A, B, hA, hB, habs, hdiff⟩ :=
    (hF.of_le (by decide : (2 : ℕ∞ω) ≤ ∞)).exists_partial_fderiv_bounds_of_isCompact hU hK hKU
  refine ⟨A, B, hA, hB, ?_⟩
  intro u v hu hv D hD huv
  let ζ := fun i => scalarCompPartial u F hF hU (fun x => hKU (hu x)) i
  let η := fun i => scalarCompPartial v F hF hU (fun x => hKU (hv x)) i
  have hz (i : ι) : ∀ x : M, |ζ i x| ≤ A := fun x => by
    exact (Real.norm_eq_abs _).symm ▸ habs _ (hu x) i
  have hd (i : ι) : ∀ x : M, |(ζ i - η i) x| ≤ B * D := by
    intro x
    have h := hdiff _ (hu x) _ (hv x) i
    change |fderiv ℝ F _ _ - fderiv ℝ F _ _| ≤ _
    rw [← Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left (huv x) hB)
  rw [DifferentialGeometry.Analysis.Spectral.covGrad_sub, covGrad_scalarCompOn_eq_sum u F hF hU,
    covGrad_scalarCompOn_eq_sum v F hF hU, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖CovGrad.Product.scalarSmul g 0 1 (ζ i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (u i)) -
        CovGrad.Product.scalarSmul g 0 1 (η i) (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (v i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, (A * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (u i - v i)‖ +
        (B * D) * ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (v i)‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [scalarSmul_sub_eq]
      exact (norm_add_le _ _).trans (add_le_add
        (by
          rw [DifferentialGeometry.Analysis.Spectral.covGrad_sub]
          exact norm_scalarSmul_le g 0 1 (ζ i) hA (hz i)
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (u i) - DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (v i)))
        (norm_scalarSmul_le g 0 1 (ζ i - η i) (mul_nonneg hB hD) (hd i)
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.covGrad g 0 0 (v i))))
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric
end

end

section

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Connection.CovariantGradient
open DifferentialGeometry.Geometry.Curvature
open Manifold
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private theorem exists_norm_ccTensorToHs_one_le_add (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ S : SmoothCcTensor g 0 s,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g s (1 : ℝ) S‖ ≤
        C * (‖S‖ + ‖covGrad (I := I) (M := M) g 0 s S‖) := by
  obtain ⟨C, hC, h⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g s 1
  have hcast : ((1 : ℕ) : ℝ) = 1 := by norm_num
  rw [hcast] at h
  refine ⟨C, hC, fun S => ?_⟩
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.zero_add, Nat.add_zero,
    Nat.cast_one] using h S

end DifferentialGeometry.Analysis.Spectral

end

section

noncomputable section
open Manifold
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.CovariantGradient
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
variable {ι : Type*} [Fintype ι]

theorem exists_norm_ccTensorToHs_scalarCompOn_sub_le_of_isCompact
    (g : SmoothRiemannianMetric I M) (F : (ι → ℝ) → ℝ) {U K : Set (ι → ℝ)}
    (hF : ContDiffOn ℝ ∞ F U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : ι → SmoothCcTensor g 0 0)
        (hu : ∀ x, (fun i => TensorRSField.scalar0 (u i).toSection x) ∈ K)
        (hv : ∀ x, (fun i => TensorRSField.scalar0 (v i).toSection x) ∈ K)
        (D : ℝ), 0 ≤ D →
        (∀ x, ‖(fun i => TensorRSField.scalar0 (u i).toSection x) -
          (fun i => TensorRSField.scalar0 (v i).toSection x)‖ ≤ D) →
        ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖ ≤
          C * (∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (u i - v i)‖ +
            D * ∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (v i)‖) := by
  classical
  obtain ⟨L, hL, hl⟩ := SmoothCcTensor.exists_norm_scalarCompOn_sub_le_of_isCompact
    (I := I) (M := M) F hF hU hK hKU
  obtain ⟨A, B, hA, hB, hab⟩ := Tensor.SobolevScale.Parametric.exists_norm_covGrad_scalarCompOn_sub_le_of_isCompact
    (g := g) F hF hU hK hKU
  obtain ⟨Ch, hCh, hh⟩ := exists_norm_ccTensorToHs_one_le_add g 0
  obtain ⟨Cj, hCj, hj⟩ := Sobolev.TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g 0 1
  have hjet (S : SmoothCcTensor g 0 0) :
      ‖S‖ + ‖covGrad g 0 0 S‖ ≤ Cj * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 S‖ := by
    have h := hj S
    have hcast : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [hcast] at h
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero, DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_succ, Nat.zero_add, Nat.add_zero, one_mul] using h
  refine ⟨Ch * ((L + A + B) * Cj),
    mul_nonneg hCh (mul_nonneg (add_nonneg (add_nonneg hL hA) hB) hCj), ?_⟩
  intro u v hu hv D hD huv
  let X := ∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (u i - v i)‖
  let Y := ∑ i, ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (v i)‖
  have hzero : ∑ i, ‖u i - v i‖ ≤ Cj * X := by
    calc
      _ ≤ ∑ i, Cj * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (u i - v i)‖ :=
        Finset.sum_le_sum (fun i _ => (le_add_of_nonneg_right (norm_nonneg _)).trans (hjet _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hgrad : ∑ i, ‖covGrad g 0 0 (u i - v i)‖ ≤ Cj * X := by
    calc
      _ ≤ ∑ i, Cj * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (u i - v i)‖ :=
        Finset.sum_le_sum (fun i _ => (le_add_of_nonneg_left (norm_nonneg _)).trans (hjet _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hvgrad : ∑ i, ‖covGrad g 0 0 (v i)‖ ≤ Cj * Y := by
    calc
      _ ≤ ∑ i, Cj * ‖Sobolev.TensorHilbert.CovariantJet.ccTensorToHs g 0 1 (v i)‖ :=
        Finset.sum_le_sum (fun i _ => (le_add_of_nonneg_left (norm_nonneg _)).trans (hjet _))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hX : 0 ≤ X := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hY : 0 ≤ Y := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ ≤ Ch * (‖SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x))‖ +
        ‖covGrad g 0 0 (SmoothCcTensor.scalarCompOn u F hF (fun x => hKU (hu x)) -
          SmoothCcTensor.scalarCompOn v F hF (fun x => hKU (hv x)))‖) := hh _
    _ ≤ Ch * (L * (Cj * X) + (A * (Cj * X) + (B * D) * (Cj * Y))) := by
      apply mul_le_mul_of_nonneg_left _ hCh
      exact add_le_add ((hl g u v hu hv).trans (mul_le_mul_of_nonneg_left hzero hL))
        ((hab u v hu hv D hD huv).trans (add_le_add (mul_le_mul_of_nonneg_left hgrad hA)
          (mul_le_mul_of_nonneg_left hvgrad (mul_nonneg hB hD))))
    _ ≤ _ := by
      change _ ≤ Ch * ((L + A + B) * Cj) * (X + D * Y)
      rw [mul_assoc Ch]
      apply mul_le_mul_of_nonneg_left _ hCh
      have hcoef : L + A ≤ L + A + B := le_add_of_nonneg_right hB
      have hcoef' : B ≤ L + A + B := le_add_of_nonneg_left (add_nonneg hL hA)
      calc
        _ = (L + A) * Cj * X + B * Cj * (D * Y) := by ring
        _ ≤ (L + A + B) * Cj * X + (L + A + B) * Cj * (D * Y) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hCj) hX)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef' hCj)
              (mul_nonneg hD hY))
        _ = _ := by ring
end DifferentialGeometry.Analysis.Spectral
end

end

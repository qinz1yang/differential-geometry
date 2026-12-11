module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottIsometryTransport
public import DifferentialGeometry.Geometry.Metric.Scaling.RescaleIsometry
public import DifferentialGeometry.Geometry.Operator.Pullback
public import DifferentialGeometry.Topology.Manifold.SmallTransport
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Manifold Set
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Approximation

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓡 3

variable {M : Type u} [mM : MetricSpace M] [i1 : ChartedSpace E3 M] [i2 : IsManifold I3 ∞ M]
  (S : SmallManifoldModel (I := I3) M)

def smallModelBackFunction {Y : Type*} (f : S.Carrier → Y) : M → Y :=
  f ∘ S.diffeo.symm

omit [IsManifold I3 ∞ M] in
theorem smallModelBackFunction_square {Y : Type*} (f : S.Carrier → Y) (x : S.Carrier) :
    smallModelBackFunction S f (S.diffeo x) = f x := by
  simp only [smallModelBackFunction, Function.comp_apply, Diffeomorph.symm_apply_apply]

omit [IsManifold I3 ∞ M] in
theorem smallModelBackFunction_smoothOn (f : S.Carrier → ℝ) (U : Set S.Carrier)
    (hf : ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ f U) :
    ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ (smallModelBackFunction S f) (S.diffeo '' U) := by
  apply hf.comp S.diffeo.symm.contMDiff.contMDiffOn
  rintro x ⟨y, hy, rfl⟩
  simpa only [mem_preimage, Diffeomorph.symm_apply_apply] using hy

theorem smallModelBackFunction_gradientNorm (g : SmoothRiemannianMetric I3 M)
    (f : S.Carrier → ℝ) (x : M)
    (hf : MDifferentiableAt I3 𝓘(ℝ, ℝ) f (S.diffeo.symm x)) :
    g.inner x (gradFun g (smallModelBackFunction S f) x)
      (gradFun g (smallModelBackFunction S f) x) =
    (S.metric g).inner (S.diffeo.symm x)
      (gradFun (S.metric g) f (S.diffeo.symm x))
      (gradFun (S.metric g) f (S.diffeo.symm x)) := by
  have heq : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric g) S.diffeo.symm = g := by
    rw [SmallManifoldModel.metric, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans,
      Diffeomorph.symm_trans_self, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  conv_lhs => rw [← heq]
  rw [show gradFun (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric g) S.diffeo.symm)
      (smallModelBackFunction S f) x =
      (S.diffeo.symm.mfderivToContinuousLinearEquiv (by simp) x).symm
        (gradFun (S.metric g) f (S.diffeo.symm x)) from
    gradientFun_pullbackCross (S.metric g) S.diffeo.symm f x hf]
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  rw [← S.diffeo.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]

theorem smallModelBackFunction_gradientNonzero (g : SmoothRiemannianMetric I3 M)
    (f : S.Carrier → ℝ) (x : M)
    (hf : MDifferentiableAt I3 𝓘(ℝ, ℝ) f (S.diffeo.symm x))
    (hg : gradFun (S.metric g) f (S.diffeo.symm x) ≠ 0) :
    gradFun g (smallModelBackFunction S f) x ≠ 0 := by
  intro hzero
  have hn := smallModelBackFunction_gradientNorm S g f x hf
  rw [hzero] at hn
  have hpos := (S.metric g).pos (S.diffeo.symm x) _ hg
  simp only [map_zero] at hn
  exact (ne_of_gt hpos) hn.symm

variable {N : Type*} [i3 : TopologicalSpace N] [i4 : ChartedSpace E3 N]

def smallModelBackPartialDiffeomorph (P : PartialDiffeomorph I3 I3 S.Carrier N ∞) :
    PartialDiffeomorph I3 I3 M N ∞ := S.diffeo.symm.toPartialDiffeomorph.trans P

omit [IsManifold I3 ∞ M] in
theorem smallModelBackPartialDiffeomorph_apply (P : PartialDiffeomorph I3 I3 S.Carrier N ∞)
    (x : M) : smallModelBackPartialDiffeomorph S P x = P (S.diffeo.symm x) := by
  rw [smallModelBackPartialDiffeomorph, PartialDiffeomorph.trans_toPartialEquiv,
    OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_apply]
  rfl

omit [IsManifold I3 ∞ M] in
theorem smallModelBackPartialDiffeomorph_source (P : PartialDiffeomorph I3 I3 S.Carrier N ∞) :
    (smallModelBackPartialDiffeomorph S P).source = S.diffeo '' P.source := by
  ext x
  change x ∈ univ ∩ S.diffeo.symm ⁻¹' P.source ↔ x ∈ S.diffeo '' P.source
  simp only [mem_inter_iff, mem_univ, true_and, mem_preimage]
  constructor
  · intro hx
    exact ⟨S.diffeo.symm x, hx, S.diffeo.apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa only [Diffeomorph.symm_apply_apply] using hy

omit [IsManifold I3 ∞ M] in
theorem smallModelBackPartialDiffeomorph_target (P : PartialDiffeomorph I3 I3 S.Carrier N ∞) :
    (smallModelBackPartialDiffeomorph S P).target = P.target := by
  ext x
  change x ∈ P.target ∩ P.symm ⁻¹' univ ↔ x ∈ P.target
  simp

omit [IsManifold I3 ∞ M] in
theorem smallModelBackPartialDiffeomorph_ball_source
    (P : PartialDiffeomorph I3 I3 S.Carrier N ∞) (p : S.Carrier) (r : ℝ)
    (hP : letI _smallMetric := S.metricSpace
      P.source = Metric.ball p r) :
    (smallModelBackPartialDiffeomorph S P).source = Metric.ball (S.diffeo p) r := by
  let smallMetric := S.metricSpace
  rw [smallModelBackPartialDiffeomorph_source, hP]
  ext x
  simp only [mem_image, Metric.mem_ball]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((S.isometryEquiv.dist_eq y p).trans_lt hy)
  · intro hx
    refine ⟨S.diffeo.symm x, ?_, S.diffeo.apply_symm_apply x⟩
    have hdist := S.isometryEquiv.symm.dist_eq x (S.diffeo p)
    change dist (S.diffeo.symm x) (S.diffeo.symm (S.diffeo p)) =
      dist x (S.diffeo p) at hdist
    rw [S.diffeo.symm_apply_apply] at hdist
    rwa [hdist]

omit [IsManifold I3 ∞ M] [TopologicalSpace N] [ChartedSpace E3 N] in
def smallModelSublevelHomeomorph (f : S.Carrier → ℝ) (t : ℝ) :
    {x : S.Carrier // f x ≤ t} ≃ₜ {x : M // smallModelBackFunction S f x ≤ t} := by
  apply (S.diffeo.toHomeomorph.image {x : S.Carrier | f x ≤ t}).trans
  apply Homeomorph.setCongr (t := {x : M | smallModelBackFunction S f x ≤ t})
  ext x
  simp only [mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change smallModelBackFunction S f (S.diffeo y) ≤ t
    rw [smallModelBackFunction_square]
    exact hy
  · intro hx
    exact ⟨S.diffeo.symm x, hx, S.diffeo.apply_symm_apply x⟩

section MetricFields

variable [mN : MetricSpace N]

variable (p : S.Carrier) (c : ℝ) (hc : 0 < c)

@[instance_reducible] def smallModelRescaledIsometryEquiv :
    letI smallMetric := S.metricSpace
    letI := smallMetric.rescale c hc
    letI := mM.rescale c hc
    S.Carrier ≃ᵢ M := by
  letI smallMetric := S.metricSpace
  exact S.isometryEquiv.rescale c hc

def smallModelBackKleinerLottApprox {q : N} {δ : ℝ}
    (P : letI _smallRescaled := S.metricSpace.rescale c hc
      DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p q δ) :
    letI := mM.rescale c hc
    DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox (S.diffeo p) q δ := by
  exact @DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox.comapSourceIsometryAt
    S.Carrier N M (S.metricSpace.rescale c hc) mN (mM.rescale c hc) p q δ P
    (@IsometryEquiv.symm S.Carrier M
      (S.metricSpace.rescale c hc).toPseudoEMetricSpace (mM.rescale c hc).toPseudoEMetricSpace
      (smallModelRescaledIsometryEquiv (mM := mM) S c hc))
    (S.diffeo p) (S.diffeo.symm_apply_apply p)

omit [IsManifold I3 ∞ M] [TopologicalSpace N] [ChartedSpace E3 N] in
theorem smallModelBackKleinerLottApprox_apply {q : N} {δ : ℝ}
    (P : letI _smallRescaled := S.metricSpace.rescale c hc
      DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.KleinerLottApprox p q δ) (x : M) :
    letI := S.metricSpace.rescale c hc
    letI := mM.rescale c hc
    (smallModelBackKleinerLottApprox (mM := mM) S p c hc P).toFun x =
      P.toFun (S.diffeo.symm x) := rfl

end MetricFields

end DifferentialGeometry.Geometry.Metric.Approximation

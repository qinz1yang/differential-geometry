module

public import DifferentialGeometry.Geometry.Collapse.FixtureC2.SphereLoopShift
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import all DifferentialGeometry.Topology.Attachment.CappingComponents
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereDimension cylinderDimension sphereCompact sphereConnected
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)

theorem isLocalDiffeomorph_one_of_top {E F H G M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace G] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) : IsLocalDiffeomorph I J 1 f := by
  intro x
  obtain ⟨Φ, hx, hΦ⟩ := hf x
  exact ⟨{ Φ with
    contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by norm_num)
    contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by norm_num) }, hx, hΦ⟩

theorem loopMetric_sectional (ℓ : ℝ) (hℓ : 0 < ℓ) (y : SphereLoop) :
    SectionalBoundedBelowAt (loopMetric ℓ hℓ) y 0 := by
  obtain ⟨x, rfl⟩ := (loopCoverS_isCoveringMap ℓ 0 hℓ).2 y
  intro v w
  let D := (loopCoverS_isLocalDiffeomorph ℓ 0 hℓ).mfderivToContinuousLinearEquiv
    (by decide) x
  obtain ⟨v', rfl⟩ : ∃ v', D v' = v := ⟨D.symm v, D.apply_symm_apply v⟩
  obtain ⟨w', rfl⟩ : ∃ w', D w' = w := ⟨D.symm w, D.apply_symm_apply w⟩
  have h := slimSphereMetric_sectional_nonneg x v' w'
  have hr := Curvature.metricRm04StandardAt_localPullMetric (loopMetric ℓ hℓ)
    (loopCoverS ℓ 0) (loopCoverS_isLocalDiffeomorph ℓ 0 hℓ) x v' w' w' v'
  rw [localPull_loopMetricS] at hr
  rw [zero_mul] at h ⊢
  exact hr ▸ h

theorem exists_loop_curvature_bounds (K : ℕ) :
    ∃ A : ℝ, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ), ∀ k ≤ K, ∀ y : SphereLoop,
      curvDerivNorm k (loopMetric ℓ hℓ) y ≤ A := by
  obtain ⟨A, hA⟩ := exists_slimSphere_curvature_bounds K
  refine ⟨A, fun ℓ hℓ k hk y => ?_⟩
  obtain ⟨x, rfl⟩ := (loopCoverS_isCoveringMap ℓ 0 hℓ).2 y
  have h := curvDerivNorm_localPullMetric (loopMetric ℓ hℓ) (loopCoverS ℓ 0)
    (loopCoverS_isLocalDiffeomorph ℓ 0 hℓ) k x
  rw [localPull_loopMetricS] at h
  rw [← h]
  exact hA k hk x

theorem loopVolume_ge_cyl (ℓ a : ℝ) (hℓ : 0 < ℓ) {ε : ℝ} (hε : 0 < ε) (h2 : 2 * ε ≤ ℓ)
    (z : S2) :
    Integral.Measure.riemannianVolumeMeasure IC sphereCylinder slimSphereMetric
        (Metric.ball ((z, 0) : sphereCylinder) ε) ≤
      Integral.Measure.riemannianVolumeMeasure IC SphereLoop (loopMetric ℓ hℓ)
        {y | riemannianEDistOf (loopMetric ℓ hℓ) (loopCoverS ℓ a (z, 0)) y <
          ENNReal.ofReal ε} := by
  let _ : MeasurableSpace sphereCylinder := borel _
  have _ : BorelSpace sphereCylinder := ⟨rfl⟩
  set U : Set sphereCylinder := Metric.ball ((z, 0) : sphereCylinder) ε with hU
  have hf1 : IsLocalDiffeomorphOn IC IC 1 (loopCoverS ℓ a) U :=
    (isLocalDiffeomorph_one_of_top
      (loopCoverS_isLocalDiffeomorph ℓ a hℓ)).isLocalDiffeomorphOn U
  have hnear : ∀ x ∈ U, |x.2| < ε := fun x hx => by
    have h1 := cyl_snd_le_dist x (z, 0)
    have h2 : dist x (z, 0) < ε := hx
    exact lt_of_le_of_lt (by simpa only [sub_zero] using h1) h2
  have hinj : Set.InjOn (loopCoverS ℓ a) U := by
    intro x hx y hy hxy
    obtain ⟨h1, n, hn⟩ := (loopCoverS_eq_iff a hℓ).mp hxy
    have hxn := hnear x hx
    have hyn := hnear y hy
    have hnl : |(n : ℝ) * ℓ| < ℓ := by
      have : (n : ℝ) * ℓ = y.2 - x.2 := by linarith only [hn]
      rw [this]
      calc |y.2 - x.2| ≤ |y.2| + |x.2| := abs_sub _ _
        _ < ε + ε := add_lt_add hyn hxn
        _ ≤ ℓ := by simpa only [two_mul] using h2
    have hn0 : n = 0 := by
      by_contra hne
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      rw [abs_mul, abs_of_pos hℓ] at hnl
      have hmul : ℓ ≤ |(n : ℝ)| * ℓ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1 hℓ.le
      exact (not_lt_of_ge hmul) hnl
    subst hn0
    exact Prod.ext h1 (by simpa only [Int.cast_zero, zero_mul, add_zero] using hn.symm)
  obtain ⟨Φ, hs, ht, hΦ⟩ := hf1.exists_partialDiffeomorph_of_injOn Metric.isOpen_ball
    ⟨(z, 0), mem_ball_self hε⟩ hinj
  have hmet : ∀ x ∈ Φ.source, ∀ v w : TangentSpace IC x, slimSphereMetric.inner x v w =
      (loopMetric ℓ hℓ).inner (Φ.toPartialEquiv x) (mfderiv IC IC Φ.toPartialEquiv x v)
        (mfderiv IC IC Φ.toPartialEquiv x w) := by
    intro x _ v w
    have hfun : (Φ.toPartialEquiv : sphereCylinder → SphereLoop) = loopCoverS ℓ a := hΦ
    rw [hfun]
    exact (loopCoverS_inner ℓ a hℓ x v w).symm
  have hvol := Integral.Measure.riemannianVolumeMeasure_image_of_partialIsometry
    slimSphereMetric (loopMetric ℓ hℓ) Φ hmet (A := U) Metric.isOpen_ball.measurableSet
    (by rw [hs])
  have hfun : (Φ.toPartialEquiv : sphereCylinder → SphereLoop) = loopCoverS ℓ a := hΦ
  rw [hfun] at hvol
  rw [hvol]
  refine MeasureTheory.measure_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  have hd := loopDist_le_cylS ℓ a hℓ x (z, 0)
  change riemannianEDistOf (loopMetric ℓ hℓ) (loopCoverS ℓ a (z, 0))
    (loopCoverS ℓ a x) < ENNReal.ofReal ε
  have hx' : dist x (z, 0) < ε := hx
  rw [riemannianEDistOf_comm]
  have hne := riemannianEDistOf_ne_top (loopMetric ℓ hℓ) (loopCoverS ℓ a x)
    (loopCoverS ℓ a (z, 0))
  rw [← ENNReal.ofReal_toReal hne]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (lt_of_le_of_lt hd hx')

theorem exists_loop_volume {ε : ℝ} (hε : 0 < ε) (z : S2) :
    ∃ w : ℝ, 0 < w ∧ ∀ (ℓ a : ℝ) (hℓ : 0 < ℓ), 2 * ε ≤ ℓ →
      ENNReal.ofReal w ≤
        Integral.Measure.riemannianVolumeMeasure IC SphereLoop (loopMetric ℓ hℓ)
          {y | riemannianEDistOf (loopMetric ℓ hℓ) (loopCoverS ℓ a (z, 0)) y <
            ENNReal.ofReal ε} := by
  have hpos : MeasureTheory.Measure.IsOpenPosMeasure
      (Integral.Measure.riemannianVolumeMeasure IC sphereCylinder slimSphereMetric) :=
    Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure slimSphereMetric
  have h0 : 0 < Integral.Measure.riemannianVolumeMeasure IC sphereCylinder slimSphereMetric
      (Metric.ball ((z, 0) : sphereCylinder) ε) :=
    Metric.isOpen_ball.measure_pos _ ⟨(z, 0), mem_ball_self hε⟩
  obtain ⟨w, hw, hwμ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h0
  refine ⟨(w : ℝ), by exact_mod_cast hw, fun ℓ a hℓ h2 => ?_⟩
  exact (by simpa using hwμ.le : ENNReal.ofReal (w : ℝ) ≤ _).trans
    (loopVolume_ge_cyl ℓ a hℓ hε h2 z)

end DifferentialGeometry.Geometry.Collapse

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.TimeJetFields
public import DifferentialGeometry.Geometry.Metric.Variation.ParabolicScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Inequality
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.NhdsWithin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance mixedScalingC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem mixedCurvatureTensor_curvatureNormalizedSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : s ≤ 0) (x : M) :
    Evolution.Curvature.mixedCurvatureTensor (curvatureNormalizedSolution S t₀ Q hQ) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q s x =
      (Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q s) x := by
  have ht₀b : t₀ ≤ b := by simpa only [hcarrier, mem_Iic] using ht₀
  have htime (u : ℝ) (hu : u ≤ 0) : parabolicTime t₀ Q u ≤ b :=
    (add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hu hQ.le)).trans ht₀b
  obtain ⟨A, hA⟩ := Evolution.Curvature.exists_ancient_mixed_curvature_fields S hS hcarrier hregular p
  have hdiff (j : ℕ) (u : ℝ) (hu : u ≤ b) :
      DifferentiableWithinAt ℝ (fun v => Evolution.Curvature.mixedCurvatureTensor S D p j v x) (Iic b) u := by
    exact ((hA j u hu x).2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun v hv => (hA j v hv x).1.symm) (hA j u hu x).1.symm).differentiableWithinAt
  induction q generalizing s with
  | zero =>
      simp only [Evolution.Curvature.mixedCurvatureTensor_zero, pow_zero, mul_one]
      have hrestrict : DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (curvatureNormalizedSolution S t₀ Q hQ) s p =
          DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (parabolicSolution S t₀ Q hQ) s p := by
        rw [DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov, DifferentialGeometry.Geometry.Metric.Family.nablaKRm_eq_iterCov]
        rfl
      rw [hrestrict]
      rw [parabolicNablaKRm04Field]
      rfl
  | succ q ih =>
      let T := curvatureNormalizedSolution S t₀ Q hQ
      have heq : (fun u => Evolution.Curvature.mixedCurvatureTensor T (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q u x) =ᶠ[𝓝[Iic 0] s]
          (fun u => (Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q u) x) :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun u hu => ih hu
      have hpoint := ih hs
      have hderiv := heq.derivWithin_eq hpoint
      change DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin T.metric (Iic 0)
          (fun u => Evolution.Curvature.mixedCurvatureTensor T (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q u x) s = _
      rw [DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin]
      erw [hderiv]
      rw [hpoint]
      change DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin
          (fun u => scaleMetric Q hQ (S.metric (t₀ + u / Q))) (Iic 0)
          (fun u => (Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (t₀ + u / Q) x) s = _
      rw [DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin_parabolic S.metric
        (fun u => Evolution.Curvature.mixedCurvatureTensor S D p q u x) hQ ht₀b hs
        (Q * Q⁻¹ ^ q) (hdiff q (parabolicTime t₀ Q s) (htime s hs))]
      have hc : (Q * Q⁻¹ ^ q) * Q⁻¹ = Q * Q⁻¹ ^ (q + 1) := by
        rw [pow_succ, mul_assoc]
      rw [hc]
      simp only [Evolution.Curvature.mixedCurvatureTensor, DifferentialGeometry.Geometry.Metric.Variation.iteratedMetricTimeDerivWithin_succ,
        DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin, hcarrier, parabolicTime]

theorem mixedCurvatureNormSq_curvatureNormalizedSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : s ≤ 0) (x : M) :
    normSq0S (I := I) ((curvatureNormalizedSolution S t₀ Q hQ).metric s)
        x (4 + p) (Evolution.Curvature.mixedCurvatureTensor (curvatureNormalizedSolution S t₀ Q hQ) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q s x) =
      Q⁻¹ ^ (2 + p + 2 * q) * normSq0S (I := I) (S.metric (parabolicTime t₀ Q s))
        x (4 + p) (Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q s) x) := by
  rw [mixedCurvatureTensor_curvatureNormalizedSolution S hS hcarrier hregular
    t₀ Q hQ ht₀ p q hs x]
  change normSq0S (scaleMetric Q hQ (S.metric (parabolicTime t₀ Q s))) x (4 + p)
    ((Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q s) x) = _
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_scale, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul, ← mul_assoc]
  congr 1
  have hexp : 4 + p = 2 + (2 + p) := by omega
  calc
    Q⁻¹ ^ (4 + p) * (Q * Q⁻¹ ^ q) ^ 2 =
        (Q⁻¹ ^ 2 * Q ^ 2) * (Q⁻¹ ^ (2 + p) * Q⁻¹ ^ (q * 2)) := by
      rw [hexp, pow_add, mul_pow, pow_mul]
      ring
    _ = Q⁻¹ ^ (2 + p + 2 * q) := by
      rw [← mul_pow, inv_mul_cancel₀ hQ.ne', one_pow, one_mul, ← pow_add]
      congr 1
      omega

theorem mixedCurvatureNorm_curvatureNormalizedSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : s ≤ 0) (x : M) :
    Evolution.Curvature.mixedCurvatureNorm (curvatureNormalizedSolution S t₀ Q hQ) (DifferentialGeometry.Geometry.Neck.ancientTimeInterval) p q s x =
      Q ^ (-(1 : ℝ) - (p : ℝ) / 2 - (q : ℝ)) *
        Evolution.Curvature.mixedCurvatureNorm S D p q (parabolicTime t₀ Q s) x := by
  unfold Evolution.Curvature.mixedCurvatureNorm
  rw [mixedCurvatureNormSq_curvatureNormalizedSolution S hS hcarrier hregular
    t₀ Q hQ ht₀ p q hs x, Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hQ.le) _)]
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (inv_nonneg.mpr hQ.le), ← Real.rpow_neg_eq_inv_rpow]
  congr 1
  push_cast
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

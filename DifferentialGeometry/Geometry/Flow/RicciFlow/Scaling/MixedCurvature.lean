module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DifferentialGeometry.Geometry.Metric.Variation.ParabolicScaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedCurvatureTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetPolynomialsTimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.Inequality
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.MonoidAlgebra.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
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
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Module.PerfectSpace
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Scaling

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance mixedParabolicC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem mixedCurvatureTensor_parabolicSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : parabolicTime t₀ Q s ∈ D.regular) (x : M) :
    Evolution.Curvature.mixedCurvatureTensor (parabolicSolution S t₀ Q hQ) (DifferentialGeometry.RicciFlow.parabolicInterval D t₀ Q ht₀) p q s x =
      (Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q s) x := by
  have hdiff (j : ℕ) (v : ℝ) (hv : v ∈ D.regular) :
      DifferentiableAt ℝ (fun u => Evolution.Curvature.mixedCurvatureTensor S D p j u x) v := by
    obtain ⟨P, hP⟩ := Evolution.Curvature.exists_mixed_curvature_jet_polynomials (Module.finrank ℝ E) p j
    exact (hP S hS v hv x (Module.finBasis ℝ (TangentSpace I x))).1
  induction q generalizing s with
  | zero =>
      simp only [Evolution.Curvature.mixedCurvatureTensor_zero, pow_zero, mul_one]
      rw [parabolicNablaKRm04Field]
      rfl
  | succ q ih =>
      let T := parabolicSolution S t₀ Q hQ
      let D' := parabolicInterval D t₀ Q ht₀
      have hs' : s ∈ D'.regular := hs
      have heq : (fun u => Evolution.Curvature.mixedCurvatureTensor T (DifferentialGeometry.RicciFlow.parabolicInterval D t₀ Q ht₀) p q u x) =ᶠ[𝓝 s]
          (fun u => (Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q u) x) := by
        filter_upwards [D'.regular_isOpen.mem_nhds hs'] with u hu
        exact ih hu
      have hpoint := ih hs
      have hderiv := (heq.filter_mono (nhdsWithin_le_nhds (s := D'.carrier))).derivWithin_eq hpoint
      change DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin T.metric D'.carrier
          (fun u => Evolution.Curvature.mixedCurvatureTensor T (DifferentialGeometry.RicciFlow.parabolicInterval D t₀ Q ht₀) p q u x) s = _
      rw [DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin]
      erw [hderiv]
      rw [hpoint]
      change DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin
          (fun u => scaleMetric Q hQ (S.metric (t₀ + u / Q))) D'.carrier
          (fun u => (Q * Q⁻¹ ^ q) • Evolution.Curvature.mixedCurvatureTensor S D p q (t₀ + u / Q) x) s = _
      rw [DifferentialGeometry.Geometry.Metric.Variation.metricTimeDerivWithin_parabolic_of_mapsTo S.metric
        (fun u => Evolution.Curvature.mixedCurvatureTensor S D p q u x) hQ (Q * Q⁻¹ ^ q)
        (show MapsTo (fun u : ℝ => t₀ + u / Q) D'.carrier D.carrier from fun _ hu => hu)
        (uniqueDiffWithinAt_of_mem_nhds (D'.regular_mem_nhds hs'))
        (hdiff q (parabolicTime t₀ Q s) hs).differentiableWithinAt]
      have hc : (Q * Q⁻¹ ^ q) * Q⁻¹ = Q * Q⁻¹ ^ (q + 1) := by
        rw [pow_succ, mul_assoc]
      rw [hc]
      rfl

theorem mixedCurvatureNormSq_parabolicSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : parabolicTime t₀ Q s ∈ D.regular) (x : M) :
    normSq0S (I := I) ((parabolicSolution S t₀ Q hQ).metric s)
        x (4 + p) (Evolution.Curvature.mixedCurvatureTensor (parabolicSolution S t₀ Q hQ) (DifferentialGeometry.RicciFlow.parabolicInterval D t₀ Q ht₀) p q s x) =
      Q⁻¹ ^ (2 + p + 2 * q) * normSq0S (I := I) (S.metric (parabolicTime t₀ Q s))
        x (4 + p) (Evolution.Curvature.mixedCurvatureTensor S D p q (parabolicTime t₀ Q s) x) := by
  rw [mixedCurvatureTensor_parabolicSolution S hS t₀ Q hQ ht₀ p q hs x]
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

theorem mixedCurvatureNorm_parabolicSolution
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (t₀ Q : ℝ) (hQ : 0 < Q) (ht₀ : t₀ ∈ D.carrier)
    (p q : ℕ) {s : ℝ} (hs : parabolicTime t₀ Q s ∈ D.regular) (x : M) :
    Evolution.Curvature.mixedCurvatureNorm (parabolicSolution S t₀ Q hQ) (DifferentialGeometry.RicciFlow.parabolicInterval D t₀ Q ht₀) p q s x =
      Q ^ (-(1 : ℝ) - (p : ℝ) / 2 - (q : ℝ)) *
        Evolution.Curvature.mixedCurvatureNorm S D p q (parabolicTime t₀ Q s) x := by
  unfold Evolution.Curvature.mixedCurvatureNorm
  rw [mixedCurvatureNormSq_parabolicSolution S hS t₀ Q hQ ht₀ p q hs x,
    Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hQ.le) _)]
  congr 1
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (inv_nonneg.mpr hQ.le), ← Real.rpow_neg_eq_inv_rpow]
  congr 1
  push_cast
  ring

end DifferentialGeometry.RicciFlow.Scaling

end

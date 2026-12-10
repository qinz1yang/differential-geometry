module

public import DifferentialGeometry.Geometry.Connection.Cylinder
public import DifferentialGeometry.Geometry.Curvature.ConformalScalarImprovement
public import DifferentialGeometry.Geometry.Curvature.ScalarRoundCylinder
public import DifferentialGeometry.Geometry.Neck.StandardCap.ConformalEstimates
public import DifferentialGeometry.Geometry.Metric.DerivativeENorm
public import DifferentialGeometry.Geometry.Operator.Restriction
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Neck
abbrev ScalarRounding.E3 := EuclideanSpace ℝ (Fin 3)
abbrev ScalarRounding.S2 := Metric.sphere (0 : ScalarRounding.E3) 1
abbrev ScalarRounding.cylinder := roundCylinderMetric (E := ScalarRounding.E3) (n := 2)
private abbrev sphereMetric := scaleMetric 2 (by norm_num) (roundMetric (E := ScalarRounding.E3) (n := 2))

def roundingCollar (A : ℝ) : TopologicalSpace.Opens (ScalarRounding.S2 × ℝ) :=
  ⟨{q | q.2 ∈ Ioo (-A) 0}, isOpen_Ioo.preimage continuous_snd⟩

abbrev roundingReference (A : ℝ) : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.CylinderModel (roundingCollar A) :=
  ScalarRounding.cylinder.restrictOpen (roundingCollar A)

theorem height_smooth (A : ℝ) :
    ContMDiff DifferentialGeometry.Geometry.Neck.CylinderModel 𝓘(ℝ) ∞ (fun y : roundingCollar A => (y : ScalarRounding.S2 × ℝ).2) :=
  contMDiff_snd.comp (contMDiff_subtype_val (I := DifferentialGeometry.Geometry.Neck.CylinderModel) (U := roundingCollar A))

def roundingMetric (A : ℝ) (h : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.CylinderModel (roundingCollar A)) :
    SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.CylinderModel (roundingCollar A) :=
  conformalMetricOfContDiff h (fun y : roundingCollar A => StandardCap.conformalFactor (y : ScalarRounding.S2 × ℝ).2)
    (StandardCap.contDiff_conformalFactor.contMDiff.comp (height_smooth A))

private theorem height_gradient_unit (A : ℝ) (x : roundingCollar A) :
    (roundingReference A).inner x
      (gradFun (roundingReference A) (fun y : roundingCollar A => (y : ScalarRounding.S2 × ℝ).2) x)
      (gradFun (roundingReference A) (fun y : roundingCollar A => (y : ScalarRounding.S2 × ℝ).2) x) = 1 := by
  have ht := gradFun_restrictOpen ScalarRounding.cylinder (roundingCollar A) Prod.snd x mdifferentiableAt_snd
  rw [mfderiv_subtype_val_apply] at ht
  have ha := gradFun_height_eq_cylinderAxis sphereMetric (x : ScalarRounding.S2 × ℝ)
  have hg : gradFun (roundingReference A) (fun y : roundingCollar A => (y : ScalarRounding.S2 × ℝ).2) x =
      cylinderAxis (I := 𝓡 2) (x : ScalarRounding.S2 × ℝ) := ht.trans ha
  change ScalarRounding.cylinder.inner (x : ScalarRounding.S2 × ℝ) _ _ = 1
  erw [hg]
  exact cylinderMetric_axis_unit sphereMetric (x : ScalarRounding.S2 × ℝ)

private theorem height_hessian_zero (A : ℝ) (x : roundingCollar A)
    (v w : TangentSpace DifferentialGeometry.Geometry.Neck.CylinderModel x) :
    hessFun (roundingReference A) (fun y : roundingCollar A => (y : ScalarRounding.S2 × ℝ).2) x v w = 0 := by
  apply (hessFun_restrictOpen_of_contMDiff ScalarRounding.cylinder (roundingCollar A) Prod.snd contMDiff_snd x v w).trans
  exact DifferentialGeometry.Geometry.Connection.hessFun_height_cylinderMetric sphereMetric
    (x : ScalarRounding.S2 × ℝ) _ _

theorem exists_scalar_rounding_collar {η : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 10) :
    ∃ A : ℝ, 0 < A ∧ 2 * A < 1 / 2 ∧
      (∀ z ∈ Ioo (-A) 0,
        StandardCap.conformalFactor z < 0 ∧ 0 < deriv StandardCap.conformalFactor z ∧
          deriv (deriv StandardCap.conformalFactor) z < 0 ∧
          max |StandardCap.conformalFactor z| |deriv StandardCap.conformalFactor z| ≤
            η * (-deriv (deriv StandardCap.conformalFactor) z)) ∧
      intervalDerivativeNorm StandardCap.contDiff_conformalFactor 2 (-A) 0 < η ∧
      ∀ h : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.CylinderModel (roundingCollar A),
        metricDerivENormSupOn univ 2 h (roundingReference A) (roundingReference A) <
          ENNReal.ofReal (1 / 10000 : ℝ) →
        ∀ x : roundingCollar A,
          metricScalarAt h x + 2 * (-deriv (deriv StandardCap.conformalFactor) (x : ScalarRounding.S2 × ℝ).2) ≤
            metricScalarAt (roundingMetric A h) x := by
  obtain ⟨A, hA, hAsmall, _, hprofile, hnorm⟩ := StandardCap.exists_conformal_collar hη
  refine ⟨A, hA, hAsmall, hprofile, hnorm, ?_⟩
  intro h hclose x
  have hj (k : ℕ) (hk : k ≤ 2) :
      metricDerivNorm k h (roundingReference A) (roundingReference A) x ≤ 1 / 10000 :=
    (metricDerivNorm_lt_of_sup_lt univ 2 h (roundingReference A) (roundingReference A)
      hclose hk (mem_univ x)).le
  have hs := abs_scalar_curvature_restricted_roundCylinder_sub_one_le
    (roundingCollar A) h x (1 / 10000) (by norm_num) hj
  have hR : 0 ≤ metricScalarAt h x := by
    have hh := (abs_le.mp hs).1
    linarith
  obtain ⟨hF, hp, hD, hrel⟩ := hprofile (x : ScalarRounding.S2 × ℝ).2 x.property
  have hpD : |deriv StandardCap.conformalFactor (x : ScalarRounding.S2 × ℝ).2| ≤
      (1 / 10 : ℝ) * (-deriv (deriv StandardCap.conformalFactor) (x : ScalarRounding.S2 × ℝ).2) :=
    ((le_max_right _ _).trans hrel).trans
      (mul_le_mul_of_nonneg_right hηsmall (neg_nonneg.mpr hD.le))
  have hpabs : |deriv StandardCap.conformalFactor (x : ScalarRounding.S2 × ℝ).2| ≤ 1 / 10 := by
    have hh := norm_iteratedDeriv_le_intervalDerivativeNorm StandardCap.contDiff_conformalFactor
      (m := 2) (j := 1) (by norm_num)
      (show (x : ScalarRounding.S2 × ℝ).2 ∈ Icc (-A) 0 from ⟨x.property.1.le, x.property.2.le⟩)
    rw [iteratedDeriv_one, Real.norm_eq_abs] at hh
    exact (hh.trans hnorm.le).trans hηsmall
  have hp1 : |deriv StandardCap.conformalFactor (x : ScalarRounding.S2 × ℝ).2| ≤
      -deriv (deriv StandardCap.conformalFactor) (x : ScalarRounding.S2 × ℝ).2 := by linarith
  have hp2 : (deriv StandardCap.conformalFactor (x : ScalarRounding.S2 × ℝ).2) ^ 2 ≤
      -deriv (deriv StandardCap.conformalFactor) (x : ScalarRounding.S2 × ℝ).2 / 100 := by
    have hh := mul_le_mul hpabs hpD (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    nlinarith [sq_abs (deriv StandardCap.conformalFactor (x : ScalarRounding.S2 × ℝ).2)]
  exact scalar_conformal_improvement_of_parallel_unit_gradient
    (roundingReference A) h (fun y : roundingCollar A => (y : ScalarRounding.S2 × ℝ).2) (height_smooth A)
    StandardCap.conformalFactor StandardCap.contDiff_conformalFactor (by simp) x (1 / 10000) (by norm_num)
    (fun k hk => hj k (hk.trans (by norm_num))) (height_gradient_unit A x)
    (height_hessian_zero A x) hR hF.le hp1 hp2

end DifferentialGeometry.Geometry.Neck

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Analysis.Calculus.ConformalCoordinate
public import DifferentialGeometry.Geometry.Neck.StandardCapMetric
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.Geometry.Neck.StandardCap

universe u

def standardCapL : ℝ := standardCapShift + 1

theorem standardCapL_eq_transitionEnd :
    standardCapL = DifferentialGeometry.RicciFlow.StandardCap.transitionEnd := rfl

theorem standardCapL_pos : 0 < standardCapL := by
  rw [standardCapL_eq_transitionEnd]
  exact DifferentialGeometry.RicciFlow.StandardCap.transitionEnd_pos

theorem standardCapRho_eq_expNegInvGlue (r : ℝ) : standardCapRho r = expNegInvGlue r := by
  by_cases hr : r ≤ 0
  · simp [standardCapRho, expNegInvGlue, hr]
  · simp only [standardCapRho, expNegInvGlue, ite_eq_right hr]
    congr 1
    ring

theorem standardCapEta_eq_smoothTransition (x : ℝ) :
    standardCapEta x = Real.smoothTransition (1 - x) := by
  simp only [standardCapEta, Real.smoothTransition, standardCapRho_eq_expNegInvGlue,
    sub_sub_cancel]
  rw [add_comm]

theorem standardCapAngle_eq_angle (r : ℝ) :
    standardCapAngle r = DifferentialGeometry.RicciFlow.StandardCap.angle r := by
  have h1 : (∫ u in (0 : ℝ)..r, standardCapEta (u - standardCapShift)) =
      (∫ u in (0 : ℝ)..r,
        Real.smoothTransition
          (DifferentialGeometry.RicciFlow.StandardCap.transitionEnd - u)) := by
    apply intervalIntegral.integral_congr
    intro u _
    change standardCapEta (u - standardCapShift) =
      Real.smoothTransition
        (DifferentialGeometry.RicciFlow.StandardCap.transitionEnd - u)
    rw [standardCapEta_eq_smoothTransition]
    congr 1
    simp only [standardCapShift,
      RicciFlow.Surgery.Topology.standardCapShift,
      DifferentialGeometry.RicciFlow.StandardCap.transitionEnd]
    ring
  simp only [standardCapAngle, DifferentialGeometry.RicciFlow.StandardCap.angle, one_div]
  rw [h1]

theorem standardCapWarp_eq_warpingFunction (r : ℝ) :
    standardCapWarp r = DifferentialGeometry.RicciFlow.StandardCap.warpingFunction r := by
  simp only [standardCapWarp, DifferentialGeometry.RicciFlow.StandardCap.warpingFunction,
    standardCapAngle_eq_angle]

theorem exists_unique_standardCapMetric :
    ∃! g : SmoothRiemannianMetric ThreeModel ThreeSpace,
      ∀ x v w : ThreeSpace, g.inner x v w = standardCapInner x v w := by
  have hinner : ∀ (x v w : ThreeSpace),
      (StandardCap.metric).inner x v w =
        standardCapInner x v w := by
    intro x v w
    by_cases hx : x = 0
    · subst x
      rw [StandardCap.metric_inner_zero, standardCapInner,
        ite_eq_left rfl]
    · rw [StandardCap.metric_inner_of_ne_zero hx,
        standardCapInner, ite_eq_right hx]
      rw [DifferentialGeometry.Geometry.Riemannian.radialBilinearField_apply]
      simp only [standardCapWarp_eq_warpingFunction]
      field_simp
  exact ⟨StandardCap.metric, hinner, fun g' hg' =>
    SmoothRiemannianMetric.ext_inner fun x v w => (hg' x v w).trans (hinner x v w).symm⟩

def standardCapMetric : SmoothRiemannianMetric ThreeModel ThreeSpace :=
  Classical.choose exists_unique_standardCapMetric

theorem standardCapMetric_inner (x v w : ThreeSpace) :
    standardCapMetric.inner x v w = standardCapInner x v w :=
  (Classical.choose_spec exists_unique_standardCapMetric).1 x v w

def standardCapConformalCoordinate (r : Ioi (0 : ℝ)) : ℝ :=
  ∫ u in standardCapL..r.1, Real.sqrt 2 / standardCapWarp u

theorem standardCapConformalCoordinate_eq_conformalCoordinate (r : Ioi (0 : ℝ)) :
    standardCapConformalCoordinate r =
      DifferentialGeometry.Geometry.Coordinates.conformalCoordinate r.1 := by
  simp only [standardCapConformalCoordinate,
    DifferentialGeometry.Geometry.Coordinates.conformalCoordinate, standardCapL,
    standardCapShift, DifferentialGeometry.RicciFlow.StandardCap.transitionEnd,
    RicciFlow.Surgery.Topology.standardCapShift, div_eq_mul_inv]
  simp only [standardCapWarp_eq_warpingFunction]
  rw [intervalIntegral.integral_const_mul]

theorem standardCapConformalCoordinate_bijective :
    Function.Bijective standardCapConformalCoordinate := by
  constructor
  · intro a b hab
    apply Subtype.ext
    rw [standardCapConformalCoordinate_eq_conformalCoordinate a,
      standardCapConformalCoordinate_eq_conformalCoordinate b] at hab
    exact DifferentialGeometry.Geometry.Coordinates.strictMonoOn_conformalCoordinate.injOn
      a.2 b.2 hab
  · intro y
    refine ⟨⟨DifferentialGeometry.Geometry.Coordinates.conformalRadius y,
      DifferentialGeometry.Geometry.Coordinates.conformalRadius_pos y⟩, ?_⟩
    rw [standardCapConformalCoordinate_eq_conformalCoordinate,
      DifferentialGeometry.Geometry.Coordinates.conformalCoordinate_conformalRadius]

def standardCapRadiusOfZ (z : ℝ) : ℝ :=
  (Function.invFun standardCapConformalCoordinate z).1

theorem standardCapRadiusOfZ_eq_conformalRadius (z : ℝ) :
    standardCapRadiusOfZ z = DifferentialGeometry.Geometry.Coordinates.conformalRadius z := by
  let r : Ioi (0 : ℝ) :=
    ⟨DifferentialGeometry.Geometry.Coordinates.conformalRadius z,
      DifferentialGeometry.Geometry.Coordinates.conformalRadius_pos z⟩
  have hr : standardCapConformalCoordinate r = z := by
    rw [standardCapConformalCoordinate_eq_conformalCoordinate]
    exact DifferentialGeometry.Geometry.Coordinates.conformalCoordinate_conformalRadius z
  have he : Function.invFun standardCapConformalCoordinate z = r := by
    apply standardCapConformalCoordinate_bijective.injective
    rw [Function.rightInverse_invFun standardCapConformalCoordinate_bijective.surjective, hr]
  exact congrArg Subtype.val he

end DifferentialGeometry.Geometry.Neck.StandardCap

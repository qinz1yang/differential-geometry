module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.PlanarJordan.AmbientExtension
public import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
public import DifferentialGeometry.Topology.PlanarJordan.Transport

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Metric Schoenflies DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan
namespace DifferentialGeometry.RicciFlow.LongTime

def planeHomeo : ℂ ≃ₜ Plane := Complex.orthonormalBasisOneI.repr.toHomeomorph

theorem planeHomeo_norm (z : ℂ) : ‖planeHomeo z‖ = ‖z‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map z

theorem planeHomeo_zero : planeHomeo 0 = 0 :=
  map_zero Complex.orthonormalBasisOneI.repr

theorem planeHomeo_symm_ne_zero {x : Plane} (hx : x ≠ 0) : planeHomeo.symm x ≠ 0 := by
  intro h
  apply hx
  rw [← planeHomeo.apply_symm_apply x, h, planeHomeo_zero]

theorem isJordanCurve_sphere {r : ℝ} (hr : 0 < r) : IsJordanCurve (sphere (0 : Plane) r) := by
  have hJ : IsJordanCurve (sphere (0 : Plane) 1) := by
    simpa only [Subtype.range_coe] using isJordanCurve_range_of_isEmbedding_circle
      (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : sphere (0 : Plane) 1 → Plane))
  let s : Plane ≃ₜ Plane := Homeomorph.smulOfNeZero r hr.ne'
  have hs : s '' sphere (0 : Plane) 1 = sphere 0 r := by
    change (r • ·) '' sphere (0 : Plane) 1 = sphere 0 r
    rw [image_smul, smul_sphere' hr.ne']
    simp [abs_of_pos hr]
  exact hs ▸ isJordanCurve_image s hJ

theorem inside_sphere {r : ℝ} (hr : 0 < r) : inside (sphere (0 : Plane) r) = ball 0 r := by
  have hfr := frontier_closedBall (0 : Plane) hr.ne'
  have hi : (interior (closedBall (0 : Plane) r)).Nonempty := by
    rw [interior_closedBall (0 : Plane) hr.ne']
    exact nonempty_ball.mpr hr
  have hh := interior_eq_inside_frontier_of_isCompact
    (isCompact_closedBall (0 : Plane) r) (hfr.symm ▸ isJordanCurve_sphere hr) hi
  simpa only [hfr, interior_closedBall (0 : Plane) hr.ne'] using hh.symm

theorem closure_inside_sphere {r : ℝ} (hr : 0 < r) :
    closure (inside (sphere (0 : Plane) r)) = closedBall 0 r := by
  rw [inside_sphere hr, closure_ball (0 : Plane) hr.ne']

theorem unit_mem {z : ℂ} (hz : z ≠ 0) : z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  change z / (‖z‖ : ℂ) ∈ sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr hz)

def dirOf (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), unit_mem hz⟩

theorem coe_dirOf {z : ℂ} (hz : z ≠ 0) : (dirOf z : ℂ) = z / (‖z‖ : ℂ) := by
  simp [dirOf, hz]

theorem dirOf_mul {r : ℝ} (hr : 0 < r) (c : Circle) : dirOf ((r : ℂ) * c) = c := by
  have hne : (r : ℂ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') c.coe_ne_zero
  apply Circle.ext
  rw [coe_dirOf hne, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le]
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp

theorem continuous_dirOf_comp {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) : Continuous (fun x => dirOf (f x)) := by
  have : (fun x => dirOf (f x)) = fun x =>
      (⟨f x / (‖f x‖ : ℂ), unit_mem (h0 x)⟩ : Circle) := by
    funext x
    apply Circle.ext
    rw [coe_dirOf (h0 x)]
  rw [this]
  refine Continuous.subtype_mk ?_ _
  exact hf.div (Complex.continuous_ofReal.comp hf.norm) (fun x => by
    exact_mod_cast norm_ne_zero_iff.mpr (h0 x))

end DifferentialGeometry.RicciFlow.LongTime

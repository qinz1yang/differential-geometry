module

public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

public section

set_option autoImplicit false
noncomputable section
open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold
universe u

@[expose] def pairCoordinates : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] ℂ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
      invFun := fun z => !₂[z.1.re, z.1.im, z.2.re, z.2.im]
      map_add' := fun x y => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
      map_smul' := fun c x => by
        refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
      left_inv := fun x => by ext i; fin_cases i <;> simp
      right_inv := fun z => by ext <;> simp }

theorem pairCoordinates_apply (x : EuclideanSpace ℝ (Fin 4)) :
    pairCoordinates x = (⟨x 0, x 1⟩, ⟨x 2, x 3⟩) := rfl

theorem norm_sq_eq_pairCoordinates (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = ‖(pairCoordinates x).1‖ ^ 2 + ‖(pairCoordinates x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    pairCoordinates_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

abbrev SphereCarrier : Type u := standardThreeSphereLift.{u}.Carrier

theorem secondCountableTopology_sphereCarrier : SecondCountableTopology SphereCarrier.{u} :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) _

instance instSecondCountableTopologySphereCarrier : SecondCountableTopology SphereCarrier.{u} :=
  secondCountableTopology_sphereCarrier

@[expose] def sphereDownPoint (p : SphereCarrier.{u}) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  standardThreeSphereLiftDiffeomorph.{u}.symm p

@[expose] def sphereDown (p : SphereCarrier.{u}) : EuclideanSpace ℝ (Fin 4) := (sphereDownPoint p : _)

theorem norm_sphereDown (p : SphereCarrier.{u}) : ‖sphereDown p‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (sphereDownPoint p).2

@[expose] def sphereFirst (p : SphereCarrier.{u}) : ℂ := (pairCoordinates (sphereDown p)).1

@[expose] def sphereSecond (p : SphereCarrier.{u}) : ℂ := (pairCoordinates (sphereDown p)).2

theorem norm_sphereFirst_sq_add (p : SphereCarrier.{u}) :
    ‖sphereFirst p‖ ^ 2 + ‖sphereSecond p‖ ^ 2 = 1 := by
  rw [sphereFirst, sphereSecond, ← norm_sq_eq_pairCoordinates, norm_sphereDown, one_pow]

theorem pairCoordinates_symm_mem_sphere {z w : ℂ} (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) :
    pairCoordinates.symm (z, w) ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖pairCoordinates.symm (z, w)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_pairCoordinates, ContinuousLinearEquiv.apply_symm_apply]
    exact h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

@[expose] def sphereOfPair (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) : SphereCarrier.{u} :=
  standardThreeSphereLiftDiffeomorph.{u}
    (⟨pairCoordinates.symm (z, w), pairCoordinates_symm_mem_sphere h⟩ :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

attribute [local instance 1001] EuclideanSpace.instFactEqNatFinrankFin finrank_real_complex_fact'

@[expose] def unitOfNe (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)⟩

@[expose] def unitOf (z : ℂ) : Circle := if hz : z = 0 then 1 else unitOfNe z hz

@[expose] def cliffordHeight (p : SphereCarrier.{u}) : ℝ := ‖sphereFirst p‖ ^ 2 - ‖sphereSecond p‖ ^ 2

@[expose] def sphereSwapMap (p : SphereCarrier.{u}) : SphereCarrier.{u} :=
  sphereOfPair (sphereSecond p) (sphereFirst p) (by rw [add_comm]; exact norm_sphereFirst_sq_add p)

@[expose] def seamClamp (s : ℝ) : ℝ := max (-1) (min 1 s)

theorem neg_one_le_seamClamp (s : ℝ) : -1 ≤ seamClamp s := le_max_left _ _

theorem seamClamp_le_one (s : ℝ) : seamClamp s ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

@[expose] def seamFirst (s : ℝ) : ℝ := √((1 + seamClamp s) / 2)

@[expose] def seamSecond (s : ℝ) : ℝ := √((1 - seamClamp s) / 2)

theorem seamFirst_sq (s : ℝ) : seamFirst s ^ 2 = (1 + seamClamp s) / 2 :=
  Real.sq_sqrt (by linarith [neg_one_le_seamClamp s])

theorem seamSecond_sq (s : ℝ) : seamSecond s ^ 2 = (1 - seamClamp s) / 2 :=
  Real.sq_sqrt (by linarith [seamClamp_le_one s])

theorem norm_seam_sq (s : ℝ) (v w : Circle) :
    ‖seamFirst s • (v : ℂ)‖ ^ 2 + ‖seamSecond s • (w : ℂ)‖ ^ 2 = 1 := by
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, seamFirst_sq, seamSecond_sq]
  ring

@[expose] def cliffordSeamMap (p : Torus × ℝ) : SphereCarrier.{u} :=
  sphereOfPair (seamFirst p.2 • (p.1.1 : ℂ)) (seamSecond p.2 • (p.1.2 : ℂ))
    (norm_seam_sq p.2 p.1.1 p.1.2)

@[expose] def cliffordSeamInv (p : SphereCarrier.{u}) : Torus × ℝ :=
  ((unitOf (sphereFirst p), unitOf (sphereSecond p)), cliffordHeight p)

@[expose] def cliffordSeamTarget : Set SphereCarrier.{u} := {p | sphereFirst p ≠ 0 ∧ sphereSecond p ≠ 0}

end DifferentialGeometry.Topology.ThreeManifold

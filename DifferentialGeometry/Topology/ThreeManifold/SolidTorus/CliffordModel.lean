module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Complex
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped ContDiff Topology Manifold Real

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance 1001] EuclideanSpace.instFactEqNatFinrankFin finrank_real_complex_fact'

def modelPlaneComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

def modelAngleScale (len : ℕ) : ℝ := 2 * π / (4 * len)

theorem modelAngleScale_pos {len : ℕ} (hlen : 0 < len) : 0 < modelAngleScale len := by
  unfold modelAngleScale
  have : (0 : ℝ) < len := Nat.cast_pos.mpr hlen
  positivity

theorem modelAngleScale_mul {len : ℕ} (hlen : 0 < len) :
    modelAngleScale len * (4 * len) = 2 * π := by
  unfold modelAngleScale
  have : (len : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hlen.ne'
  field_simp

def modelFirst (w : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (Real.sqrt 2)⁻¹ • modelPlaneComplex w

def modelSecond (len : ℕ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : ℂ :=
  (Real.sqrt (1 - ‖p.1‖ ^ 2 / 2) : ℂ) * (Circle.exp (modelAngleScale len * p.2) : ℂ)

theorem norm_modelFirst_sq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖modelFirst w‖ ^ 2 = ‖w‖ ^ 2 / 2 := by
  rw [modelFirst, norm_smul, LinearIsometryEquiv.norm_map, mul_pow, norm_inv,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
  ring

theorem norm_modelSecond_sq (len : ℕ) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : ‖p.1‖ ^ 2 ≤ 2) :
    ‖modelSecond len p‖ ^ 2 = 1 - ‖p.1‖ ^ 2 / 2 := by
  rw [modelSecond, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]

theorem modelSphere_norm (len : ℕ) {p : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hp : ‖p.1‖ ^ 2 ≤ 2) :
    ‖modelFirst p.1‖ ^ 2 + ‖modelSecond len p‖ ^ 2 = 1 := by
  rw [norm_modelFirst_sq, norm_modelSecond_sq len hp]
  ring

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance 1001] EuclideanSpace.instFactEqNatFinrankFin finrank_real_complex_fact'

def cliffordParametrization (len : ℕ) (p : EuclideanSpace ℝ (Fin 2) × ℝ) : SphereCarrier.{u} :=
  if hp : ‖p.1‖ ^ 2 ≤ 2 then
    sphereOfPair (modelFirst p.1) (modelSecond len p) (modelSphere_norm len hp)
  else sphereOfPair 1 0 (by simp)

theorem cliffordParametrization_of_le (len : ℕ) {p : (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : ‖p.1‖ ^ 2 ≤ 2) :
    cliffordParametrization.{u} len p = sphereOfPair (modelFirst p.1) (modelSecond len p)
      (modelSphere_norm len hp) := by
  rw [cliffordParametrization, dite_eq_left hp]

theorem sphereFirst_cliffordParametrization (len : ℕ) {p : (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : ‖p.1‖ ^ 2 ≤ 2) :
    sphereFirst (cliffordParametrization.{u} len p) = modelFirst p.1 := by
  rw [cliffordParametrization_of_le len hp, sphereFirst_sphereOfPair]

theorem sphereSecond_cliffordParametrization (len : ℕ) {p : (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : ‖p.1‖ ^ 2 ≤ 2) :
    sphereSecond (cliffordParametrization.{u} len p) = modelSecond len p := by
  rw [cliffordParametrization_of_le len hp, sphereSecond_sphereOfPair]

theorem cliffordHeight_cliffordParametrization (len : ℕ) {p : (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : ‖p.1‖ ^ 2 ≤ 2) :
    cliffordHeight (cliffordParametrization.{u} len p) = ‖p.1‖ ^ 2 - 1 := by
  rw [cliffordHeight, sphereFirst_cliffordParametrization len hp,
    sphereSecond_cliffordParametrization len hp, norm_modelFirst_sq,
    norm_modelSecond_sq len hp]
  ring

theorem cliffordParametrization_mem_solidTorusSet_iff (len : ℕ)
    {p : (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : ‖p.1‖ ^ 2 ≤ 2) :
    cliffordParametrization.{u} len p ∈ solidTorusSet.{u} ↔ ‖p.1‖ ≤ 1 := by
  change cliffordHeight (cliffordParametrization.{u} len p) ≤ 0 ↔ _
  rw [cliffordHeight_cliffordParametrization len hp, sub_nonpos, sq_le_one_iff₀ (norm_nonneg _)]

theorem cliffordParametrization_add_period {len : ℕ} (hlen : 0 < len)
    (p : (EuclideanSpace ℝ (Fin 2) × ℝ)) (m : ℤ) :
    cliffordParametrization.{u} len (p.1, p.2 + 4 * len * m) = cliffordParametrization.{u} len p := by
  by_cases hp : ‖p.1‖ ^ 2 ≤ 2
  · have he : Circle.exp (modelAngleScale len * (p.2 + 4 * len * m)) =
        Circle.exp (modelAngleScale len * p.2) := by
      rw [Circle.exp_eq_exp]
      refine ⟨m, ?_⟩
      rw [mul_add, show modelAngleScale len * (4 * len * m) = m * (modelAngleScale len * (4 * len))
        by ring, modelAngleScale_mul hlen]
    apply sphere_ext
    · rw [sphereFirst_cliffordParametrization len (p := (p.1, p.2 + 4 * len * m)) hp,
        sphereFirst_cliffordParametrization len hp]
    · rw [sphereSecond_cliffordParametrization len (p := (p.1, p.2 + 4 * len * m)) hp,
        sphereSecond_cliffordParametrization len hp]
      simp only [modelSecond, he]
  · rw [cliffordParametrization, dite_eq_right hp, cliffordParametrization, dite_eq_right hp]

theorem cliffordParametrization_eq_iff {len : ℕ} (hlen : 0 < len)
    {p p' : (EuclideanSpace ℝ (Fin 2) × ℝ)} (hp : ‖p.1‖ ^ 2 < 2)
    (hp' : ‖p'.1‖ ^ 2 < 2) :
    cliffordParametrization.{u} len p = cliffordParametrization.{u} len p' ↔
      p.1 = p'.1 ∧ ∃ m : ℤ, p'.2 = p.2 + 4 * len * m := by
  constructor
  · intro h
    have h1 := congrArg sphereFirst h
    have h2 := congrArg sphereSecond h
    rw [sphereFirst_cliffordParametrization len hp.le, sphereFirst_cliffordParametrization len hp'.le] at h1
    rw [sphereSecond_cliffordParametrization len hp.le, sphereSecond_cliffordParametrization len hp'.le] at h2
    have hw : p.1 = p'.1 := by
      have := (smul_right_injective ℂ (inv_ne_zero (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
        |>.comp modelPlaneComplex.injective) h1
      exact this
    refine ⟨hw, ?_⟩
    simp only [modelSecond, hw] at h2
    have hr : (Real.sqrt (1 - ‖p'.1‖ ^ 2 / 2) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    have he := mul_left_cancel₀ hr h2
    have he' : Circle.exp (modelAngleScale len * p.2) = Circle.exp (modelAngleScale len * p'.2) :=
      Subtype.ext he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he'
    refine ⟨-m, ?_⟩
    have hk := modelAngleScale_mul hlen
    have hκ := modelAngleScale_pos hlen
    have : modelAngleScale len * (p'.2 - (p.2 + 4 * len * (-m : ℤ))) = 0 := by
      push_cast
      rw [← hk] at hm
      linear_combination (-1 : ℝ) * hm
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hκ.ne'
    · linarith
  · rintro ⟨hw, m, hm⟩
    have : p' = (p.1, p.2 + 4 * len * m) := Prod.ext hw.symm hm
    rw [this, cliffordParametrization_add_period hlen]

end DifferentialGeometry.Topology.ThreeManifold.SolidTorus

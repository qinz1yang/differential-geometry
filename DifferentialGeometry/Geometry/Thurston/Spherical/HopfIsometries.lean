module

public import DifferentialGeometry.Geometry.Thurston.SphericalScrew
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel

@[expose] public section

noncomputable section
open Set Complex
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold ComplexConjugate

namespace DifferentialGeometry.Geometry

def suQuat (α β : ℂ) : Quaternion ℝ := ⟨α.re, β.im, β.re, -α.im⟩

theorem suQuat_mem {α β : ℂ} (h : normSq α + normSq β = 1) :
    suQuat α β ∈ unitary (Quaternion ℝ) := by
  have hn : Quaternion.normSq (suQuat α β) = 1 := by
    rw [Quaternion.normSq_def']
    simp only [suQuat, normSq_apply] at h ⊢
    linear_combination h
  exact Unitary.mem_iff.mpr ⟨by rw [Quaternion.star_mul_self, hn]; rfl,
    by rw [Quaternion.self_mul_star, hn]; rfl⟩

def suLift (α β : ℂ) (h : normSq α + normSq β = 1) (s : ℝ) : S3Lift :=
  (⟨suQuat α β, suQuat_mem h⟩, Multiplicative.ofAdd s)

def hopfC (w₁ w₂ : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[w₁.re, w₁.im, w₂.re, w₂.im]

theorem s3Quat_hopfC (w₁ w₂ : ℂ) :
    s3Quat (hopfC w₁ w₂) = ⟨w₁.re, -w₂.im, w₂.re, -w₁.im⟩ := by
  ext <;> simp [hopfC]

theorem s3Act_suLift_hopfC {α β : ℂ} (h : normSq α + normSq β = 1) (s : ℝ) (w₁ w₂ : ℂ) :
    s3Act (suLift α β h s) (hopfC w₁ w₂) =
      hopfC ((α * w₁ - β * w₂) * exp (s * I)) ((conj β * w₁ + conj α * w₂) * exp (s * I)) := by
  apply s3Quat.injective
  rw [s3Act_apply, s3Quat_hopfC, s3Quat_hopfC]
  change suQuat α β * _ * s3FibreUnit s = _
  ext <;> simp [suQuat, s3FibreUnit, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] <;> ring

theorem hopfAmbient_eq (x : ModelCoordinates) :
    hopfAmbient x = hopfC (((Real.sqrt (stereoDenom x))⁻¹ : ℝ) * exp (x 2 * I))
      (((Real.sqrt (stereoDenom x))⁻¹ : ℝ) * (DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x * exp (x 2 * I))) := by
  ext i
  fin_cases i <;>
    simp [hopfAmbient, hopfFrame, hopfC, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem stereoDenom_ofPlane (w : ℂ) (t : ℝ) : stereoDenom (DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane w t) = 1 + normSq w := by
  rw [stereoDenom, normSq_apply]
  simp only [DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane]
  simp
  ring

theorem stereoDenom_moebius {α β : ℂ} (h : normSq α + normSq β = 1) {z : ℂ}
    (hq : α - β * z ≠ 0) (t : ℝ) :
    stereoDenom (DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane ((conj β + conj α * z) / (α - β * z)) t) =
      (1 + normSq z) / normSq (α - β * z) := by
  have hn : normSq (α - β * z) ≠ 0 := (normSq_pos.2 hq).ne'
  have key : normSq (α - β * z) + normSq (conj β + conj α * z) = 1 + normSq z := by
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, mul_re, mul_im, conj_re,
      conj_im] at h ⊢
    linear_combination (1 + z.re * z.re + z.im * z.im) * h
  rw [stereoDenom_ofPlane, normSq_div, eq_div_iff hn, add_mul, div_mul_cancel₀ _ hn, one_mul]
  linarith

theorem s3Diffeo_suLift_hopfParam {α β : ℂ} (h : normSq α + normSq β = 1) (s : ℝ)
    (x : ModelCoordinates) (hq : α - β * DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x ≠ 0) :
    s3Diffeo (suLift α β h s) (hopfParam x) =
      hopfParam (DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane ((conj β + conj α * DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x) / (α - β * DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x))
        (x 2 + s + arg (α - β * DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x))) := by
  set z := DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf x with hz
  set q := α - β * z with hqdef
  set y := DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane ((conj β + conj α * z) / q) (x 2 + s + arg q) with hy
  apply Subtype.ext
  change s3Act (suLift α β h s) (hopfAmbient x) = hopfAmbient y
  rw [hopfAmbient_eq, hopfAmbient_eq, s3Act_suLift_hopfC]
  have hD := stereoDenom_pos x
  have hnq : 0 < ‖q‖ := norm_pos_iff.2 hq
  have hsq : Real.sqrt (stereoDenom y) = Real.sqrt (stereoDenom x) / ‖q‖ := by
    rw [hy, stereoDenom_moebius h hq]
    have hx : stereoDenom x = 1 + normSq z := by
      simp [stereoDenom, hz, normSq_apply]
      ring
    rw [hx, Real.sqrt_div' _ (normSq_nonneg q)]
    rw [normSq_eq_norm_sq q, Real.sqrt_sq hnq.le]
  have hr : ((Real.sqrt (stereoDenom y))⁻¹ : ℝ) = ‖q‖ * (Real.sqrt (stereoDenom x))⁻¹ := by
    rw [hsq, inv_div, div_eq_mul_inv]
  have hy2 : y 2 = x 2 + s + arg q := by rw [hy, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.ofPlane_apply_two]
  have hpy : DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf y = (conj β + conj α * z) / q := by rw [hy, DifferentialGeometry.Topology.ThreeManifold.SolidTorus.planeOf_ofPlane]
  have hexp : exp ((y 2 : ℂ) * I) = exp ((x 2 : ℂ) * I) * exp ((s : ℂ) * I) * (q / ‖q‖) := by
    rw [hy2]
    have harg : exp ((arg q : ℂ) * I) = q / ‖q‖ := by
      have := norm_mul_exp_arg_mul_I q
      rw [eq_div_iff (ofReal_ne_zero.2 hnq.ne'), mul_comm]
      exact this
    rw [← harg, ← exp_add, ← exp_add]
    congr 1
    push_cast
    ring
  have hq' : (‖q‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hnq.ne'
  rw [hr, hpy, hexp]
  congr 1
  · push_cast
    field_simp
    rfl
  · push_cast
    field_simp
    rfl

end DifferentialGeometry.Geometry

set_option autoImplicit false

section
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

theorem exists_descend_hopfParam {M : Type*} (G : ModelCoordinates → M)
    (hper : ∀ (x : ModelCoordinates) (m : ℤ),
      G (x + fibreShift (2 * Real.pi * m)) = G x) :
    ∃ g : RoundThree → M, g ∘ hopfParam = G := by
  classical
  let g : RoundThree → M := fun u =>
    if h : ∃ x : ModelCoordinates, hopfParam x = u then G h.choose else G 0
  refine ⟨g, funext fun x => ?_⟩
  have hx : ∃ y : ModelCoordinates, hopfParam y = hopfParam x := ⟨x, rfl⟩
  dsimp [g]
  rw [dite_eq_left hx]
  obtain ⟨h0, h1, m, hm⟩ := (hopfParam_eq_hopfParam_iff hx.choose x).1 hx.choose_spec
  have hy : hx.choose = x + fibreShift (2 * Real.pi * (-m)) := by
    ext i
    fin_cases i
    · simpa [fibreShift] using h0
    · simpa [fibreShift] using h1
    · simp [fibreShift, hm]
  rw [hy]
  simpa using hper x (-m)

end DifferentialGeometry.Geometry

end

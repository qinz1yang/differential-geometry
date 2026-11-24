module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic
public import DifferentialGeometry.Analysis.Complex.ConformalJacobian
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Complex

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _x hx := (contDiffAt_inv ℝ hx).contMDiffAt

theorem contDiffAt_diskMoebius {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    ContDiffAt ℝ ∞ (diskMoebius a) z := by
  have h1 : ContDiffAt ℂ ∞ (fun w : ℂ => w - a) z := contDiffAt_id.sub contDiffAt_const
  have h2 : ContDiffAt ℂ ∞ (fun w : ℂ => 1 - conj a * w) z :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  exact (h1.div h2 h).restrict_scalars ℝ

theorem det_fderiv_diskMoebius_pos {a z : ℂ} (ha : normSq a ≠ 1) (h : 1 - conj a * z ≠ 0) :
    0 < (fderiv ℝ (diskMoebius a) z).det := by
  rw [det_fderiv_of_hasDerivAt (hasDerivAt_diskMoebius h)]
  apply normSq_pos.2
  apply div_ne_zero
  · intro h0
    apply ha
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  · exact pow_ne_zero 2 h


theorem contMDiff_diskAutomorphismCircle (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (diskAutomorphismCircle a η ha hη) := by
  have hden : ∀ t : Circle, 1 - conj a * (t : ℂ) ≠ 0 := fun t =>
    diskMoebius_denominator_ne_zero ha (Circle.norm_coe t).le
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t : Circle => diskMoebius a t) :=
    (contMDiff_coe_sphere.sub contMDiff_const).div₀
      (contMDiff_const.sub (contMDiff_const.mul contMDiff_coe_sphere)) hden
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t : Circle => η * diskMoebius a t) :=
    contMDiff_const.mul hd
  have hres := hg.codRestrict_sphere (n := 1) (fun t => by
    rw [mem_sphere_zero_iff_norm, norm_mul, hη, one_mul,
      norm_diskMoebius_eq_one ha (Circle.norm_coe t)])
  exact hres.congr (fun t => by
    apply Subtype.ext
    rw [coe_diskAutomorphismCircle_apply]
    rfl)

theorem contMDiff_diskAutomorphismCircle_symm (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    ContMDiff (𝓡 1) (𝓡 1) ∞ (diskAutomorphismCircle a η ha hη).symm := by
  have hden : ∀ t : Circle, 1 - conj (-a) * (conj η * (t : ℂ)) ≠ 0 := by
    intro t
    exact diskMoebius_denominator_ne_zero (by simpa using ha) (by
      rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul])
  have hd : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun t : Circle => diskMoebius (-a) (conj η * t)) :=
    ((contMDiff_const.mul contMDiff_coe_sphere).sub contMDiff_const).div₀
      (contMDiff_const.sub (contMDiff_const.mul
        (contMDiff_const.mul contMDiff_coe_sphere))) hden
  have hres := hd.codRestrict_sphere (n := 1) (fun t => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_diskMoebius_eq_one (by simpa using ha) (by
      rw [norm_mul, norm_conj, hη, Circle.norm_coe, one_mul]))
  exact hres.congr (fun t => by
    apply Subtype.ext
    change ((diskAutomorphismCircle a η ha hη).symm t : ℂ) =
      diskMoebius (-a) (conj η * t)
    rfl)

def diskAutomorphismCircleDiffeomorph (a η : ℂ) (ha : ‖a‖ < 1) (hη : ‖η‖ = 1) :
    Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle where
  toEquiv := (diskAutomorphismCircle a η ha hη).toEquiv
  contMDiff_toFun := contMDiff_diskAutomorphismCircle a η ha hη
  contMDiff_invFun := contMDiff_diskAutomorphismCircle_symm a η ha hη

@[simp] theorem coe_diskAutomorphismCircleDiffeomorph_apply (a η : ℂ) (ha : ‖a‖ < 1)
    (hη : ‖η‖ = 1) (z : Circle) :
    (diskAutomorphismCircleDiffeomorph a η ha hη z : ℂ) = η * diskMoebius a z := rfl

@[simp] theorem coe_diskAutomorphismCircleDiffeomorph_symm_apply (a η : ℂ) (ha : ‖a‖ < 1)
    (hη : ‖η‖ = 1) (z : Circle) :
    ((diskAutomorphismCircleDiffeomorph a η ha hη).symm z : ℂ) =
      diskMoebius (-a) (conj η * z) := rfl

theorem contMDiff_diskAutomorphismCircle_family (a : ℝ → ℂ) (η : ℝ → Circle)
    (ha : ∀ s, ‖a s‖ < 1) (hη : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ η)
    (haSmooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ a) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle =>
      diskAutomorphismCircleDiffeomorph (a q.1) (η q.1) (ha q.1) (Circle.norm_coe _) q.2) := by
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => (q.2 : ℂ)) :=
    (contMDiff_coe_sphere.comp contMDiff_snd)
  have hA : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => a q.1) := haSmooth.comp contMDiff_fst
  have hE : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => (η q.1 : ℂ)) :=
    contMDiff_coe_sphere.comp (hη.comp contMDiff_fst)
  have hden : ∀ q : ℝ × Circle, 1 - conj (a q.1) * (q.2 : ℂ) ≠ 0 := fun q =>
    diskMoebius_denominator_ne_zero (ha q.1) (Circle.norm_coe q.2).le
  have hd : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => diskMoebius (a q.1) q.2) :=
    (ht.sub hA).div₀
      (contMDiff_const.sub ((Complex.conjCLE.contDiff.contMDiff.comp hA).mul ht)) hden
  have hg : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => (η q.1 : ℂ) * diskMoebius (a q.1) q.2) :=
    hE.mul hd
  have hres := hg.codRestrict_sphere (n := 1) (fun q => by
    rw [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul,
      norm_diskMoebius_eq_one (ha q.1) (Circle.norm_coe q.2)])
  exact hres.congr (fun q => by
    apply Subtype.ext
    rw [coe_diskAutomorphismCircleDiffeomorph_apply]
    rfl)

theorem contMDiff_diskAutomorphismCircle_symm_family (a : ℝ → ℂ) (η : ℝ → Circle)
    (ha : ∀ s, ‖a s‖ < 1) (hη : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ η)
    (haSmooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ a) :
    ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 1) ∞ (fun q : ℝ × Circle =>
      (diskAutomorphismCircleDiffeomorph (a q.1) (η q.1) (ha q.1) (Circle.norm_coe _)).symm q.2) := by
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => (q.2 : ℂ)) :=
    (contMDiff_coe_sphere.comp contMDiff_snd)
  have hA : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => -a q.1) := (haSmooth.comp contMDiff_fst).neg
  have hE : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => (η q.1 : ℂ)) :=
    contMDiff_coe_sphere.comp (hη.comp contMDiff_fst)
  have hconj : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => conj (η q.1 : ℂ)) :=
    Complex.conjCLE.contDiff.contMDiff.comp hE
  have hr : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => conj (η q.1 : ℂ) * (q.2 : ℂ)) := hconj.mul ht
  have hden : ∀ q : ℝ × Circle, 1 - conj (-a q.1) * (conj (η q.1 : ℂ) * (q.2 : ℂ)) ≠ 0 := by
    intro q
    exact diskMoebius_denominator_ne_zero (by simpa using ha q.1) (by
      rw [norm_mul, norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul])
  have hd : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : ℝ × Circle => diskMoebius (-a q.1) (conj (η q.1 : ℂ) * (q.2 : ℂ))) :=
    (hr.sub hA).div₀
      (contMDiff_const.sub ((Complex.conjCLE.contDiff.contMDiff.comp hA).mul hr)) hden
  have hres := hd.codRestrict_sphere (n := 1) (fun q => by
    rw [mem_sphere_zero_iff_norm]
    exact norm_diskMoebius_eq_one (by simpa using ha q.1) (by
      rw [norm_mul, norm_conj, Circle.norm_coe, Circle.norm_coe, one_mul]))
  exact hres.congr (fun q => by
    apply Subtype.ext
    rw [coe_diskAutomorphismCircleDiffeomorph_symm_apply]
    rfl)

end Complex

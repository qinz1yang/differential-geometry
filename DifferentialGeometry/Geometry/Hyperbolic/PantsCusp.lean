module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsGeometry

@[expose] public section

noncomputable section

open UpperHalfPlane Matrix
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped MatrixGroups

namespace DifferentialGeometry.Geometry.Hyperbolic

private theorem four_dvd_of_zmod {a : ℤ} (h : ((a : ℤ) : ZMod 4) = 0) : (4 : ℤ) ∣ a :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd a 4).1 h

theorem exists_zpow_T_smul_eq_of_mem_horoball {h : ℝ} (hh : 1 / 4 < h) {γ : SL(2, ℤ)}
    (hγ : γ ∈ pantsGroup) {z : ℍ} (hz : h ≤ z.im) (hγz : h ≤ (γ • z).im) :
    ∃ n : ℤ, γ • z = ModularGroup.T ^ n • z := by
  by_cases hc : γ 1 0 = 0
  · obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero hc
    exact ⟨n, hn z⟩
  · exfalso
    obtain ⟨-, -, hc4⟩ := (CongruenceSubgroup.Gamma1_mem 4 γ).1 (pantsGroup_le_gamma1 hγ)
    have h4 : (4 : ℤ) ∣ γ 1 0 := four_dvd_of_zmod (by exact_mod_cast hc4)
    obtain ⟨k, hk⟩ := h4
    have hk0 : k ≠ 0 := by rintro rfl; exact hc (by simpa using hk)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℤ) ≤ k ^ 2 := by
        have := sq_pos_of_ne_zero hk0
        lia
      exact_mod_cast this
    have hy := z.im_pos
    have hns : ((16 : ℝ) * k ^ 2) * z.im ^ 2 ≤ Complex.normSq (denom γ z) := by
      rw [ModularGroup.denom_apply, Complex.normSq_apply]
      have hc' : ((γ 1 0 : ℤ) : ℂ) = ((4 * k : ℝ) : ℂ) := by rw [hk]; push_cast; ring
      have hd' : ((γ 1 1 : ℤ) : ℂ) = ((γ 1 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hc', hd']
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, coe_re, coe_im]
      nlinarith [sq_nonneg ((4 * (k : ℝ)) * z.re + (γ 1 1 : ℝ))]
    have him := ModularGroup.im_smul_eq_div_normSq γ z
    have hpos : 0 < Complex.normSq (denom γ z) :=
      Complex.normSq_pos.2 (denom_ne_zero _ z)
    rw [him, le_div_iff₀ hpos] at hγz
    nlinarith [mul_le_mul_of_nonneg_left hns (by linarith : (0 : ℝ) ≤ h)]

def horoCoord (z : ℍ) : Circle × ℝ := (Circle.exp (2 * Real.pi * z.re), z.im)

theorem horoCoord_zpow_T_smul (n : ℤ) (z : ℍ) :
    horoCoord (ModularGroup.T ^ n • z) = horoCoord z := by
  rw [horoCoord, horoCoord, ModularGroup.re_T_zpow_smul, ModularGroup.im_T_zpow_smul]
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨n, by ring⟩) rfl

theorem horoCoord_eq_iff {h : ℝ} (hh : 1 / 4 < h) {z w : ℍ} (hz : h ≤ z.im) (hw : h ≤ w.im) :
    horoCoord z = horoCoord w ↔ ∃ γ ∈ pantsGroup, γ • z = w := by
  constructor
  · intro hzw
    simp only [horoCoord, Prod.mk.injEq] at hzw
    obtain ⟨h1, h2⟩ := hzw
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have hre : w.re = z.re + (-m : ℤ) := by
      push_cast
      have : 2 * Real.pi * z.re = 2 * Real.pi * (w.re + m) := by rw [hm]; ring
      linarith [mul_left_cancel₀ hpi this]
    have hT : ModularGroup.T ∈ pantsGroup := Subgroup.subset_closure (Set.mem_insert _ _)
    refine ⟨ModularGroup.T ^ (-m), Subgroup.zpow_mem _ hT _, ?_⟩
    apply UpperHalfPlane.ext
    rw [ModularGroup.coe_T_zpow_smul_eq]
    apply Complex.ext
    · simp only [Complex.add_re, coe_re, Complex.intCast_re]
      rw [hre]
    · simp only [Complex.add_im, coe_im, Complex.intCast_im, add_zero]
      exact h2
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨n, hn⟩ := exists_zpow_T_smul_eq_of_mem_horoball hh hγ hz hw
    rw [hn, horoCoord_zpow_T_smul]

theorem horoCoord_surjOn {h : ℝ} (hh : 0 < h) :
    Set.SurjOn horoCoord {z : ℍ | h ≤ z.im} (Set.univ ×ˢ Set.Ici h) := by
  rintro ⟨u, t⟩ ⟨-, ht⟩
  have ht0 : 0 < t := lt_of_lt_of_le hh ht
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨a, ha⟩ : ∃ a : ℝ, 2 * Real.pi * a = θ :=
    ⟨θ / (2 * Real.pi), by field_simp⟩
  have him : ((a : ℂ) + t * Complex.I).im = t := by simp
  have hre : ((a : ℂ) + t * Complex.I).re = a := by simp
  refine ⟨⟨(a : ℂ) + t * Complex.I, by rw [him]; exact ht0⟩, ?_, ?_⟩
  · change h ≤ ((a : ℂ) + t * Complex.I).im
    rw [him]
    exact ht
  · refine Prod.ext ?_ ?_
    · change Circle.exp (2 * Real.pi * ((a : ℂ) + t * Complex.I).re) = _
      rw [hre, ha]
    · exact him

end DifferentialGeometry.Geometry.Hyperbolic

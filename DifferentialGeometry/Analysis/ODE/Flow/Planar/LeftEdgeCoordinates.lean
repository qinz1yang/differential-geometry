module

public import DifferentialGeometry.Analysis.ODE.Flow.Planar.SquareFlowExit

@[expose] public section

section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_neg_leftEdge_crossing
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {z : ℂ} (hzre : z.re ∈ Ioc 0 1) (hzim : z.im ∈ Icc 0 1) :
    ∃ t < 0, (φ t z).re = 0 := by
  let c : ℂ := 1 + Complex.I
  let w : ℂ → ℂ := fun x ↦ v (c - x)
  let ψ : _root_.Flow ℝ ℂ := {
    toFun := fun t x ↦ c - φ (-t) (c - x)
    cont' := continuous_const.sub
      (φ.continuous continuous_fst.neg (continuous_const.sub continuous_snd))
    map_add' := fun t s x ↦ by simp only [neg_add, φ.map_add, sub_sub_cancel]
    map_zero' := fun x ↦ by simp only [neg_zero, φ.map_zero_apply, sub_sub_cancel] }
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_const.sub contDiff_id)
  have hwderiv (x : ℂ) (t : ℝ) : HasDerivAt (fun s ↦ ψ s x) (w (ψ t x)) t := by
    convert (hasDerivAt_const t c).sub
      ((hderiv (c - x) (-t)).scomp t (hasDerivAt_neg t)) using 1 <;>
      first
      | rfl
      | simp only [ψ, w, neg_one_smul, zero_sub, neg_neg, sub_sub_cancel]
  have hre (x : ℂ) : (c - x).re = 1 - x.re := by simp [c]
  have him (x : ℂ) : (c - x).im = 1 - x.im := by simp [c]
  have hwfixed (x : ℂ)
      (hx : x.re ≤ 0 ∨ 1 ≤ x.re ∨ x.im ≤ 0 ∨ 1 ≤ x.im) : w x = 1 := by
    apply hfixed
    rcases hx with hx | hx | hx | hx
    · exact Or.inr (Or.inl (by rw [hre]; linarith))
    · exact Or.inl (by rw [hre]; linarith)
    · exact Or.inr (Or.inr (Or.inr (by rw [him]; linarith)))
    · exact Or.inr (Or.inr (Or.inl (by rw [him]; linarith)))
  obtain ⟨t, ht, hcross⟩ := exists_pos_rightEdge_crossing ψ hw (fun x ↦ hnz (c - x))
    hwderiv hwfixed (z := c - z)
    (by rw [hre]; constructor <;> linarith [hzre.1, hzre.2])
    (by rw [him]; constructor <;> linarith [hzim.1, hzim.2])
  change (c - φ (-t) (c - (c - z))).re = 1 at hcross
  rw [sub_sub_cancel, hre] at hcross
  exact ⟨-t, neg_neg_of_pos ht, by linarith⟩

end DifferentialGeometry.Analysis

end

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem injective_leftEdge_flow_coordinates
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 → v z = 1) :
    Function.Injective (fun p : ℝ × ℝ ↦ φ p.2 (p.1 • Complex.I)) := by
  intro p q he
  change φ p.2 (p.1 • Complex.I) = φ q.2 (q.1 • Complex.I) at he
  have hhit : φ (p.2 - q.2) (p.1 • Complex.I) = q.1 • Complex.I := by
    calc
      φ (p.2 - q.2) (p.1 • Complex.I) = φ (-q.2) (φ p.2 (p.1 • Complex.I)) := by
        rw [← φ.map_add]; congr 1; ring
      _ = φ (-q.2) (φ q.2 (q.1 • Complex.I)) := congrArg (φ (-q.2)) he
      _ = q.1 • Complex.I := by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  have htime : p.2 - q.2 = 0 :=
    eq_of_integralCurve_constant_incoming_halfSpace_crossings hv Complex.reCLM (1 : ℂ)
      (b := 0) (by simp) hfixed (hderiv (p.1 • Complex.I))
      (by rw [hhit]; simp [Complex.real_smul]) (t := 0)
      (by rw [φ.map_zero_apply]; simp [Complex.real_smul])
  have ht : p.2 = q.2 := sub_eq_zero.mp htime
  have hseed : p.1 • Complex.I = q.1 • Complex.I :=
    (φ.toHomeomorph q.2).injective (by simpa only [ht, φ.toHomeomorph_apply] using he)
  refine Prod.ext ?_ ht
  simpa [Complex.real_smul] using congrArg Complex.im hseed

theorem exists_leftEdge_flow_coordinates
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {z : ℂ} (hzre : z.re ∈ Icc 0 1) (hzim : z.im ∈ Icc 0 1) :
    ∃ y ∈ Icc (0 : ℝ) 1, ∃ t ≥ 0, φ t (y • Complex.I) = z ∧
      ∀ y' t', φ t' (y' • Complex.I) = z → y' = y ∧ t' = t := by
  have huniq := injective_leftEdge_flow_coordinates φ hv hderiv
    (fun x hx ↦ hfixed x (Or.inl hx))
  have hseed (w : ℂ) (hw : w.re = 0) : w.im • Complex.I = w := by
    apply Complex.ext <;> simp [Complex.real_smul, hw]
  have hrep : ∃ y ∈ Icc (0 : ℝ) 1, ∃ t ≥ 0, φ t (y • Complex.I) = z := by
    rcases eq_or_lt_of_le hzre.1 with hz | hz
    · exact ⟨z.im, hzim, 0, le_rfl, (φ.map_zero_apply _).trans (hseed z hz.symm)⟩
    obtain ⟨s, hs, hleft⟩ := exists_neg_leftEdge_crossing φ hv hnz hderiv hfixed
      ⟨hz, hzre.2⟩ hzim
    have hlo := le_iff_of_integralCurve_constant_hyperplane (hv.of_le (by simp))
      (-Complex.imCLM) 1 (by simp) (b := 0)
      (fun x hx ↦ hfixed x (Or.inr (Or.inr (Or.inl (by simpa using hx.ge)))))
      (hderiv z) s 0
    have hhi := le_iff_of_integralCurve_constant_hyperplane (hv.of_le (by simp))
      Complex.imCLM 1 (by simp) (b := 1)
      (fun x hx ↦ hfixed x (Or.inr (Or.inr (Or.inr hx.ge)))) (hderiv z) s 0
    have hy : (φ s z).im ∈ Icc (0 : ℝ) 1 := by
      constructor
      · simpa using hlo.mpr (by simpa using hzim.1)
      · exact hhi.mpr (by simpa only [φ.map_zero_apply, Complex.imCLM_apply] using hzim.2)
    refine ⟨(φ s z).im, hy, -s, (neg_pos.mpr hs).le, ?_⟩
    rw [hseed (φ s z) hleft, ← φ.map_add, neg_add_cancel, φ.map_zero_apply]
  obtain ⟨y, hy, t, ht, htz⟩ := hrep
  refine ⟨y, hy, t, ht, htz, fun y' t' he ↦ ?_⟩
  have hp := huniq (a₁ := (y', t')) (a₂ := (y, t)) (he.trans htz.symm)
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end DifferentialGeometry.Analysis

module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.ODE

theorem exists_grid_point_mem_Icc {σ v β R : ℝ} (hβ : 0 < β) (hR : 0 < R) (hvσ : v ≤ σ) :
    ∃ j : ℕ, v ≤ σ - j * β / R ∧ σ - j * β / R - v ≤ β / R := by
  have h0 : 0 ≤ (σ - v) * R / β := div_nonneg (mul_nonneg (by linarith) hR.le) hβ.le
  refine ⟨⌊(σ - v) * R / β⌋₊, ?_, ?_⟩
  · have h := Nat.floor_le h0
    have h1 : (⌊(σ - v) * R / β⌋₊ : ℝ) * β ≤ (σ - v) * R := by
      rwa [le_div_iff₀ hβ] at h
    have h2 : (⌊(σ - v) * R / β⌋₊ : ℝ) * β / R ≤ σ - v := by
      rw [div_le_iff₀ hR]
      linarith
    linarith
  · have h := Nat.lt_floor_add_one ((σ - v) * R / β)
    have h1 : (σ - v) * R < (⌊(σ - v) * R / β⌋₊ + 1) * β := by
      rwa [div_lt_iff₀ hβ] at h
    have h2 : σ - v < (⌊(σ - v) * R / β⌋₊ + 1) * β / R := by
      rw [lt_div_iff₀ hR]
      linarith
    have h3 : ((⌊(σ - v) * R / β⌋₊ : ℝ) + 1) * β / R =
        (⌊(σ - v) * R / β⌋₊ : ℝ) * β / R + β / R := by ring
    linarith

theorem lipschitzOnWith_inv_max_of_quadratic_derivWithin_bound
    {r r' : ℝ → ℝ} {s : Set ℝ} {q : ℝ} {C : ℝ≥0}
    (hq : 0 < q) (hs : OrdConnected s) (hc : ContinuousOn r s)
    (hd : ∀ t ∈ s, q < r t → HasDerivWithinAt r (r' t) (Ici t) t)
    (hb : ∀ t ∈ s, q < r t → |r' t| ≤ C * r t ^ 2) :
    LipschitzOnWith C (fun t => (max q (r t))⁻¹) s := by
  let f : ℝ → ℝ := fun t => (max q (r t))⁻¹
  have hf : ContinuousOn f s :=
    (continuous_max.comp_continuousOn (continuousOn_const.prodMk hc)).inv₀
      fun t _ => ne_of_gt (hq.trans_le (le_max_left _ _))
  have hsegment {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≤ v)
      (hhigh : ∀ t ∈ Ioo u v, q < r t) :
      |f v - f u| ≤ C * (v - u) := by
    rcases huv.eq_or_lt with heq | hlt
    · subst v
      simp
    have hsub : Icc u v ⊆ s := hs.out hu hv
    have hinner : ∀ u' ∈ Ioo u v, |f v - f u'| ≤ C * (v - u') := by
      intro u' hu'
      have hu's : u' ∈ s := hsub (show u' ∈ Icc u v from ⟨hu'.1.le, hu'.2.le⟩)
      have hsub' : Icc u' v ⊆ s := hs.out hu's hv
      have hcont' : ContinuousOn f (Icc u' v) := hf.mono hsub'
      have hderiv : ∀ t ∈ Ico u' v, HasDerivWithinAt f (-r' t / r t ^ 2) (Ici t) t := by
        intro t ht
        have hrt : q < r t := by
          rcases ht.1.eq_or_lt with rfl | hlt'
          · exact hhigh u' hu'
          · exact hhigh t (show t ∈ Ioo u v from ⟨lt_trans hu'.1 hlt', ht.2⟩)
        have hts : t ∈ s := hsub' (show t ∈ Icc u' v from ⟨ht.1, ht.2.le⟩)
        have hdrt := hd t hts hrt
        have heq : f =ᶠ[𝓝[Ici t] t] fun z => (r z)⁻¹ := by
          filter_upwards [hdrt.continuousWithinAt.eventually (Ioi_mem_nhds hrt)] with z hz
          simp only [f, max_eq_right hz.le]
        have hinv : HasDerivWithinAt (fun z => (r z)⁻¹) (-r' t / r t ^ 2) (Ici t) t :=
          hdrt.inv (ne_of_gt (hq.trans hrt))
        exact hinv.congr_of_eventuallyEq heq (by simp only [f, max_eq_right hrt.le])
      have hbound : ∀ t ∈ Ico u' v, ‖(-r' t / r t ^ 2 : ℝ)‖ ≤ (C : ℝ) := by
        intro t ht
        have hrt : q < r t := by
          rcases ht.1.eq_or_lt with rfl | hlt'
          · exact hhigh u' hu'
          · exact hhigh t (show t ∈ Ioo u v from ⟨lt_trans hu'.1 hlt', ht.2⟩)
        have hts : t ∈ s := hsub' (show t ∈ Icc u' v from ⟨ht.1, ht.2.le⟩)
        have hbnd := hb t hts hrt
        have hrpos : 0 < r t := hq.trans hrt
        rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hrpos)]
        rw [div_le_iff₀ (sq_pos_of_pos hrpos)]
        exact hbnd
      have h := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f)
        (f' := fun t => -r' t / r t ^ 2) (C := (C : ℝ))
        (a := u') (b := v) hcont' hderiv hbound v ⟨hu'.2.le, le_rfl⟩
      rwa [Real.norm_eq_abs] at h
    refine le_of_forall_pos_le_add ?_
    intro eps heps
    have hcontu : ContinuousWithinAt f (Icc u v) u :=
      (hf.mono hsub).continuousWithinAt ⟨le_rfl, hlt.le⟩
    rw [Metric.continuousWithinAt_iff] at hcontu
    obtain ⟨δ, hδpos, hδ⟩ := hcontu eps heps
    have hTpos : (0 : ℝ) < eps / ((C : ℝ) + 1) := div_pos heps (by positivity)
    have hmin : u < min v (min (u + δ) (u + eps / ((C : ℝ) + 1))) := by
      apply lt_min
      · exact hlt
      · apply lt_min <;> linarith
    obtain ⟨u', hu'1, hu'2⟩ := exists_between hmin
    have hu'mem : u' ∈ Ioo u v := ⟨hu'1, lt_of_lt_of_le hu'2 (min_le_left _ _)⟩
    have hclose : |f u' - f u| < eps := by
      have hdist : dist u' u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ u' - u)]
        have : u' < u + δ :=
          lt_of_lt_of_le hu'2 (le_trans (min_le_right _ _) (min_le_left _ _))
        linarith
      have := hδ (show u' ∈ Icc u v from ⟨hu'mem.1.le, hu'mem.2.le⟩) hdist
      rwa [Real.dist_eq] at this
    have hsmall : (C : ℝ) * (u' - u) < eps := by
      have hlt' : u' < u + eps / ((C : ℝ) + 1) :=
        lt_of_lt_of_le hu'2 (le_trans (min_le_right _ _) (min_le_right _ _))
      have hC1 : (0 : ℝ) < (C : ℝ) + 1 := by positivity
      have hmul : (C : ℝ) * (u' - u) ≤ (C : ℝ) * (eps / ((C : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) C.coe_nonneg
      have hbound : (C : ℝ) * (eps / ((C : ℝ) + 1)) < eps := by
        rw [mul_div_assoc']
        rw [div_lt_iff₀ hC1]
        nlinarith
      linarith
    have hinner' := hinner u' hu'mem
    have htri : |f v - f u| ≤ |f v - f u'| + |f u' - f u| := abs_sub_le _ _ _
    have hv_u : v - u' ≤ v - u := by linarith
    have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := C.coe_nonneg
    have hmul : (C : ℝ) * (v - u') ≤ (C : ℝ) * (v - u) :=
      mul_le_mul_of_nonneg_left hv_u hCnonneg
    nlinarith
  have hordered {u v : ℝ} (hu : u ∈ s) (hv : v ∈ s) (huv : u ≤ v) :
      |f v - f u| ≤ C * (v - u) := by
    let A := Icc u v ∩ r ⁻¹' Iic q
    have hsub : Icc u v ⊆ s := hs.out hu hv
    have hclosed : IsClosed A :=
      (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hcompact : IsCompact A := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    rcases A.eq_empty_or_nonempty with he | hn
    · apply hsegment hu hv huv
      intro t ht
      by_contra h
      have hm : t ∈ A := ⟨⟨ht.1.le, ht.2.le⟩, le_of_not_gt h⟩
      rw [he] at hm
      exact hm.elim
    obtain ⟨c, hcA, hcmin⟩ := hcompact.exists_isMinOn hn continuousOn_id
    obtain ⟨d, hdA, hdmax⟩ := hcompact.exists_isMaxOn hn continuousOn_id
    have hcd : c ≤ d := isMaxOn_iff.mp hdmax c hcA
    have hfc : f c = q⁻¹ := by simp only [f, max_eq_left (show r c ≤ q from hcA.2)]
    have hfd : f d = q⁻¹ := by simp only [f, max_eq_left (show r d ≤ q from hdA.2)]
    have hleft : |f c - f u| ≤ C * (c - u) := by
      apply hsegment hu (hsub hcA.1) hcA.1.1
      intro t ht
      by_contra h
      have htA : t ∈ A := ⟨⟨ht.1.le, ht.2.le.trans hcA.1.2⟩, le_of_not_gt h⟩
      have := isMinOn_iff.mp hcmin t htA
      exact (not_le_of_gt ht.2) this
    have hright : |f v - f d| ≤ C * (v - d) := by
      apply hsegment (hsub hdA.1) hv hdA.1.2
      intro t ht
      by_contra h
      have htA : t ∈ A := ⟨⟨hdA.1.1.trans ht.1.le, ht.2.le⟩, le_of_not_gt h⟩
      have := isMaxOn_iff.mp hdmax t htA
      exact (not_le_of_gt ht.1) this
    have htri := abs_sub_le (f v) (f c) (f u)
    rw [hfc] at hleft htri
    rw [hfd] at hright
    nlinarith [C.coe_nonneg]
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  change |f u - f v| ≤ C * |u - v|
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm (f u), abs_sub_comm u, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hordered hu hv huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hordered hv hu hvu

theorem le_of_quadratic_derivWithin_bound
    {f f' : ℝ → ℝ} {a b q A B t : ℝ} {C : ℝ≥0}
    (hA : 0 < A) (hB : 0 < B) (hqA : q ≤ A)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, q < f s → HasDerivWithinAt f (f' s) (Ici s) s)
    (hb : ∀ s ∈ Ioo a b, q < f s → |f' s| ≤ C * f s ^ 2)
    (hend : f b ≤ A) (ht : t ∈ Icc a b)
    (htime : C * (b - t) ≤ A⁻¹ - B⁻¹) : f t ≤ B := by
  have hcont_inv : ContinuousOn (fun s => (max A (f s))⁻¹) (Icc a b) :=
    (continuous_max.comp_continuousOn (continuousOn_const.prodMk hc)).inv₀
      fun s _ => ne_of_gt (hA.trans_le (le_max_left _ _))
  have hlip : LipschitzOnWith C (fun s => (max A (f s))⁻¹) (Icc a b) := by
    by_cases hab : a < b
    · have hi := lipschitzOnWith_inv_max_of_quadratic_derivWithin_bound
        (r := f) (r' := f') (s := Ioo a b) (q := A) (C := C)
        hA ordConnected_Ioo (hc.mono Ioo_subset_Icc_self)
        (fun s hs hAs => hd s hs (hqA.trans_lt hAs))
        (fun s hs hAs => hb s hs (hqA.trans_lt hAs))
      rw [← closure_Ioo hab.ne] at hcont_inv ⊢
      exact LipschitzOnWith.closure hcont_inv hi
    · have hba : b ≤ a := le_of_not_gt hab
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      have hua : u = a := le_antisymm (hu.2.trans hba) hu.1
      have hva : v = a := le_antisymm (hv.2.trans hba) hv.1
      subst u
      subst v
      simp
  have hab : a ≤ b := ht.1.trans ht.2
  have hrec := hlip.dist_le_mul b ⟨hab, le_rfl⟩ t ht
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2),
    max_eq_left hend] at hrec
  have hlow : B⁻¹ ≤ (max A (f t))⁻¹ := by
    linarith [le_abs_self (A⁻¹ - (max A (f t))⁻¹), abs_sub_comm ((max A (f t))⁻¹) A⁻¹]
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ hB (hA.trans_le (le_max_left _ _))).mp hlow)

theorem le_two_mul_of_grid_anchor_of_quadratic_deriv_bound
    {f f' : ℝ → ℝ} {a σ β R A Q C q : ℝ}
    (hβ : 0 < β) (hR : 0 < R) (hC : 0 ≤ C) (hA : 0 < A)
    (hQ : max A 1 ≤ Q) (hq : q ≤ A * R)
    (hcont : ContinuousOn f (Icc a σ))
    (hderiv : ∀ s ∈ Ioo a σ, q < f s → HasDerivWithinAt f (f' s) (Ici s) s)
    (hbound : ∀ s ∈ Ioo a σ, q < f s → |f' s| ≤ C * f s ^ 2)
    (hanchor : ∀ j : ℕ, a ≤ σ - j * β / R → f (σ - j * β / R) ≤ A * R)
    (hstep : 2 * C * Q * β ≤ 1) :
    ∀ t ∈ Icc a σ, f t ≤ 2 * (Q * R) := by
  intro t ht
  obtain ⟨j, hjt, hjw⟩ := exists_grid_point_mem_Icc (v := t) hβ hR ht.2
  let w : ℝ := σ - j * β / R
  have hwt : t ≤ w := hjt
  have hwσ : w ≤ σ := by
    have : 0 ≤ (j : ℝ) * β / R := by positivity
    dsimp only [w]
    linarith
  have haw : a ≤ w := ht.1.trans hwt
  have hcont' : ContinuousOn f (Icc t w) := hcont.mono (Icc_subset_Icc ht.1 hwσ)
  have hAQ : A ≤ Q := (le_max_left _ _).trans hQ
  have hQpos : 0 < Q := hA.trans_le hAQ
  have hQR : 0 < Q * R := mul_pos hQpos hR
  have hAQR : A * R ≤ Q * R := mul_le_mul_of_nonneg_right hAQ hR.le
  have hqQR : q ≤ Q * R := hq.trans hAQR
  have hwA : f w ≤ Q * R := (hanchor j haw).trans hAQR
  have htime : (⟨C, hC⟩ : ℝ≥0) * (w - t) ≤ (Q * R)⁻¹ - (2 * (Q * R))⁻¹ := by
    have hCβ : C * (w - t) ≤ C * (β / R) := mul_le_mul_of_nonneg_left hjw hC
    have hkey : C * (β / R) ≤ (Q * R)⁻¹ - (2 * (Q * R))⁻¹ := by
      field_simp [ne_of_gt hQR, ne_of_gt (by positivity : 0 < 2 * (Q * R))]
      nlinarith [hstep, hR, hQpos]
    exact hCβ.trans hkey
  have hB : 0 < 2 * (Q * R) := by positivity
  exact le_of_quadratic_derivWithin_bound (f := f) (f' := f') (a := t) (b := w)
    (q := q) (A := Q * R) (B := 2 * (Q * R)) (t := t)
    (C := ⟨C, hC⟩) hQR hB hqQR hcont'
    (fun s hs hqs => hderiv s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 hwσ⟩ hqs)
    (fun s hs hqs => hbound s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 hwσ⟩ hqs)
    hwA ⟨le_rfl, hwt⟩ htime

end DifferentialGeometry.Analysis.ODE

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set Filter MeasureTheory

namespace DifferentialGeometry.Analysis.ODE

private theorem monotoneOn_Icc_of_hasDerivAt_nonneg' {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Ioo a b, 0 ≤ g' t) :
    MonotoneOn g (Icc a b) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact hle t ht

private theorem antitoneOn_Icc_of_hasDerivAt_nonpos' {g g' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t) (hle : ∀ t ∈ Ioo a b, g' t ≤ 0) :
    AntitoneOn g (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
    exact hle t ht

private theorem pos_of_deriv_ge_neg_mul {h h' : ℝ → ℝ} {K a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t) (h0 : 0 < h a)
    (hK : ∀ t ∈ Icc a b, 0 ≤ h t → -K * h t ≤ h' t) : ∀ t ∈ Icc a b, 0 < h t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hle⟩ := hcon
  have hcont : ContinuousOn h (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  set S : Set ℝ := Icc a t₁ ∩ h ⁻¹' Iic 0 with hS
  have hScl : IsClosed S :=
    (hcont.mono (Icc_subset_Icc_right ht₁.2)).preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_Iic
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset hScl inter_subset_left
  have ht₁S : t₁ ∈ S := ⟨right_mem_Icc.2 ht₁.1, hle⟩
  obtain ⟨hts, hts0⟩ := hSc.sInf_mem ⟨t₁, ht₁S⟩
  set ts := sInf S with hts_def
  have hts0' : h ts ≤ 0 := hts0
  have hats : a < ts := lt_of_le_of_ne hts.1 (fun h => by rw [← h] at hts0'; linarith)
  have hgt : ∀ t ∈ Ico a ts, 0 < h t := by
    intro t ht
    by_contra hle'
    push Not at hle'
    have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans hts.2⟩, hle'⟩
    have := csInf_le hSc.bddBelow hmem
    linarith [ht.2]
  set φ : ℝ → ℝ := fun t => Real.exp (K * t) * h t with hφ
  have hφd : ∀ t ∈ Icc a ts,
      HasDerivAt φ (Real.exp (K * t) * (K * h t + h' t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => Real.exp (K * t)) (Real.exp (K * t) * K) t := by
      have h0 : HasDerivAt (fun t : ℝ => K * t) K t := by
        simpa using (hasDerivAt_id t).const_mul K
      exact (Real.hasDerivAt_exp (K * t)).comp t h0
    have h2 := h1.mul (hd t ⟨ht.1, ht.2.trans (hts.2.trans ht₁.2)⟩)
    convert h2 using 1
    ring
  have hmono : MonotoneOn φ (Icc a ts) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg' hφd fun t ht => ?_
    have := hK t ⟨ht.1.le, ht.2.le.trans (hts.2.trans ht₁.2)⟩ (hgt t ⟨ht.1.le, ht.2⟩).le
    have : 0 < Real.exp (K * t) := Real.exp_pos _
    nlinarith
  have hle' := hmono (left_mem_Icc.2 hats.le) (right_mem_Icc.2 hats.le) hats.le
  simp only [hφ] at hle'
  have e1 : 0 < Real.exp (K * a) := Real.exp_pos _
  have e2 : 0 < Real.exp (K * ts) := Real.exp_pos _
  nlinarith [mul_pos e1 h0, mul_nonpos_iff.2 (Or.inl ⟨e2.le, hts0'⟩)]

theorem exists_pos_smul_of_hasDerivAt_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} {c : ℝ → ℝ} {t₀ t₁ K : ℝ}
    (ht : t₀ ≤ t₁)
    (hv : ∀ t ∈ Icc t₀ t₁, HasDerivAt v (c t • v t) t)
    (hc : ∀ t ∈ Icc t₀ t₁, -K ≤ c t)
    (hv0 : v t₀ ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ v t₁ = m • v t₀ := by
  obtain ⟨g, -, hgv⟩ := exists_dual_vector ℝ (v t₀) (norm_ne_zero_iff.mpr hv0)
  let φ : E →L[ℝ] ℝ := (‖v t₀‖)⁻¹ • g
  let m : ℝ → ℝ := fun t => φ (v t)
  have hm_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt m (c t * m t) t := by
    intro t htI
    have hg : HasDerivAt (fun s => g (v s)) (g (c t • v t)) t :=
      g.hasFDerivAt.comp_hasDerivAt t (hv t htI)
    have hsm := hg.const_mul ((‖v t₀‖)⁻¹)
    simpa [m, φ, map_smul, mul_comm, mul_left_comm, mul_assoc] using hsm
  have hm0 : m t₀ = 1 := by
    change (‖v t₀‖)⁻¹ * g (v t₀) = 1
    rw [hgv]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
  have hmpos : ∀ t ∈ Icc t₀ t₁, 0 < m t := by
    refine pos_of_deriv_ge_neg_mul (h := m) (h' := fun t => c t * m t)
      (K := K) hm_deriv ?_ ?_
    · rw [hm0]
      norm_num
    · intro t htI hm
      have hct := hc t htI
      nlinarith
  let w : ℝ → E := fun t => v t - m t • v t₀
  have hw_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt w (c t • w t) t := by
    intro t htI
    have h := (hv t htI).sub ((hm_deriv t htI).smul_const (v t₀))
    convert h using 1
    simp only [w, smul_sub, smul_smul]
  let q : ℝ → E := fun t => (m t)⁻¹ • w t
  have hq_deriv : ∀ t ∈ Icc t₀ t₁, HasDerivAt q 0 t := by
    intro t htI
    have hminv : HasDerivAt (fun s => (m s)⁻¹) (-(c t * m t) / (m t) ^ 2) t :=
      (hm_deriv t htI).inv ((hmpos t htI).ne')
    have h := hminv.smul (hw_deriv t htI)
    have hmne : m t ≠ 0 := (hmpos t htI).ne'
    have hcoef : (m t)⁻¹ * c t + (-(c t * m t) / (m t) ^ 2) = 0 := by
      field_simp [hmne]
      ring
    have hzero : (m t)⁻¹ • c t • w t + (-(c t * m t) / (m t) ^ 2) • w t = 0 := by
      calc
        (m t)⁻¹ • c t • w t + (-(c t * m t) / (m t) ^ 2) • w t
            = ((m t)⁻¹ * c t) • w t + (-(c t * m t) / (m t) ^ 2) • w t := by
                rw [smul_smul]
        _ = ((m t)⁻¹ * c t + (-(c t * m t) / (m t) ^ 2)) • w t := by
                rw [add_smul]
        _ = 0 := by rw [hcoef, zero_smul]
    rw [hzero] at h
    convert h using 1
  have hqconst : ∀ t ∈ Icc t₀ t₁, q t = q t₀ := by
    by_cases hEq : t₀ = t₁
    · intro t htI
      have ht0 : t = t₀ := le_antisymm (hEq ▸ htI.2) htI.1
      rw [ht0]
    · have hlt : t₀ < t₁ := lt_of_le_of_ne ht hEq
      have hqdiff : DifferentiableOn ℝ q (Icc t₀ t₁) := fun t htI =>
        (hq_deriv t htI).differentiableAt.differentiableWithinAt
      have hfderiv : ∀ t ∈ Icc t₀ t₁,
          fderivWithin ℝ q (Icc t₀ t₁) t = 0 := by
        intro t htI
        simpa using (hq_deriv t htI).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc hlt t htI)
      intro t htI
      exact ((convex_Icc t₀ t₁).is_const_of_fderivWithin_eq_zero hqdiff hfderiv
        (x := t₀) (y := t) (left_mem_Icc.2 ht) htI).symm
  have hq0 : q t₀ = 0 := by
    simp [q, w, hm0]
  have hwt : w t₁ = 0 := by
    have hqt : q t₁ = 0 := by
      rw [hqconst t₁ (right_mem_Icc.2 ht), hq0]
    have hmne : m t₁ ≠ 0 := (hmpos t₁ (right_mem_Icc.2 ht)).ne'
    have h := congrArg (fun z : E => m t₁ • z) hqt
    rw [smul_zero] at h
    change m t₁ • ((m t₁)⁻¹ • w t₁) = 0 at h
    rw [smul_smul, mul_inv_cancel₀ hmne, one_smul] at h
    exact h
  refine ⟨m t₁, hmpos t₁ (right_mem_Icc.2 ht), ?_⟩
  exact sub_eq_zero.mp hwt

theorem eq_exp_mul_add_integral_of_hasDerivAt {c f : ℝ → ℝ} {lam t : ℝ}
    (ht : 0 ≤ t) (hc : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt c (-lam * c s + f s) s)
    (hf : ContinuousOn f (Icc (0 : ℝ) t)) :
    c t = Real.exp (-lam * t) * c 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f s := by
  let G : ℝ → ℝ := fun s => Real.exp (lam * s) * c s
  have hG : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt G (Real.exp (lam * s) * f s) s := by
    intro s hs
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (Real.exp (lam * s) * lam) s := by
      have hlin : HasDerivAt (fun s : ℝ => lam * s) lam s := by
        simpa using (hasDerivAt_id s).const_mul lam
      exact (Real.hasDerivAt_exp (lam * s)).comp s hlin
    have h := hexp.mul (hc s hs)
    convert h using 1
    ring
  have hcont : ContinuousOn (fun s : ℝ => Real.exp (lam * s) * f s) (Icc (0 : ℝ) t) := by
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hf
  have hcont_u : ContinuousOn (fun s : ℝ => Real.exp (lam * s) * f s) (uIcc 0 t) := by
    simpa only [uIcc_of_le ht] using hcont
  have hint : IntervalIntegrable (fun s : ℝ => Real.exp (lam * s) * f s) volume 0 t :=
    hcont_u.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (fun s hs => (hG s hs).continuousAt.continuousWithinAt)
    (fun s hs => hG s (Ioo_subset_Icc_self hs)) hint
  change c t = Real.exp (-lam * t) * c 0 +
    ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f s
  have hGt : G t = Real.exp (lam * t) * c t := rfl
  have hG0 : G 0 = c 0 := by
    change Real.exp (lam * 0) * c 0 = c 0
    rw [show lam * 0 = 0 by ring, Real.exp_zero, one_mul]
  have hcancel : Real.exp (-lam * t) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]
    have hsum : -lam * t + lam * t = 0 := by ring
    rw [hsum, Real.exp_zero]
  have hmain : Real.exp (lam * t) * c t = c 0 +
      ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s := by
    rw [hGt, hG0] at hFTC
    linarith
  have hfactor : (fun s : ℝ => Real.exp (-lam * (t - s)) * f s) =
      fun s : ℝ => Real.exp (-lam * t) * (Real.exp (lam * s) * f s) := by
    funext s
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  calc
    c t = Real.exp (-lam * t) * (Real.exp (lam * t) * c t) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ = Real.exp (-lam * t) * (c 0 + ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s) := by
      rw [hmain]
    _ = Real.exp (-lam * t) * c 0 +
        Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (lam * s) * f s := by
      ring
    _ = Real.exp (-lam * t) * c 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * t) * (Real.exp (lam * s) * f s) := by
      rw [intervalIntegral.integral_const_mul]
    _ = Real.exp (-lam * t) * c 0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * f s := by
      rw [hfactor]

end DifferentialGeometry.Analysis.ODE

end

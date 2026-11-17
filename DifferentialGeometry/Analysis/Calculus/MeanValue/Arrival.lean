module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Set

namespace DifferentialGeometry.Analysis

section

variable {h h' : ℝ → ℝ} (hd : ∀ t, HasDerivAt h (h' t) t) (hmono : Monotone h)

include hd hmono in
theorem exists_arrival {ℓ μ ε t₁ : ℝ} (hε : 0 < ε) (hμℓ : μ ≤ ℓ) (h1 : μ ≤ h t₁)
    (hrate : ∀ t, h t ∈ Icc μ ℓ → ε ≤ h' t) (h0 : h 0 ≤ ℓ) (ht₁ : 0 ≤ t₁) :
    ∃ T, 0 ≤ T ∧ h T = ℓ := by
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  set t₂ := t₁ + (ℓ - μ) / ε with ht₂
  have h12 : t₁ ≤ t₂ := by
    have : 0 ≤ (ℓ - μ) / ε := div_nonneg (by linarith) hε.le
    linarith
  have hreach : ℓ ≤ h t₂ := by
    by_contra hlt
    push Not at hlt
    have hmem : ∀ t ∈ Icc t₁ t₂, h t ∈ Icc μ ℓ := fun t ht =>
      ⟨h1.trans (hmono ht.1), ((hmono ht.2).trans hlt.le)⟩
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc t₁ t₂)
      hcont.continuousOn (fun t ht => (hd t).differentiableAt.differentiableWithinAt)
      (C := ε) (fun t ht => by
        rw [(hd t).deriv]
        exact hrate t (hmem t (interior_subset ht))) t₁ ⟨le_rfl, h12⟩ t₂ ⟨h12, le_rfl⟩ h12
    have hε' : ε * (t₂ - t₁) = ℓ - μ := by
      rw [ht₂]
      field_simp
      ring
    linarith
  obtain ⟨T, hT, hTv⟩ := intermediate_value_Icc (ht₁.trans h12) hcont.continuousOn ⟨h0, hreach⟩
  exact ⟨T, hT.1, hTv⟩

include hd hmono in
theorem le_arrival {α β ν T : ℝ} (hν : 0 < ν) (hαβ : α ≤ β) (h0 : h 0 ≤ α) (hT : β ≤ h T)
    (hT0 : 0 ≤ T) (hslow : ∀ t, h t ∈ Icc α β → h' t ≤ ν) : (β - α) / ν ≤ T := by
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨ta, hta, htav⟩ := intermediate_value_Icc hT0 hcont.continuousOn
    ⟨h0, hαβ.trans hT⟩
  obtain ⟨tb, htb, htbv⟩ := intermediate_value_Icc hta.2 hcont.continuousOn
    ⟨htav.symm ▸ hαβ, hT⟩
  have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc ta tb)
    hcont.continuousOn (fun t ht => (hd t).differentiableAt.differentiableWithinAt)
    (C := ν) (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      refine hslow t ⟨?_, ?_⟩
      · rw [← htav]
        exact hmono ht.1.le
      · rw [← htbv]
        exact hmono ht.2.le) ta ⟨le_rfl, htb.1⟩ tb ⟨htb.1, le_rfl⟩ htb.1
  rw [htav, htbv] at hmvt
  rw [div_le_iff₀ hν]
  have hA : β - α ≤ h tb - h ta := by linarith [htav, htbv, htb.2]
  have hC : ν * (tb - ta) ≤ ν * T :=
    mul_le_mul_of_nonneg_left (by linarith [hta.1, htb.2]) hν.le
  linarith

end

end DifferentialGeometry.Analysis

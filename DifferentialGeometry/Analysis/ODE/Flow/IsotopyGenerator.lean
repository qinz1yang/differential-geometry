module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis.ODE

theorem exists_time_dependent_vector_field_of_isotopy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (H : ℝ → E → E)
    (hH : ContDiff ℝ ∞ (fun p : ℝ × E => H p.1 p.2))
    (hbij : ∀ t, Function.Bijective (H t))
    (hdiff : ∀ t y, Function.Bijective (fderiv ℝ (H t) y))
    (hsupp : ∀ t y, y ∉ K → H t y = y)
    (h0 : ∀ t, t ≤ 0 → ∀ y, H t y = y)
    (h1 : ∀ t, 1 ≤ t → ∀ y, H t y = H 1 y) :
    ∃ Y : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Y p.1 p.2) ∧
      (∀ t y, y ∉ K → Y t y = 0) ∧
      (∀ t y, (t ≤ 0 ∨ 1 ≤ t) → Y t y = 0) ∧
      ∀ t y, HasDerivAt (fun s => H s y) (Y t (H t y)) t := by
  classical
  have _ := hK
  set F : ℝ × E → E := fun p => H p.1 p.2 with hFdef
  set Φ : ℝ × E → ℝ × E := fun p => (p.1, F p) with hΦdef
  have hΦsmooth : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hH
  have hFstrict : ∀ p, HasStrictFDerivAt F (fderiv ℝ F p) p := fun p =>
    hH.contDiffAt.hasStrictFDerivAt (by simp)
  have hΦstrict : ∀ p, HasStrictFDerivAt Φ
      ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ F p)) p := fun p =>
    hasStrictFDerivAt_fst.prodMk (hFstrict p)
  have hpartial : ∀ (t : ℝ) (y v : E),
      fderiv ℝ F (t, y) (0, v) = fderiv ℝ (H t) y v := by
    intro t y v
    have h1 : HasFDerivAt (fun z : E => F (t, z))
        ((fderiv ℝ F (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ E)) y :=
      (hFstrict (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
    have h2 : (fun z : E => F (t, z)) = H t := rfl
    rw [h2] at h1
    rw [h1.fderiv]
    simp
  have hLbij : ∀ p : ℝ × E, Function.Bijective
      ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ F p)) := by
    rintro ⟨t, y⟩
    obtain ⟨hinj, hsurj⟩ := hdiff t y
    have hsplit : ∀ u : ℝ, ∀ v : E,
        fderiv ℝ F (t, y) (u, v) = fderiv ℝ F (t, y) (u, 0) + fderiv ℝ (H t) y v := by
      intro u v
      rw [← hpartial, ← map_add]
      simp
    refine ⟨?_, ?_⟩
    · rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.mk.injEq] at h
      obtain ⟨hu, hv⟩ := h
      subst hu
      rw [hsplit u₁ v₁, hsplit u₁ v₂] at hv
      have := hinj (add_left_cancel hv)
      rw [this]
    · rintro ⟨u, w⟩
      obtain ⟨v, hv⟩ := hsurj (w - fderiv ℝ F (t, y) (u, 0))
      refine ⟨(u, v), ?_⟩
      refine Prod.ext rfl ?_
      change fderiv ℝ F (t, y) (u, v) = w
      rw [hsplit, hv]
      abel
  let L : ℝ × E → (ℝ × E) ≃L[ℝ] (ℝ × E) := fun p =>
    (LinearEquiv.ofBijective
      (((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ F p)) :
        (ℝ × E) →ₗ[ℝ] (ℝ × E)) (hLbij p)).toContinuousLinearEquiv
  have hLcoe : ∀ p, (L p : (ℝ × E) →L[ℝ] (ℝ × E)) =
      (ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ F p) := by
    intro p
    ext x <;> rfl
  have hΦstrict' : ∀ p, HasStrictFDerivAt Φ
      (L p : (ℝ × E) →L[ℝ] (ℝ × E)) p := fun p => by
    rw [hLcoe]; exact hΦstrict p
  have hΦbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ h
      simp only [hΦdef, hFdef, Prod.mk.injEq] at h
      obtain ⟨ht, hy⟩ := h
      subst ht
      rw [(hbij t₁).1 hy]
    · rintro ⟨t, z⟩
      obtain ⟨y, hy⟩ := (hbij t).2 z
      exact ⟨(t, y), by simp [hΦdef, hFdef, hy]⟩
  let e : (ℝ × E) ≃ₜ (ℝ × E) :=
    (Equiv.ofBijective Φ hΦbij).toHomeomorphOfContinuousOpen hΦsmooth.continuous
      (isOpenMap_of_hasStrictFDerivAt_equiv hΦstrict')
  have he : (e : ℝ × E → ℝ × E) = Φ := rfl
  have hesymm : ContDiff ℝ ∞ (e.symm : ℝ × E → ℝ × E) :=
    e.contDiff_symm (f₀' := L) (fun a => (hΦstrict' a).hasFDerivAt) (by rw [he]; exact hΦsmooth)
  have hinv1 : ∀ q : ℝ × E, (e.symm q).1 = q.1 ∧ H q.1 (e.symm q).2 = q.2 := by
    intro q
    have h := e.apply_symm_apply q
    rw [he] at h
    have h1 : (e.symm q).1 = q.1 := by
      conv_rhs => rw [← h]
    refine ⟨h1, ?_⟩
    have h2 : F (e.symm q) = q.2 := by
      conv_rhs => rw [← h]
    rw [← h1]
    exact h2
  have hinv2 : ∀ t y, e.symm (t, H t y) = (t, y) := by
    intro t y
    have : e (t, y) = (t, H t y) := rfl
    rw [← this, e.symm_apply_apply]
  have hderiv : ∀ t y, HasDerivAt (fun s => H s y) (fderiv ℝ F (t, y) (1, 0)) t := by
    intro t y
    have hc : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hFstrict (t, y)).hasFDerivAt.comp_hasDerivAt t hc
  have hderiv' : ∀ t z, HasDerivAt (fun s => H s (e.symm (t, z)).2)
      (fderiv ℝ F (e.symm (t, z)) (1, 0)) t := by
    intro t z
    have h := hderiv t (e.symm (t, z)).2
    have h1 : (e.symm (t, z)).1 = t := (hinv1 (t, z)).1
    have h3 : e.symm (t, z) = (t, (e.symm (t, z)).2) := by
      ext
      · exact h1
      · rfl
    rw [h3]
    exact h
  refine ⟨fun t z => fderiv ℝ F (e.symm (t, z)) (1, 0), ?_, ?_, ?_, ?_⟩
  · have hdF : ContDiff ℝ ∞ (fun p => fderiv ℝ F p (1, 0)) :=
      (hH.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact hdF.comp (hesymm.comp (contDiff_fst.prodMk contDiff_snd))
  · intro t z hz
    obtain ⟨_, h2⟩ := hinv1 (t, z)
    set y := (e.symm (t, z)).2 with hy
    have hyK : y ∉ K := by
      intro hyK
      have hzfix : H t z = z := hsupp t z hz
      have : H t y = H t z := by rw [hzfix]; exact h2
      have := (hbij t).1 this
      exact hz (this ▸ hyK)
    have hconst : (fun s => H s y) = fun _ => y := funext fun s => hsupp s y hyK
    have h0' : HasDerivAt (fun s => H s y) 0 t := by
      rw [hconst]; exact hasDerivAt_const t y
    exact (hderiv' t z).unique h0'
  · intro t z ht
    set y := (e.symm (t, z)).2 with hy
    rcases ht with ht | ht
    · have hw : HasDerivWithinAt (fun s => H s y) 0 (Iic t) t :=
        (hasDerivWithinAt_const t (Iic t) y).congr
          (fun s hs => h0 s (le_trans hs ht) y) (h0 t ht y)
      exact (uniqueDiffWithinAt_Iic t).eq_deriv _ (hderiv' t z).hasDerivWithinAt hw
    · have hw : HasDerivWithinAt (fun s => H s y) 0 (Ici t) t :=
        (hasDerivWithinAt_const t (Ici t) (H 1 y)).congr
          (fun s hs => h1 s (le_trans ht hs) y) (h1 t ht y)
      exact (uniqueDiffWithinAt_Ici t).eq_deriv _ (hderiv' t z).hasDerivWithinAt hw
  · intro t y
    have h := hderiv t y
    simp only [hinv2]
    exact h

end DifferentialGeometry.Analysis.ODE

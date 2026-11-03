module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Topology.Order.LeftRight

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

theorem glue_at_point_of_eventuallyEq
    {α : Type*} (P : (ℝ → α) → ℝ → Prop)
    (hP : ∀ {γ γ' : ℝ → α} {t : ℝ}, γ t = γ' t →
      γ =ᶠ[𝓝 t] γ' → P γ' t → P γ t)
    {γ η : ℝ → α} {T δ : ℝ} (hδ : 0 < δ)
    (hshift : ∀ {η : ℝ → α} {T t : ℝ}, P η (t - T) → P (fun s => η (s - T)) t)
    (hγ : ∀ t, t < T → P γ t)
    (hη : ∀ s, s ∈ Ioo (-δ) δ → P η s)
    (hmatch : γ =ᶠ[𝓝[<] T] (fun t => η (t - T))) :
    ∀ t, t < T + δ → P (fun t => if t < T then γ t else η (t - T)) t := by
  classical
  set G : ℝ → α := fun t => if t < T then γ t else η (t - T) with hG
  set ηT : ℝ → α := fun s => η (s - T) with hηT
  have hGγ_lt : G =ᶠ[𝓝[<] T] γ :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp ht)])
  have hGηT_ge : G =ᶠ[𝓝[≥] T] ηT :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG, hηT]; rw [ite_eq_right (not_lt.mpr (mem_Ici.mp ht))])
  have hGηT_lt : G =ᶠ[𝓝[<] T] ηT := hGγ_lt.trans hmatch
  have hGηT_T : G =ᶠ[𝓝 T] ηT := by
    rw [← nhdsLT_sup_nhdsGE T, Filter.EventuallyEq, eventually_sup]
    exact ⟨hGηT_lt, hGηT_ge⟩
  intro t ht
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hGγ_t : G =ᶠ[𝓝 t] γ :=
      eventually_of_mem ((isOpen_Iio).mem_nhds hlt)
        (fun s hs => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp hs)])
    exact hP hGγ_t.eq_of_nhds hGγ_t (hγ t hlt)
  · subst heq
    have hmem0 : t - t ∈ Ioo (-δ) δ := by
      rw [sub_self]; exact ⟨neg_lt_zero.mpr hδ, hδ⟩
    exact hP hGηT_T.eq_of_nhds hGηT_T (hshift (hη (t - t) hmem0))
  · have hGηT_t : G =ᶠ[𝓝 t] ηT :=
      eventually_of_mem ((isOpen_Ioi).mem_nhds hgt)
        (fun s hs => by
          simp only [hG, hηT]
          rw [ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hs)))])
    have hmem : t - T ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    exact hP hGηT_t.eq_of_nhds hGηT_t (hshift (hη (t - T) hmem))

theorem glue_at_point_of_eventuallyEq_Ioo
    {α : Type*} (P : (ℝ → α) → ℝ → Prop)
    (hP : ∀ {γ γ' : ℝ → α} {t : ℝ}, γ t = γ' t →
      γ =ᶠ[𝓝 t] γ' → P γ' t → P γ t)
    {γ η : ℝ → α} {a T δ : ℝ} (hδ : 0 < δ) (haT : a < T)
    (hshift : ∀ {η : ℝ → α} {T t : ℝ}, P η (t - T) → P (fun s => η (s - T)) t)
    (hγ : ∀ t, t ∈ Ioo a T → P γ t)
    (hη : ∀ s, s ∈ Ioo (-δ) δ → P η s)
    (hmatch : γ =ᶠ[𝓝[<] T] (fun t => η (t - T))) :
    ∀ t, t ∈ Ioo a (T + δ) → P (fun t => if t < T then γ t else η (t - T)) t := by
  classical
  set G : ℝ → α := fun t => if t < T then γ t else η (t - T) with hG
  set ηT : ℝ → α := fun s => η (s - T) with hηT
  have hGγ_lt : G =ᶠ[𝓝[<] T] γ :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp ht)])
  have hGηT_ge : G =ᶠ[𝓝[≥] T] ηT :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG, hηT]; rw [ite_eq_right (not_lt.mpr (mem_Ici.mp ht))])
  have hGηT_lt : G =ᶠ[𝓝[<] T] ηT := hGγ_lt.trans hmatch
  have hGηT_T : G =ᶠ[𝓝 T] ηT := by
    rw [← nhdsLT_sup_nhdsGE T, Filter.EventuallyEq, eventually_sup]
    exact ⟨hGηT_lt, hGηT_ge⟩
  intro t ht
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hGγ_t : G =ᶠ[𝓝 t] γ :=
      eventually_of_mem ((isOpen_Iio).mem_nhds hlt)
        (fun s hs => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp hs)])
    exact hP hGγ_t.eq_of_nhds hGγ_t (hγ t ⟨ht.1, hlt⟩)
  · subst T
    have hmem0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hmem0' : t - t ∈ Ioo (-δ) δ := by simpa using hmem0
    exact hP hGηT_T.eq_of_nhds hGηT_T (hshift (hη (t - t) hmem0'))
  · have hGηT_t : G =ᶠ[𝓝 t] ηT :=
      eventually_of_mem ((isOpen_Ioi).mem_nhds hgt)
        (fun s hs => by
          simp only [hG, hηT]
          rw [ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hs)))])
    have ht_top : t < T + δ := ht.2
    have hmem : t - T ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    exact hP hGηT_t.eq_of_nhds hGηT_t (hshift (hη (t - T) hmem))

private theorem hasDerivAt_glue_at_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {γ η : ℝ → E} {T δ : ℝ} (hδ : 0 < δ)
    (hγ : ∀ t, t < T → HasDerivAt γ (v t (γ t)) t)
    (hη : ∀ s, s ∈ Ioo (-δ) δ → HasDerivAt η (v (s + T) (η s)) s)
    (hmatch : γ =ᶠ[𝓝[<] T] (fun t => η (t - T))) :
    ∀ t, t < T + δ →
      HasDerivAt (fun t => if t < T then γ t else η (t - T))
        (v t ((fun t => if t < T then γ t else η (t - T)) t)) t := by
  classical
  set G : ℝ → E := fun t => if t < T then γ t else η (t - T) with hG
  set ηT : ℝ → E := fun s => η (s - T) with hηT
  have hGγ_lt : G =ᶠ[𝓝[<] T] γ :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp ht)])
  have hGηT_ge : G =ᶠ[𝓝[≥] T] ηT :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG, hηT]; rw [ite_eq_right (not_lt.mpr (mem_Ici.mp ht))])
  have hGηT_lt : G =ᶠ[𝓝[<] T] ηT := hGγ_lt.trans hmatch
  have hGηT_T : G =ᶠ[𝓝 T] ηT := by
    rw [← nhdsLT_sup_nhdsGE T, Filter.EventuallyEq, eventually_sup]
    exact ⟨hGηT_lt, hGηT_ge⟩
  intro t ht
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hGγ_t : G =ᶠ[𝓝 t] γ :=
      eventually_of_mem ((isOpen_Iio).mem_nhds hlt)
        (fun s hs => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp hs)])
    have hGt : G t = γ t := hGγ_t.eq_of_nhds
    rw [hGt]
    exact (hγ t hlt).congr_of_eventuallyEq hGγ_t
  · subst T
    have hmem0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hηT_t : HasDerivAt ηT (v t (ηT t)) t := by
      have h0 : HasDerivAt η (v (0 + t) (η 0)) (t - t) := by simpa using hη 0 hmem0
      have h := h0.comp_sub_const t t
      simpa [hηT, zero_add] using h
    have hGt : G t = ηT t := hGηT_T.eq_of_nhds
    rw [hGt]
    exact hηT_t.congr_of_eventuallyEq hGηT_T
  · have hGηT_t : G =ᶠ[𝓝 t] ηT :=
      eventually_of_mem ((isOpen_Ioi).mem_nhds hgt)
        (fun s hs => by
          simp only [hG, hηT]
          rw [ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hs)))])
    have hmem : t - T ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have hηT_t : HasDerivAt ηT (v t (ηT t)) t := by
      have h := (hη (t - T) hmem).comp_sub_const t T
      simpa [hηT, sub_add_cancel] using h
    have hGt : G t = ηT t := hGηT_t.eq_of_nhds
    rw [hGt]
    exact hηT_t.congr_of_eventuallyEq hGηT_t

theorem isIntegralCurveOn_glue_at_point
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {γ η : ℝ → E} {T δ : ℝ} (hδ : 0 < δ)
    (hγ : IsIntegralCurveOn γ v (Iio T))
    (hη : IsIntegralCurveOn η (fun s => v (s + T)) (Ioo (-δ) δ))
    (hmatch : γ =ᶠ[nhdsWithin T (Iio T)] (fun t => η (t - T))) :
    IsIntegralCurveOn (fun t => if t < T then γ t else η (t - T)) v (Iio (T + δ)) := by
  intro t ht
  exact (hasDerivAt_glue_at_point hδ
    (fun s hs => (hγ s hs).hasDerivAt ((isOpen_Iio).mem_nhds hs))
    (fun s hs => (hη s hs).hasDerivAt ((isOpen_Ioo).mem_nhds hs))
    hmatch t (mem_Iio.mp ht)).hasDerivWithinAt

theorem isIntegralCurveOn_glue_at_point_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {γ η : ℝ → E} {a T δ : ℝ} (hδ : 0 < δ) (haT : a < T)
    (hγ : IsIntegralCurveOn γ v (Ioo a T))
    (hη : IsIntegralCurveOn η (fun s => v (s + T)) (Ioo (-δ) δ))
    (hmatch : γ =ᶠ[nhdsWithin T (Iio T)] (fun t => η (t - T))) :
    IsIntegralCurveOn (fun t => if t < T then γ t else η (t - T)) v (Ioo a (T + δ)) := by
  classical
  set G : ℝ → E := fun t => if t < T then γ t else η (t - T) with hG
  set ηT : ℝ → E := fun s => η (s - T) with hηT
  have hGγ_lt : G =ᶠ[𝓝[<] T] γ :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp ht)])
  have hGηT_ge : G =ᶠ[𝓝[≥] T] ηT :=
    eventually_of_mem self_mem_nhdsWithin
      (fun t ht => by simp only [hG, hηT]; rw [ite_eq_right (not_lt.mpr (mem_Ici.mp ht))])
  have hGηT_lt : G =ᶠ[𝓝[<] T] ηT := hGγ_lt.trans hmatch
  have hGηT_T : G =ᶠ[𝓝 T] ηT := by
    rw [← nhdsLT_sup_nhdsGE T, Filter.EventuallyEq, eventually_sup]
    exact ⟨hGηT_lt, hGηT_ge⟩
  intro t ht
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hGγ_t : G =ᶠ[𝓝 t] γ :=
      eventually_of_mem ((isOpen_Iio).mem_nhds hlt)
        (fun s hs => by simp only [hG]; rw [ite_eq_left (mem_Iio.mp hs)])
    have h := (hγ t ⟨ht.1, hlt⟩).hasDerivAt ((isOpen_Ioo).mem_nhds ⟨ht.1, hlt⟩)
    have hGt : G t = γ t := hGγ_t.eq_of_nhds
    rw [hGt]
    exact (h.congr_of_eventuallyEq hGγ_t).hasDerivWithinAt
  · subst T
    have hmem0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
    have hηT_t : HasDerivAt ηT (v t (ηT t)) t := by
      have h0 : HasDerivAt η (v (0 + t) (η 0)) (t - t) := by
        simpa using (hη 0 hmem0).hasDerivAt ((isOpen_Ioo).mem_nhds hmem0)
      have h := h0.comp_sub_const t t
      simpa [hηT, zero_add] using h
    have hGt : G t = ηT t := hGηT_T.eq_of_nhds
    rw [hGt]
    exact (hηT_t.congr_of_eventuallyEq hGηT_T).hasDerivWithinAt
  · have hGηT_t : G =ᶠ[𝓝 t] ηT :=
      eventually_of_mem ((isOpen_Ioi).mem_nhds hgt)
        (fun s hs => by
          simp only [hG, hηT]
          rw [ite_eq_right (not_lt.mpr (le_of_lt (mem_Ioi.mp hs)))])
    have ht_top : t < T + δ := ht.2
    have hmem : t - T ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
    have hηT_t : HasDerivAt ηT (v t (ηT t)) t := by
      have h := (hη (t - T) hmem).hasDerivAt ((isOpen_Ioo).mem_nhds hmem)
      simpa [hηT, sub_add_cancel] using h.comp_sub_const t T
    have hGt : G t = ηT t := hGηT_t.eq_of_nhds
    rw [hGt]
    exact (hηT_t.congr_of_eventuallyEq hGηT_t).hasDerivWithinAt

end DifferentialGeometry.Analysis.ODE

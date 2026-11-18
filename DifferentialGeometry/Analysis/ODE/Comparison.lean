module

public import DifferentialGeometry.Analysis.ODE.Riccati
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem le_of_deriv_eq_le_deriv
    {F : ℝ → ℝ → ℝ} {y z y' z' : ℝ → ℝ} {T : ℝ} {K : NNReal}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo 0 T, y' t = F (y t) t)
    (hz : ∀ t ∈ Ioo 0 T, HasDerivAt z (z' t) t)
    (hz' : ∀ t ∈ Ioo 0 T, F (z t) t ≤ z' t)
    (h0 : y 0 ≤ z 0)
    (hlip : ∀ t ∈ Ioo 0 T,
      LipschitzOnWith K (fun a => F a t) (uIcc (y t) (z t))) :
    ∀ t ∈ Icc 0 T, y t ≤ z t := by
  let w : ℝ → ℝ := fun t => y t - z t
  have hw_cont : ContinuousOn w (Icc 0 T) := hy_cont.sub hz_cont
  have hw0 : w 0 ≤ 0 := sub_nonpos.mpr h0
  have hw_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt w (y' t - z' t) t :=
    fun t ht => (hy t ht).sub (hz t ht)
  have hkey : ∀ t ∈ Ioo 0 T, 0 < w t → y' t - z' t ≤ (K : ℝ) * w t := by
    intro t ht hwt
    have hmem_y : y t ∈ uIcc (y t) (z t) := left_mem_uIcc
    have hmem_z : z t ∈ uIcc (y t) (z t) := right_mem_uIcc
    have hdist := (hlip t ht).dist_le_mul (y t) hmem_y (z t) hmem_z
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hwt] at hdist
    have hle : F (y t) t - F (z t) t ≤ (K : ℝ) * w t :=
      (le_abs_self (F (y t) t - F (z t) t)).trans hdist
    have hye : y' t = F (y t) t := hy' t ht
    have hze : F (z t) t ≤ z' t := hz' t ht
    rw [hye]
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, ht₁pos⟩ := hcon
  have hT : 0 ≤ T := ht₁.1.trans ht₁.2
  let A : Set ℝ := {u | u ∈ Icc 0 t₁ ∧ w u ≤ 0}
  have hAne : A.Nonempty := ⟨0, left_mem_Icc.2 ht₁.1, hw0⟩
  have hAbdd : BddAbove A := ⟨t₁, fun u hu => hu.1.2⟩
  have hSsub : A ⊆ Icc 0 T := fun u hu => ⟨hu.1.1, hu.1.2.trans ht₁.2⟩
  have hclosure : closure A ⊆ A := by
    intro x hx
    obtain ⟨u, huA, hutend⟩ := mem_closure_iff_seq_limit.mp hx
    have hxT : x ∈ Icc 0 T := closure_minimal hSsub isClosed_Icc hx
    have hxt : x ∈ Icc 0 t₁ := closure_minimal (fun u hu => hu.1) isClosed_Icc hx
    have huT : ∀ n, u n ∈ Icc 0 T := fun n => hSsub (huA n)
    have hutend' : Tendsto u atTop (𝓝[Icc 0 T] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hutend, Eventually.of_forall huT⟩
    have htend : Tendsto (fun n => w (u n)) atTop (𝓝 (w x)) :=
      (hw_cont x hxT).tendsto.comp hutend'
    have hxle : w x ≤ 0 := le_of_tendsto htend (Eventually.of_forall fun n => (huA n).2)
    exact ⟨hxt, hxle⟩
  obtain ⟨hsA, hws⟩ := hclosure (csSup_mem_closure hAne hAbdd)
  set s : ℝ := sSup A with hsdef
  have hs_nonneg : 0 ≤ s := hsA.1
  have hst : s < t₁ := by
    refine lt_of_le_of_ne hsA.2 ?_
    intro hseq
    rw [hseq] at hws
    linarith
  have hwpos : ∀ u ∈ Ioo s t₁, 0 < w u := by
    intro u hu
    by_contra hnot
    have huA : u ∈ A := by
      refine ⟨⟨by linarith [hu.1, hs_nonneg], le_of_lt hu.2⟩, le_of_not_gt hnot⟩
    have := le_csSup hAbdd huA
    linarith [hu.1]
  let g : ℝ → ℝ := fun u => Real.exp (-(K : ℝ) * u) * w u
  have hsub : Icc s t₁ ⊆ Icc 0 T := by
    intro u hu
    exact ⟨le_trans hs_nonneg hu.1, le_trans hu.2 ht₁.2⟩
  have hg_cont : ContinuousOn g (Icc s t₁) := by
    have hexp : Continuous fun u : ℝ => Real.exp (-(K : ℝ) * u) := by fun_prop
    exact hexp.continuousOn.mul (hw_cont.mono hsub)
  have hg_deriv : ∀ u ∈ Ioo s t₁, HasDerivAt g
      (Real.exp (-(K : ℝ) * u) * (-(K : ℝ)) * w u +
        Real.exp (-(K : ℝ) * u) * (y' u - z' u)) u := by
    intro u hu
    have huT : u ∈ Ioo 0 T :=
      ⟨lt_of_le_of_lt hs_nonneg hu.1, lt_of_lt_of_le hu.2 ht₁.2⟩
    have hinner : HasDerivAt (fun v : ℝ => -(K : ℝ) * v) (-(K : ℝ)) u := by
      simpa using (hasDerivAt_id u).const_mul (-(K : ℝ))
    have hexp : HasDerivAt (fun v : ℝ => Real.exp (-(K : ℝ) * v))
        (Real.exp (-(K : ℝ) * u) * (-(K : ℝ))) u :=
      (Real.hasDerivAt_exp (-(K : ℝ) * u)).comp u hinner
    exact hexp.mul (hw_deriv u huT)
  have hg_nonpos : ∀ u ∈ Ioo s t₁,
      Real.exp (-(K : ℝ) * u) * (-(K : ℝ)) * w u +
        Real.exp (-(K : ℝ) * u) * (y' u - z' u) ≤ 0 := by
    intro u hu
    have huT : u ∈ Ioo 0 T :=
      ⟨lt_of_le_of_lt hs_nonneg hu.1, lt_of_lt_of_le hu.2 ht₁.2⟩
    have hle := hkey u huT (hwpos u hu)
    have hexp : 0 < Real.exp (-(K : ℝ) * u) := Real.exp_pos _
    have hfac : Real.exp (-(K : ℝ) * u) * (-(K : ℝ)) * w u +
        Real.exp (-(K : ℝ) * u) * (y' u - z' u) =
        Real.exp (-(K : ℝ) * u) * ((y' u - z' u) - (K : ℝ) * w u) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos hexp.le (by linarith)
  have hg_mono : AntitoneOn g (Icc s t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t₁)
      (f' := fun u => Real.exp (-(K : ℝ) * u) * (-(K : ℝ)) * w u +
        Real.exp (-(K : ℝ) * u) * (y' u - z' u)) hg_cont ?_ ?_
    · intro u hu
      rw [interior_Icc] at hu
      exact (hg_deriv u hu).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      exact hg_nonpos u hu
  have hle := hg_mono ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  have hgs : g s ≤ 0 := by
    have hexp : 0 < Real.exp (-(K : ℝ) * s) := Real.exp_pos _
    have : Real.exp (-(K : ℝ) * s) * w s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp.le hws
    exact this
  have hgt : 0 < g t₁ := by
    have hexp : 0 < Real.exp (-(K : ℝ) * t₁) := Real.exp_pos _
    have hwt : 0 < w t₁ := by
      have : w t₁ = y t₁ - z t₁ := rfl
      rw [this]
      linarith
    exact mul_pos hexp hwt
  linarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.ODE

theorem mul_one_add_le_of_hasDerivAt_le
    {B B' : ℝ → ℝ} {c T : ℝ} (hc : 0 ≤ c) (hT : 0 ≤ T)
    (hcont : ContinuousOn B (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt B (B' t) t)
    (hle : ∀ t ∈ Ioo 0 T, B' t ≤ -c * B t)
    (hnonneg : ∀ t ∈ Icc 0 T, 0 ≤ B t) :
    B T * (1 + c * T) ≤ B 0 := by
  have hmono : AntitoneOn (fun t => B t * (1 + c * t)) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun t => B' t * (1 + c * t) + B t * c) ?_ ?_ ?_
    · exact hcont.mul (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      have hlin : HasDerivAt (fun s : ℝ => 1 + c * s) c t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_add 1
      exact ((hderiv t ht).mul hlin).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hBt : 0 ≤ B t := hnonneg t (Ioo_subset_Icc_self ht)
      have hfac : 0 ≤ 1 + c * t := by nlinarith [ht.1.le]
      have hmul := mul_le_mul_of_nonneg_right (hle t ht) hfac
      nlinarith [mul_nonneg hBt (mul_nonneg hc ht.1.le)]
  have := hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simpa using this

theorem monotoneOn_mul_of_deriv_add_mul_nonneg
    {P p R dR : ℝ → ℝ} {a b : ℝ}
    (hP : ∀ s ∈ Ioo a b, HasDerivAt P (p s * P s) s)
    (hPpos : ∀ s ∈ Ioo a b, 0 < P s)
    (hcont : ContinuousOn (fun s => P s * R s) (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt R (dR s) s)
    (hlineq : ∀ s ∈ Ioo a b, 0 ≤ dR s + p s * R s) :
    MonotoneOn (fun s => P s * R s) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (f' := fun s => P s * (dR s + p s * R s)) hcont ?_ ?_
  · intro s hs
    rw [interior_Icc] at hs
    have := (hP s hs).mul (hderiv s hs)
    convert this.hasDerivWithinAt using 1
    ring
  · intro s hs
    rw [interior_Icc] at hs
    exact mul_nonneg (hPpos s hs).le (hlineq s hs)

theorem le_one_of_time_zero_le_one_of_retrograde_scale_comparison
    {R : ℝ → ℝ} {eta : ℝ} (heta : 0 < eta)
    (hpos : ∀ t ≤ 0, 0 < R t)
    (hstep : ∀ t ≤ 0, ∀ s ∈ Set.Icc (t - (2 * eta * R t)⁻¹) t, R s ≤ R t)
    (h0 : R 0 ≤ 1) :
    ∀ t ≤ 0, R t ≤ 1 := by
  have hc : 0 < (2 * eta)⁻¹ := inv_pos.mpr (by linarith)
  set c : ℝ := (2 * eta)⁻¹ with hcdef
  have hcpos : 0 < c := by rw [hcdef]; exact hc
  have key : ∀ k : ℕ, ∀ s ∈ Set.Icc (-((k : ℝ) * c)) 0, R s ≤ 1 := by
    intro k
    induction k with
    | zero =>
        intro s hs
        have hs0 : s = 0 := le_antisymm hs.2 (by simpa using hs.1)
        rw [hs0]
        exact h0
    | succ k ih =>
        intro s hs
        have hs1 : -(((Nat.succ k : ℕ) : ℝ) * c) ≤ s := hs.1
        have hcast : (((Nat.succ k : ℕ) : ℝ)) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast] at hs1
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have ha : -((k : ℝ) * c) ≤ 0 := by nlinarith
        rcases le_total (-((k : ℝ) * c)) s with hsa | hsa
        · exact ih s ⟨hsa, hs.2⟩
        · have hlow : -((k : ℝ) * c) - c ≤ s := by nlinarith
          have hRa : R (-((k : ℝ) * c)) ≤ 1 := ih _ ⟨le_refl _, ha⟩
          have h2 : 2 * eta * R (-((k : ℝ) * c)) ≤ 2 * eta := by
            have hmul := mul_le_mul_of_nonneg_left hRa (by linarith : (0 : ℝ) ≤ 2 * eta)
            linarith
          have h3 : 0 < 2 * eta * R (-((k : ℝ) * c)) := by
            have hp := hpos _ ha
            positivity
          have hlep : c ≤ (2 * eta * R (-((k : ℝ) * c)))⁻¹ := by
            have h4 : (2 * eta)⁻¹ ≤ (2 * eta * R (-((k : ℝ) * c)))⁻¹ := by
              simpa only [one_div] using one_div_le_one_div_of_le h3 h2
            simpa only [hcdef] using h4
          have hmem : s ∈ Set.Icc (-((k : ℝ) * c) - (2 * eta * R (-((k : ℝ) * c)))⁻¹)
              (-((k : ℝ) * c)) := ⟨by linarith, hsa⟩
          exact le_trans (hstep _ ha s hmem) hRa
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (-t / c)
  have hkt : -((k : ℝ) * c) ≤ t := by
    have h1 : -t ≤ (k : ℝ) * c := (div_le_iff₀ hcpos).mp hk
    linarith
  exact key k t ⟨hkt, ht⟩


theorem ancient_positive_quadratic_ode_profile {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Iic 0)) (hpos : ∀ t ≤ 0, 0 < f t)
    (hderiv : ∀ s < 0, HasDerivAt f ((2 / 3) * f s ^ 2) s) :
    let T := 3 / (2 * f 0)
    0 < T ∧ ∀ t ≤ 0, f t = 3 / (2 * (T - t)) := by
  have hf0 : 0 < f 0 := hpos 0 le_rfl
  have hT : 0 < 3 / (2 * f 0) := by positivity
  refine ⟨hT, ?_⟩
  intro t ht
  have hgen := DifferentialGeometry.Analysis.ODE.eq_div_one_sub_mul_of_hasDerivAt_mul_sq
    hcont hpos hderiv t ht
  have htden : 0 < 1 - (2 / 3) * f 0 * t := by
    have : (2 / 3) * f 0 * t ≤ 0 := by
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) hf0.le, ht]
    linarith
  have hTden : 0 < 2 * (3 / (2 * f 0) - t) := by
    have : 0 < 3 / (2 * f 0) - t := by
      have hposT : 0 < 3 / (2 * f 0) := hT
      linarith
    nlinarith
  rw [hgen]
  field_simp [htden.ne', hTden.ne']

theorem le_two_mul_of_abs_deriv_le_mul_sq_of_right_le {u : ℝ → ℝ} {B K a b : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K) (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, B < u s → |deriv u s| ≤ K * u s ^ 2) (hb : u b ≤ B)
    (hlen : K * (b - a) ≤ 1 / (2 * B)) : ∀ s ∈ Icc a b, u s ≤ 2 * B := by
  intro s₁ hs₁
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn u (Icc a b) := fun s hs => (hdiff s hs).continuousAt.continuousWithinAt
  let S := {s ∈ Icc s₁ b | u s ≤ B}
  have hsub : Icc s₁ b ⊆ Icc a b := Icc_subset_Icc_left hs₁.1
  have hSclosed : IsClosed S :=
    (hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hbS : b ∈ S := ⟨⟨hs₁.2, le_rfl⟩, hb⟩
  have hSne : S.Nonempty := ⟨b, hbS⟩
  have hSbdd : BddBelow S := ⟨s₁, fun s hs => hs.1.1⟩
  set c := sInf S with hc
  have hcS : c ∈ S := hSclosed.csInf_mem hSne hSbdd
  have hs₁c : s₁ < c := by
    rcases hcS.1.1.eq_or_lt with h | h
    · rw [← h] at hcS
      linarith [hcS.2]
    · exact h
  have hgt : ∀ s ∈ Ico s₁ c, B < u s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hcS.1.2⟩, hle⟩
    exact absurd (csInf_le hSbdd hsS) (not_le.mpr hs.2)
  have hsc : Icc s₁ c ⊆ Icc a b := fun s hs => hsub ⟨hs.1, hs.2.trans hcS.1.2⟩
  have hge : ∀ s ∈ Icc s₁ c, B ≤ u s := by
    have hclosed : IsClosed {s ∈ Icc s₁ c | B ≤ u s} :=
      (hcont.mono hsc).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hIco : Ico s₁ c ⊆ {s ∈ Icc s₁ c | B ≤ u s} :=
      fun s hs => ⟨Ico_subset_Icc_self hs, (hgt s hs).le⟩
    have hcl := hclosed.closure_subset_iff.mpr hIco
    rw [closure_Ico hs₁c.ne] at hcl
    exact fun s hs => (hcl hs).2
  have hpos : ∀ s ∈ Icc s₁ c, 0 < u s := fun s hs => hB.trans_le (hge s hs)
  have hfc : ContinuousOn (fun s => (u s)⁻¹) (Icc s₁ c) :=
    (hcont.mono hsc).inv₀ fun s hs => (hpos s hs).ne'
  have hfd : ∀ s ∈ Ioo s₁ c, HasDerivAt (fun s => (u s)⁻¹)
      (-(deriv u s) / (u s) ^ 2) s := by
    intro s hs
    exact (hdiff s (hsc (Ioo_subset_Icc_self hs))).hasDerivAt.inv
      (hpos s (Ioo_subset_Icc_self hs)).ne'
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => (u s)⁻¹)
    (fun s => -(deriv u s) / (u s) ^ 2) hs₁c hfc hfd
  have hξpos : 0 < u ξ := hpos ξ (Ioo_subset_Icc_self hξ)
  have hbound : |-(deriv u ξ) / (u ξ) ^ 2| ≤ K := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < u ξ ^ 2),
      div_le_iff₀ (by positivity)]
    exact hder ξ (hsc (Ioo_subset_Icc_self hξ)) (hgt ξ (Ioo_subset_Ico_self hξ))
  have hcb : c - s₁ ≤ b - a := by linarith [hcS.1.2, hs₁.1]
  have hdiffle : (u s₁)⁻¹ ≥ (u c)⁻¹ - K * (c - s₁) := by
    have hlen' : 0 < c - s₁ := sub_pos.mpr hs₁c
    have h1 : (u c)⁻¹ - (u s₁)⁻¹ = (-(deriv u ξ) / (u ξ) ^ 2) * (c - s₁) := by
      rw [hslope]
      field_simp
    have h2 := (abs_le.mp hbound).2
    nlinarith
  have hinvc : (1 : ℝ) / B ≤ (u c)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (hpos c ⟨hs₁c.le, le_rfl⟩) hcS.2
  have hKlen : K * (c - s₁) ≤ 1 / (2 * B) :=
    (mul_le_mul_of_nonneg_left hcb hK).trans hlen
  have hfinal : 1 / (2 * B) ≤ (u s₁)⁻¹ := by
    have : 1 / B - 1 / (2 * B) = 1 / (2 * B) := by field_simp; ring
    linarith
  have hu1 : 0 < u s₁ := by linarith
  rw [one_div, inv_le_inv₀ (by positivity) hu1] at hfinal
  linarith

theorem le_two_mul_of_abs_deriv_le_mul_sq_of_left_le {u : ℝ → ℝ} {B K a b : ℝ}
    (hB : 0 < B) (hK : 0 ≤ K) (hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ u s)
    (hder : ∀ s ∈ Icc a b, B < u s → |deriv u s| ≤ K * u s ^ 2) (ha : u a ≤ B)
    (hlen : K * (b - a) ≤ 1 / (2 * B)) : ∀ s ∈ Icc a b, u s ≤ 2 * B := by
  have hmem : ∀ s ∈ Icc (-b) (-a), -s ∈ Icc a b :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv := le_two_mul_of_abs_deriv_le_mul_sq_of_right_le (u := fun s => u (-s)) (a := -b)
    (b := -a) hB hK
    (fun s hs => (hdiff (-s) (hmem s hs)).comp s (differentiableAt_neg_iff.mpr
      (differentiableAt_id)))
    (fun s hs hlt => by
      rw [deriv_comp_neg, abs_neg]
      exact hder (-s) (hmem s hs) hlt)
    (by simpa only [neg_neg] using ha) (by linarith)
  intro s hs
  simpa only [neg_neg] using hv (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

end DifferentialGeometry.Analysis.ODE

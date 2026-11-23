module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperSupport
public import DifferentialGeometry.Analysis.ODE.Gronwall.ClosedEdge
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
section

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

private lemma gronwallBound_le_exp_mul_add
    {A a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gronwallBound A a b t ≤ Real.exp (a * t) * (A + b * t) := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [gronwallBound_K0]
    simp
  · rw [gronwallBound_of_K_ne_0 hapos.ne']
    have hexp : 0 < Real.exp (a * t) := Real.exp_pos _
    have hmain : (Real.exp (a * t) - 1) / a ≤ t * Real.exp (a * t) := by
      rw [div_le_iff₀ hapos]
      have h := Real.add_one_le_exp (-(a * t))
      have hmul := mul_le_mul_of_nonneg_left h hexp.le
      have he : Real.exp (a * t) * Real.exp (-(a * t)) = 1 := by
        rw [← Real.exp_add]
        ring_nf
        exact Real.exp_zero
      nlinarith [hmul, he]
    calc
      A * Real.exp (a * t) + b / a * (Real.exp (a * t) - 1)
          = A * Real.exp (a * t) + b * ((Real.exp (a * t) - 1) / a) := by
            field_simp
      _ ≤ A * Real.exp (a * t) + b * (t * Real.exp (a * t)) := by
            gcongr
      _ = Real.exp (a * t) * (A + b * t) := by ring

lemma Icc_mem_nhdsWithin_Ici {T x : ℝ} (hx : x ∈ Ico 0 T) :
    Icc 0 T ∈ 𝓝[Ici x] x := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Iio ((x + T) / 2), Iio_mem_nhds (by linarith [hx.2]), ?_⟩
  intro z hz
  simp only [mem_inter_iff, mem_Iio, mem_Ici] at hz
  exact ⟨le_trans hx.1 hz.2, by linarith [hz.1, hx.2]⟩

theorem le_exp_mul_add_of_derivWithin_le {y : ℝ → ℝ} {T a b A : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 ≤ A)
    (hderiv : ∀ t ∈ Ioo 0 T,
      ∃ d, HasDerivWithinAt y d (Icc 0 T) t ∧ d ≤ a * y t + b) :
    ∀ t ∈ Icc 0 T, y t ≤ Real.exp (a * t) * (A + b * t) := by
  classical
  let y' : ℝ → ℝ := fun t =>
    if h : t ∈ Ioo 0 T then (hderiv t h).choose else 0
  have hderivAt : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t := by
    intro t ht
    have hd : HasDerivWithinAt y ((hderiv t ht).choose) (Icc 0 T) t :=
      (hderiv t ht).choose_spec.1
    have hmem : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    simpa only [y', dite_eq_left ht] using hd.hasDerivAt hmem
  have hbound : ∀ t ∈ Ioo 0 T, y' t ≤ a * y t + b := by
    intro t ht
    simpa only [y', dite_eq_left ht] using (hderiv t ht).choose_spec.2
  have hgr := le_gronwallBound_of_hasDerivAt_on_Ioo (a := (0 : ℝ)) (b := T)
    (u := y) (u' := y') hy hderivAt h0 hbound
  intro t ht
  calc
    y t ≤ gronwallBound A a b t := by simpa only [sub_zero] using hgr t ht
    _ ≤ Real.exp (a * t) * (A + b * t) := gronwallBound_le_exp_mul_add ha hb

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis

theorem le_of_upper_support_band {f : ℝ → ℝ} {a b c : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c)
    (hsupport : ∀ t ∈ Ico a b, c < f t → f t < c + 1 →
      ∃ φ : ℝ → ℝ, ∃ d : ℝ, φ t = f t ∧ f ≤ᶠ[𝓝[>] t] φ ∧
        HasDerivWithinAt φ d (Ioi t) t ∧ d < 0) :
    ∀ t ∈ Icc a b, f t ≤ c := by
  intro t ht
  let g : ℝ → ℝ := fun z => min (f z) (c + 1)
  have hg : ContinuousOn g (Icc a t) :=
    continuous_min.comp_continuousOn
      ((hf.mono (Icc_subset_Icc_right ht.2)).prodMk continuousOn_const)
  have hga : g a ≤ c := (min_le_left _ _).trans (by simpa using ha)
  have hgs : ∀ s ∈ Ico a t, c + 0 * (s - a) < g s →
      ∃ φ : ℝ → ℝ, ∃ d : ℝ, φ s = g s ∧ g ≤ᶠ[𝓝[>] s] φ ∧
        HasDerivWithinAt φ d (Ioi s) s ∧ d ≤ 0 := by
    intro s hs hgs
    have hcs : c < g s := by simpa using hgs
    by_cases hfs : f s < c + 1
    · have hgs_eq : g s = f s := min_eq_left hfs.le
      have hcsf : c < f s := by simpa [hgs_eq] using hcs
      obtain ⟨φ, d, hφ, hupper, hφd, hd⟩ :=
        hsupport s ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩ hcsf hfs
      refine ⟨φ, d, hφ.trans hgs_eq.symm, ?_, hφd, hd.le⟩
      filter_upwards [hupper] with z hz
      exact (min_le_left _ _).trans hz
    · have hge : c + 1 ≤ f s := le_of_not_gt hfs
      refine ⟨fun _ => c + 1, 0, ?_, ?_, ?_, le_rfl⟩
      · change c + 1 = min (f s) (c + 1)
        exact (min_eq_right hge).symm
      · exact Eventually.of_forall fun z => min_le_right _ _
      · exact hasDerivWithinAt_const s (Ioi s) (c + 1)
  have hbound : g t ≤ c := by
    simpa using DifferentialGeometry.le_of_forall_upper_support_deriv_le
      (f := g) (a := a) (b := t) (K := c) (η := 0) ht.1 hg hga hgs
  by_contra hfc
  have hftc : c < f t := lt_of_not_ge hfc
  have hgt : c < g t := lt_min hftc (by linarith)
  linarith

end DifferentialGeometry.Analysis
end
end

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.ODE

theorem le_quadratic_reaction_solution_of_derivWithin_le {y : ℝ → ℝ} {T c A : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hsmall : c * (A + 1) * T ≤ 1 / 2)
    (hy : ContinuousOn y (Icc 0 T)) (h0 : y 0 ≤ A)
    (hderiv : ∀ t ∈ Ioo 0 T,
      ∃ d, HasDerivWithinAt y d (Icc 0 T) t ∧ d ≤ c * (y t + 1) ^ 2) :
    ∀ t ∈ Icc 0 T, y t ≤ (A + 1) / (1 - c * (A + 1) * t) - 1 := by
  classical
  let κ : ℝ := c * (A + 1)
  let v : ℝ → ℝ := fun t => (A + 1) / (1 - κ * t) - 1
  let z : ℝ → ℝ := fun t => y t - v t
  have hA1 : 0 < A + 1 := by linarith
  have hκpos : 0 < κ := by dsimp only [κ]; exact mul_pos hc hA1
  have hden : ∀ t ∈ Icc 0 T, 0 < 1 - κ * t := by
    intro t ht
    have htle : κ * t ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left ht.2 hκpos.le
      dsimp only [κ] at this ⊢
      linarith
    have ht0 : 0 ≤ κ * t := mul_nonneg hκpos.le ht.1
    linarith
  have hvpos : ∀ t ∈ Icc 0 T, -1 < v t := by
    intro t ht
    have hfrac : 0 < (A + 1) / (1 - κ * t) := div_pos hA1 (hden t ht)
    dsimp only [v]
    linarith
  have hv0 : v 0 = A := by
    dsimp only [v]
    norm_num
  have hvcont : ContinuousOn v (Icc 0 T) := by
    dsimp only [v]
    exact (continuousOn_const.div (by fun_prop)
      (fun t ht => (hden t ht).ne')).sub continuousOn_const
  have hzcont : ContinuousOn z (Icc 0 T) := by
    dsimp only [z]
    exact hy.sub hvcont
  by_contra hnot
  push Not at hnot
  obtain ⟨t1, ht1, hgt⟩ := hnot
  let K : Set ℝ := Icc 0 t1 ∩ {t | z t ≤ 0}
  have hKne : K.Nonempty := by
    refine ⟨0, ⟨⟨le_rfl, ht1.1⟩, ?_⟩⟩
    change y 0 - v 0 ≤ 0
    rw [hv0]
    linarith
  have hKclosed : IsClosed K := by
    have hzIcc : IsClosed (Icc 0 T ∩ z ⁻¹' Iic 0) :=
      hzcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hEq : K = Icc 0 t1 ∩ (Icc 0 T ∩ z ⁻¹' Iic 0) := by
      ext t
      constructor
      · rintro ⟨ht, hz⟩
        exact ⟨ht, ⟨⟨ht.1, le_trans ht.2 ht1.2⟩, hz⟩⟩
      · rintro ⟨ht, _hT, hz⟩
        exact ⟨ht, hz⟩
    rw [hEq]
    exact isClosed_Icc.inter hzIcc
  have hKcompact : IsCompact K :=
    IsCompact.of_isClosed_subset isCompact_Icc hKclosed (fun t ht => ht.1)
  obtain ⟨t0, ht0K, ht0max⟩ := hKcompact.exists_isMaxOn hKne continuousOn_id
  have ht0T : t0 ∈ Icc 0 T := ⟨ht0K.1.1, le_trans ht0K.1.2 ht1.2⟩
  have ht1notK : t1 ∉ K := by
    intro h
    have hz : z t1 ≤ 0 := h.2
    dsimp only [z] at hz
    linarith
  have ht0t1 : t0 < t1 :=
    lt_of_le_of_ne ht0K.1.2 (fun hEq => ht1notK (hEq ▸ ht0K))
  have ht0Tlt : t0 < T := lt_of_lt_of_le ht0t1 ht1.2
  have ht0eq : y t0 = v t0 := by
    have hz0 : z t0 ≤ 0 := ht0K.2
    rcases lt_or_eq_of_le (sub_nonpos.mp hz0) with hlt | heq
    · have hzneg : z t0 < 0 := by dsimp only [z]; linarith
      have hcont : ContinuousWithinAt z (Icc 0 T) t0 :=
        hzcont.continuousWithinAt ht0T
      have hev : ∀ᶠ s in 𝓝[Icc 0 T] t0, z s < 0 :=
        hcont.eventually (Iio_mem_nhds hzneg)
      have hIccGT : Icc 0 T ∈ 𝓝[>] t0 :=
        (nhdsWithin_mono t0 Ioi_subset_Ici_self)
          (Icc_mem_nhdsWithin_Ici (T := T) ⟨ht0K.1.1, ht0Tlt⟩)
      have hevGT : ∀ᶠ s in 𝓝[>] t0, z s < 0 :=
        hev.filter_mono (nhdsWithin_le_iff.mpr hIccGT)
      have hevLt : ∀ᶠ s in 𝓝[>] t0, s < t1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht0t1)
      have hevGt : ∀ᶠ s in 𝓝[>] t0, t0 < s := self_mem_nhdsWithin
      obtain ⟨s, hzs, hst1, hst0⟩ := (hevGT.and (hevLt.and hevGt)).exists
      have hsK : s ∈ K := by
        refine ⟨⟨by linarith [ht0K.1.1], hst1.le⟩, ?_⟩
        exact le_of_lt hzs
      have hmax' : s ≤ t0 := ht0max hsK
      linarith
    · exact heq
  let L : ℝ := t1 - t0
  have hLpos : 0 < L := by dsimp only [L]; linarith
  let u : ℝ → ℝ := fun s => -1 / (y (t0 + s) + 1)
  have hpos_u : ∀ s ∈ Icc 0 L, 0 < y (t0 + s) + 1 := by
    intro s hs
    have hsL : s ≤ t1 - t0 := hs.2
    have ht : t0 + s ∈ Icc 0 T :=
      ⟨by linarith [ht0K.1.1, hs.1], by linarith [ht0K.1.2, ht1.2, hsL]⟩
    by_cases hs0 : s = 0
    · subst s
      rw [add_zero, ht0eq]
      have := hvpos t0 ht0T
      linarith
    · have hspos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
      have hzpos : 0 < z (t0 + s) := by
        by_contra h
        have hle : z (t0 + s) ≤ 0 := le_of_not_gt h
        have hsL : s ≤ t1 - t0 := hs.2
        have hsK : t0 + s ∈ K :=
          ⟨⟨by linarith [ht0K.1.1], by linarith [hsL]⟩, hle⟩
        have hmax' : t0 + s ≤ t0 := ht0max hsK
        linarith
      have hv : -1 < v (t0 + s) := hvpos (t0 + s) ht
      dsimp only [z] at hzpos
      linarith
  have hucont : ContinuousOn u (Icc 0 L) := by
    dsimp only [u]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · have hshift : ContinuousOn (fun s : ℝ => t0 + s) (Icc 0 L) := by fun_prop
      have hycomp : ContinuousOn (fun s : ℝ => y (t0 + s) + 1) (Icc 0 L) := by
        refine (hy.comp' hshift ?_).add continuousOn_const
        intro s hs
        have hsL : s ≤ t1 - t0 := hs.2
        exact ⟨by linarith [ht0K.1.1, hs.1], by linarith [ht0K.1.2, ht1.2, hsL]⟩
      exact hycomp
    · intro s hs
      exact (hpos_u s hs).ne'
  have hu0 : u 0 ≤ -1 / (v t0 + 1) := by
    dsimp only [u]
    rw [add_zero, ht0eq]
  have huderiv : ∀ s ∈ Ioo 0 L,
      ∃ d, HasDerivWithinAt u d (Icc 0 L) s ∧ d ≤ 0 * u s + c := by
    intro s hs
    have ht : t0 + s ∈ Ioo 0 T := by
      constructor
      · linarith [ht0K.1.1, hs.1]
      · have : t0 + s < t1 := by dsimp only [L] at hs; linarith [hs.2]
        linarith [ht1.2]
    obtain ⟨d, hd, hdle⟩ := hderiv (t0 + s) ht
    have hdAt : HasDerivAt y d (t0 + s) :=
      hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hinner : HasDerivAt (fun r : ℝ => t0 + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t0
    have hcomp : HasDerivAt (fun r : ℝ => y (t0 + r)) d s := by
      have hc := hdAt.comp s hinner
      change HasDerivAt (fun r : ℝ => y (t0 + r)) (d * 1) s at hc
      simpa only [mul_one] using hc
    have hypos : 0 < y (t0 + s) + 1 := hpos_u s ⟨le_of_lt hs.1, le_of_lt hs.2⟩
    have hrecip : HasDerivAt (fun x : ℝ => -1 / (x + 1))
        (1 / (y (t0 + s) + 1) ^ 2) (y (t0 + s)) := by
      have hlin : HasDerivAt (fun x : ℝ => x + 1) 1 (y (t0 + s)) := by
        simpa using (hasDerivAt_id (y (t0 + s))).add_const 1
      have h := (hasDerivAt_const (y (t0 + s)) (-1 : ℝ)).div hlin hypos.ne'
      convert h using 1
      ring
    have huAt : HasDerivAt u (d * (1 / (y (t0 + s) + 1) ^ 2)) s := by
      have hc := hrecip.comp s hcomp
      convert hc using 1
      · funext r
        rfl
      · ring
    refine ⟨d * (1 / (y (t0 + s) + 1) ^ 2), huAt.hasDerivWithinAt, ?_⟩
    have hsqpos : 0 < (y (t0 + s) + 1) ^ 2 := sq_pos_of_ne_zero hypos.ne'
    have hbound : d * (1 / (y (t0 + s) + 1) ^ 2) ≤ c := by
      rw [mul_one_div, div_le_iff₀ hsqpos]
      linarith [hdle]
    simpa using hbound
  have hmain := le_exp_mul_add_of_derivWithin_le (ha := le_refl (0 : ℝ))
    (hb := hc.le) (hy := hucont) (h0 := hu0) (hderiv := huderiv)
  have hL := hmain L ⟨hLpos.le, le_rfl⟩
  have ht0L : t0 + L = t1 := by dsimp only [L]; ring
  have hL' : -1 / (y t1 + 1) ≤ -1 / (v t0 + 1) + c * L := by
    simpa only [u, ht0L, zero_mul, Real.exp_zero, one_mul] using hL
  let D : ℝ := (1 - κ * t1) / (A + 1)
  have hDpos : 0 < D := by
    apply div_pos
    · have := hden t1 ht1
      linarith
    · linarith
  have hA'eq : -1 / (v t0 + 1) + c * L = -D := by
    have hv0eq : v t0 + 1 = (A + 1) / (1 - κ * t0) := by
      dsimp only [v]
      rw [sub_add_cancel]
    dsimp only [D, L]
    rw [hv0eq]
    have hden0 : (1 - κ * t0) ≠ 0 := (hden t0 ht0T).ne'
    have hA1ne : (A + 1) ≠ 0 := hA1.ne'
    field_simp [hden0, hA1ne]
    dsimp only [κ]
    ring
  have hDle : D ≤ 1 / (y t1 + 1) := by
    have hL'' : -(1 / (y t1 + 1)) ≤ -D := by
      calc
        -(1 / (y t1 + 1)) = -1 / (y t1 + 1) := by ring
        _ ≤ -1 / (v t0 + 1) + c * L := hL'
        _ = -D := hA'eq
    linarith [hL', hA'eq]
  have hy1pos : 0 < y t1 + 1 := by
    have hv : -1 < v t1 := hvpos t1 ht1
    linarith [hgt]
  have hmul : D * (y t1 + 1) ≤ 1 := (le_div_iff₀ hy1pos).mp hDle
  have hybound : y t1 + 1 ≤ 1 / D := by
    rw [le_div_iff₀ hDpos]
    linarith [hmul]
  have hDone : 1 / D = (A + 1) / (1 - κ * t1) := by
    dsimp only [D]
    field_simp [hden t1 ht1, hA1.ne']
  have hcontra : y t1 ≤ v t1 := by
    dsimp only [v]
    linarith [hybound, hDone]
  linarith

end DifferentialGeometry.Analysis.ODE

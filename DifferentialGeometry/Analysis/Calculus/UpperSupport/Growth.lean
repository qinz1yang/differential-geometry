module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Calculus

theorem growth_of_upper_support {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hsupp : ∀ t ∈ Ioc a b, ∃ φ : ℝ → ℝ, ∃ d : ℝ,
      HasDerivAt φ d t ∧ φ t = f t ∧ (∀ᶠ s in 𝓝 t, f s ≤ φ s) ∧ c ≤ d) :
    c * (b - a) ≤ f b - f a := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  by_contra h
  have hquot : (f b - f a) / (b - a) < c :=
    (div_lt_iff₀ (sub_pos.mpr hab)).mpr (lt_of_not_ge h)
  obtain ⟨k, hk, hkc⟩ := exists_between hquot
  let F : ℝ → ℝ := fun t => f t - k * t
  have hFab : F b < F a := by
    have hh := (div_lt_iff₀ (sub_pos.mpr hab)).mp hk
    dsimp only [F]
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (hf.sub (continuousOn_const.mul continuousOn_id) : ContinuousOn F (Icc a b))
  have ham : a < m := by
    by_contra hma
    have hma : m = a := le_antisymm (le_of_not_gt hma) hm.1
    have hh := hmin (right_mem_Icc.mpr hab.le)
    rw [hma] at hh
    exact (not_lt_of_ge hh) hFab
  obtain ⟨φ, d, hφ, hcontact, hupper, hcd⟩ := hsupp m ⟨ham, hm.2⟩
  let ψ : ℝ → ℝ := fun s => φ s - k * s
  have hψ : HasDerivAt ψ (d - k) m := by
    convert! hφ.sub ((hasDerivAt_id m).const_mul k) using 1
    simp only [mul_one]
  have hsl : ∀ᶠ s in 𝓝[<] m, 0 < slope ψ m s :=
    (hψ.tendsto_slope.mono_left (nhdsLT_le_nhdsNE m)).eventually
      (lt_mem_nhds (by linarith : 0 < d - k))
  have hfalse : ∀ᶠ s in 𝓝[<] m, False := by
    filter_upwards [hsl, Ioo_mem_nhdsLT ham, nhdsWithin_le_nhds hupper] with s hs hsm hu
    rw [slope_def_field] at hs
    have hlt := (lt_div_iff_of_neg (sub_neg.mpr hsm.2)).mp hs
    have hms := hmin (show s ∈ Icc a b from ⟨hsm.1.le, hsm.2.le.trans hm.2⟩)
    change f m - k * m ≤ f s - k * s at hms
    dsimp only [ψ, F] at hlt hms
    rw [hcontact] at hlt
    nlinarith
  exact hfalse.exists.elim (fun _ h => h)

theorem escape_of_growth {f : ℝ → ℝ} {R c : ℝ}
    (hf : Continuous f) (hstart : R < f 0) (hc : 0 ≤ c)
    (hg : ∀ a b : ℝ, a ≤ b → (∀ t ∈ Ioc a b, R ≤ f t) →
      c * (b - a) ≤ f b - f a) :
    ∀ t : ℝ, 0 ≤ t → R < f t ∧ c * t ≤ f t - f 0 := by
  have hstay (t : ℝ) (ht : 0 ≤ t) : R < f t := by
    by_contra h
    have hft : f t ≤ R := le_of_not_gt h
    let A : Set ℝ := Icc 0 t ∩ {s | f s = R}
    have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
    have hAne : A.Nonempty := by
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' ht hf.continuousOn ⟨hft, hstart.le⟩
      exact ⟨s, hs, hfs⟩
    obtain ⟨m, hm, hleast⟩ := hAc.exists_isLeast hAne
    have hm0 : 0 ≤ m := hm.1.1
    have hmR : f m = R := hm.2
    have hfar : ∀ s ∈ Ioc 0 m, R ≤ f s := by
      intro s hs
      by_contra hRs
      have hsR : f s < R := lt_of_not_ge hRs
      obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hs.1.le hf.continuousOn ⟨hsR.le, hstart.le⟩
      have hzs : z < s := lt_of_le_of_ne hz.2 (by intro hzs; rw [hzs] at hfz; linarith)
      have hmz := hleast (show z ∈ A from ⟨⟨hz.1, hz.2.trans (hs.2.trans hm.1.2)⟩, hfz⟩)
      linarith [hs.2]
    have hh := hg 0 m hm0 hfar
    rw [sub_zero, hmR] at hh
    have := mul_nonneg hc hm0
    linarith
  intro t ht
  refine ⟨hstay t ht, ?_⟩
  simpa only [sub_zero] using hg 0 t ht (fun s hs => (hstay s hs.1.le).le)

end DifferentialGeometry.Analysis.Calculus

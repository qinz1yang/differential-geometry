module

public import Mathlib.Analysis.ODE.Gronwall
public import DifferentialGeometry.Analysis.ODE.Gronwall.ClosedEdge
public import DifferentialGeometry.Analysis.Calculus.Derivative.UpperSupport

@[expose] public section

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

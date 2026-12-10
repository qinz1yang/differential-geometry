module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import DifferentialGeometry.Analysis.Calculus.DiniComparison
public import DifferentialGeometry.Analysis.ODE.ScalarComparison
public import DifferentialGeometry.Topology.ThreeManifold.RetainedCoreUniformRecords

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology

open DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Analysis.ODE

theorem integral_average_ge_sub {g : ℝ → ℝ} {a b x : ℝ} (hg : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hxb : x < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, x + h ≤ b →
      g x - ε ≤ h⁻¹ * ∫ y in x..(x + h), g y := by
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hg x hx)) ε hε
  refine ⟨min δ (b - x), lt_min hδpos (sub_pos.mpr hxb), ?_⟩
  intro h hh hB
  have hh0 : 0 < h := hh.1
  have hδ₁ : h < δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hδ₂ : h < b - x := lt_of_lt_of_le hh.2 (min_le_right _ _)
  have hz : x + h ≤ b := by linarith
  have hxle : x ≤ x + h := by linarith
  have hsub : Icc x (x + h) ⊆ Icc a b := by
    intro y hy
    exact ⟨le_trans hx.1 hy.1, le_trans hy.2 hz⟩
  have hgi : IntervalIntegrable g volume x (x + h) := by
    have hcont : ContinuousOn g (uIcc x (x + h)) := by
      rw [uIcc_of_le hxle]
      exact hg.mono hsub
    exact hcont.intervalIntegrable
  have hci : IntervalIntegrable (fun _ : ℝ => g x - ε) volume x (x + h) := intervalIntegrable_const
  have hle : ∀ y ∈ Icc x (x + h), g x - ε ≤ g y := by
    intro y hy
    have hyd : dist y x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      linarith [hy.2]
    have hyε : dist (g y) (g x) < ε := hδ (hsub hy) hyd
    rw [Real.dist_eq, abs_lt] at hyε
    linarith [hyε.1]
  have hconst : (∫ y in x..(x + h), (fun _ : ℝ => g x - ε) y) = h * (g x - ε) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hineq : h * (g x - ε) ≤ ∫ y in x..(x + h), g y := by
    rw [← hconst]
    exact intervalIntegral.integral_mono_on hxle hci hgi hle
  calc g x - ε = h⁻¹ * (h * (g x - ε)) := by field_simp
    _ ≤ h⁻¹ * ∫ y in x..(x + h), g y :=
      mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hh0.le)

theorem sub_sub_sub_swap (a b c d : ℝ) : (a - b) - (c - d) = (a - c) - (b - d) := by
  ring

theorem inv_mul_sub (t a c : ℝ) : t⁻¹ * (a - c) = a * t⁻¹ - c * t⁻¹ := by
  ring

theorem slope_neg_eq (f : ℝ → ℝ) (x z : ℝ) : slope (-f) x z = - slope f x z := by
  simp only [slope, Pi.neg_apply, vsub_eq_sub, smul_eq_mul]
  ring

theorem slope_eq_div (f : ℝ → ℝ) (x z : ℝ) : slope f x z = (f z - f x) / (z - x) := by
  rw [slope, smul_eq_mul, vsub_eq_sub, div_eq_mul_inv, mul_comm]

theorem exists_delta_of_eventually_nhdsWithin_Icc {P : ℝ → Prop} {a b x : ℝ}
    (h : ∀ᶠ z in 𝓝[Icc a b \ {x}] x, P z) (hax : a ≤ x) :
    ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b → P (x + h') := by
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨B, hB, hsub⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨δ, hδpos, fun h' hh' hb => hsub (x + h') (hball ?_) ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh'.1]
    exact hh'.2
  · refine ⟨⟨by linarith [hh'.1], hb⟩, ?_⟩
    simp only [Set.mem_singleton_iff]
    linarith [hh'.1]

theorem exp_integral_deriv_bound {rho : ℝ → ℝ} {s t x : ℝ}
    (hrho : ContinuousOn rho (Icc s t)) (hx : x ∈ Ioo s t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, x + h ≤ t →
      |(Real.exp (∫ w in s..(x + h), rho w) - Real.exp (∫ w in s..x, rho w)) / h
        - Real.exp (∫ w in s..x, rho w) * rho x| < ε := by
  have hxIcc : x ∈ Icc s t := ⟨hx.1.le, hx.2.le⟩
  have hix : IntervalIntegrable rho volume s x := by
    have hcont : ContinuousOn rho (uIcc s x) := by
      rw [uIcc_of_le hx.1.le]
      exact hrho.mono (Icc_subset_Icc le_rfl hx.2.le)
    exact hcont.intervalIntegrable
  have hFTC : HasDerivWithinAt (fun u => ∫ w in s..u, rho w) (rho x) (Icc s t) x := by
    have := Fact.mk hxIcc
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc s t) (t := Icc s t) hix
      (hrho.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hrho x hxIcc)
  have hφ : HasDerivWithinAt (fun u => Real.exp (∫ w in s..u, rho w))
      (Real.exp (∫ w in s..x, rho w) * rho x) (Icc s t) x := hFTC.exp
  have hup := hφ.limsup_slope_le
    (r := Real.exp (∫ w in s..x, rho w) * rho x + ε) (by linarith)
  have hdn := hφ.neg.limsup_slope_le
    (r := -(Real.exp (∫ w in s..x, rho w) * rho x) + ε) (by linarith)
  have hev : ∀ᶠ z in 𝓝[Icc s t \ {x}] x,
      |(Real.exp (∫ w in s..z, rho w) - Real.exp (∫ w in s..x, rho w)) / (z - x)
        - Real.exp (∫ w in s..x, rho w) * rho x| < ε := by
    filter_upwards [hup, hdn, self_mem_nhdsWithin] with z hzup hzdn hzS
    have hzx : z ≠ x := by
      have h1 := hzS.2
      simpa only [Set.mem_singleton_iff] using h1
    rw [slope_neg_eq] at hzdn
    rw [slope_eq_div] at hzup hzdn
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_of_eventually_nhdsWithin_Icc
    (P := fun z => |(Real.exp (∫ w in s..z, rho w) - Real.exp (∫ w in s..x, rho w)) / (z - x)
      - Real.exp (∫ w in s..x, rho w) * rho x| < ε) hev hx.1.le
  refine ⟨δ, hδpos, fun h hh hb => ?_⟩
  simpa only [add_sub_cancel_left] using hδ h hh hb

theorem area_expansion (h φz φx Az Ax Iz Ix P : ℝ) (hIP : Iz - Ix = P) :
    ((φz * Az - Iz) - (φx * Ax - Ix)) * h⁻¹ =
      φz * ((Az - Ax) / h) + Ax * ((φz - φx) / h) - P * h⁻¹ := by
  have h1 : (φz * Az - Iz) - (φx * Ax - Ix) = (φz * Az - φx * Ax) - (Iz - Ix) := by ring
  rw [h1, hIP]
  ring

theorem area_comparison_error_bound
    (z φ a r f B K ε target p q j : ℝ)
    (hB : B = -r * a + f) (hK : K = |φ| + |B| + |a| + 1)
    (hK1 : 1 ≤ K) (hKpos : 0 < K) (hεpos : 0 < ε)
    (hε1 : ε ≤ 1) (hε2 : ε ≤ target / (10 * K)) (htarget : 0 < target)
    (hz : 0 ≤ z) (hS : p ≤ B + ε) (hφdist : |z - φ| ≤ ε)
    (hder : |q - φ * r| ≤ ε) (hIge : φ * f - ε ≤ j) :
    z * p + a * q - j ≤ target := by
  have hterm1 : z * p ≤ φ * (B + ε) + ε * |B + ε| := by
    have herr : (z - φ) * (B + ε) ≤ ε * |B + ε| := by
      calc (z - φ) * (B + ε) ≤ |(z - φ) * (B + ε)| := le_abs_self _
        _ = |z - φ| * |B + ε| := abs_mul _ _
        _ ≤ ε * |B + ε| := mul_le_mul_of_nonneg_right hφdist (abs_nonneg _)
    calc z * p ≤ z * (B + ε) := mul_le_mul_of_nonneg_left hS hz
      _ = φ * (B + ε) + (z - φ) * (B + ε) := by ring
      _ ≤ φ * (B + ε) + ε * |B + ε| := add_le_add le_rfl herr
  have hterm2 : a * q ≤ a * (φ * r) + |a| * ε := by
    have herr : a * (q - φ * r) ≤ |a| * ε := by
      calc a * (q - φ * r) ≤ |a * (q - φ * r)| := le_abs_self _
        _ = |a| * |q - φ * r| := abs_mul _ _
        _ ≤ |a| * ε := mul_le_mul_of_nonneg_left hder (abs_nonneg _)
    calc a * q = a * (φ * r) + a * (q - φ * r) := by ring
      _ ≤ a * (φ * r) + |a| * ε := add_le_add le_rfl herr
  have htotal : z * p + a * q - j ≤ φ * ε + ε * |B + ε| + |a| * ε + ε := by
    calc z * p + a * q - j
        ≤ (φ * (B + ε) + ε * |B + ε|) + (a * (φ * r) + |a| * ε) - (φ * f - ε) :=
          sub_le_sub (add_le_add hterm1 hterm2) hIge
      _ = φ * ε + ε * |B + ε| + |a| * ε + ε := by rw [hB]; ring
  have h4 : φ ≤ K := by
    rw [hK]
    have h1 := abs_nonneg B
    have h2 := abs_nonneg a
    have h3 : φ ≤ |φ| := le_abs_self φ
    linarith only [h1, h2, h3]
  have h5 : |B + ε| ≤ K := by
    rw [hK]
    have h1 : |B + ε| ≤ |B| + |ε| := abs_add_le B ε
    have h2 : |ε| = ε := abs_of_pos hεpos
    have h3 := abs_nonneg φ
    have h4 := abs_nonneg a
    linarith only [h1, h2, h3, h4, hε1]
  have h6 : |a| ≤ K := by
    rw [hK]
    have h1 := abs_nonneg φ
    have h2 := abs_nonneg B
    linarith only [h1, h2]
  have hKε : K * ε ≤ target / 10 := by
    rw [mul_comm]
    apply (le_div_iff₀ hKpos).mp
    simpa only [div_mul_eq_div_div] using hε2
  have heps : ε ≤ K * ε := le_mul_of_one_le_left hεpos.le hK1
  have h4' : φ * ε ≤ K * ε := mul_le_mul_of_nonneg_right h4 hεpos.le
  have h5' : ε * |B + ε| ≤ ε * K := mul_le_mul_of_nonneg_left h5 hεpos.le
  have h6' : |a| * ε ≤ K * ε := mul_le_mul_of_nonneg_right h6 hεpos.le
  calc z * p + a * q - j ≤ φ * ε + ε * |B + ε| + |a| * ε + ε := htotal
    _ ≤ K * ε + K * ε + K * ε + K * ε :=
      add_le_add (add_le_add (add_le_add h4' (h5'.trans_eq (mul_comm ε K))) h6') heps
    _ ≤ target / 10 + target / 10 + target / 10 + target / 10 :=
      add_le_add (add_le_add (add_le_add hKε hKε) hKε) hKε
    _ ≤ target := by linarith only [htarget]

theorem le_integral_of_dini_right {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (h : ∀ x ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b →
      (f (x + h') - f x) / h' ≤ g x + ε) :
    f b - f a ≤ ∫ x in a..b, g x := by
  have hPc : ContinuousOn (fun v : ℝ => ∫ y in a..v, g y) (Icc a b) := by
    have hgu : IntegrableOn g (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact hg.integrableOn_compact isCompact_Icc
    simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hgu
  have hlim : ∀ x ∈ Ico a b, ∀ r : ℝ, (0 : ℝ) < r → ∃ᶠ z in 𝓝[>] x,
      (z - x)⁻¹ * ((f z - ∫ y in a..z, g y) - (f x - ∫ y in a..x, g y)) < r := by
    intro x hx r hr
    have hxab : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
    have hxb : x < b := hx.2
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := h x hx (r / 4) (by linarith)
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := integral_average_ge_sub hg hxab hxb (by linarith : (0 : ℝ) < r / 4)
    have hδpos : 0 < min (min δ₁ δ₂) (b - x) := lt_min (lt_min hδ₁pos hδ₂pos) (sub_pos.mpr hxb)
    have hx1 : x - 1 < x := by linarith
    have hx2 : x < x + min (min δ₁ δ₂) (b - x) := by linarith
    have hev : ∀ᶠ z in 𝓝[>] x,
        (z - x)⁻¹ * ((f z - ∫ y in a..z, g y) - (f x - ∫ y in a..x, g y)) < r := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioo_mem_nhds hx1 hx2] with z hz hzx
      have hh0 : 0 < z - x := sub_pos.mpr hzx
      have hxz : x + (z - x) = z := by ring
      have hzδ : z - x < min (min δ₁ δ₂) (b - x) := by linarith [hz.2]
      have hz₁ : z - x < δ₁ := lt_of_lt_of_le hzδ (le_trans (min_le_left _ _) (min_le_left _ _))
      have hz₂ : z - x < δ₂ := lt_of_lt_of_le hzδ (le_trans (min_le_left _ _) (min_le_right _ _))
      have hzb : z ≤ b := by linarith [lt_of_lt_of_le hzδ (min_le_right _ _)]
      have hfbound : (f z - f x) / (z - x) ≤ g x + r / 4 :=
        (by have h := hδ₁ (z - x) ⟨hh0, hz₁⟩ (by linarith); rwa [hxz] at h)
      have hgbound : g x - r / 4 ≤ (z - x)⁻¹ * ∫ y in x..z, g y :=
        (by have h := hδ₂ (z - x) ⟨hh0, hz₂⟩ (by linarith); rwa [hxz] at h)
      have hzab : z ∈ Icc a b := ⟨le_trans hx.1 hzx.le, hzb⟩
      have hiz : IntervalIntegrable g volume a z := by
        have hcont : ContinuousOn g (uIcc a z) := by
          rw [uIcc_of_le (le_trans hx.1 hzx.le)]
          exact hg.mono (fun y hy => ⟨hy.1, le_trans hy.2 hzb⟩)
        exact hcont.intervalIntegrable
      have hix : IntervalIntegrable g volume a x := by
        have hcont : ContinuousOn g (uIcc a x) := by
          rw [uIcc_of_le hx.1]
          exact hg.mono (Icc_subset_Icc_right hx.2.le)
        exact hcont.intervalIntegrable
      have hPsub : (∫ y in a..z, g y) - (∫ y in a..x, g y) = ∫ y in x..z, g y :=
        intervalIntegral.integral_interval_sub_left hiz hix
      rw [sub_sub_sub_swap (f z) (∫ y in a..z, (g y)) (f x) (∫ y in a..x, (g y))]
      rw [inv_mul_sub (z - x) (f z - f x) ((∫ y in a..z, (g y)) - ∫ y in a..x, (g y)), hPsub]
      have hA : (f z - f x) * (z - x)⁻¹ ≤ g x + r / 4 := by
        rw [div_eq_mul_inv] at hfbound
        exact hfbound
      have hB : g x - r / 4 ≤ (∫ y in x..z, g y) * (z - x)⁻¹ := by
        rw [mul_comm]
        exact hgbound
      linarith
    exact hev.frequently
  have hgron := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun v : ℝ => f v - ∫ y in a..v, g y) (f' := fun _ => (0 : ℝ))
    (δ := f a) (K := 0) (ε := 0) (hf.sub hPc) (fun x hx r hr => hlim x hx r hr)
    (by simp [intervalIntegral.integral_same])
    (fun x _ => by norm_num)
  have hb := hgron b ⟨hab, le_rfl⟩
  rw [gronwallBound_K0] at hb
  simp only [zero_mul, add_zero] at hb
  linarith

theorem le_of_dini_interior {C : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hC : ContinuousOn C (Icc a b))
    (h : ∀ x ∈ Ioo a b, ∀ ε > 0, ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b →
      (C (x + h') - C x) / h' ≤ ε) :
    C b ≤ C a := by
  rcases eq_or_lt_of_le hab with hEq | hLt
  · rw [← hEq]
  have hkey : ∀ c ∈ Ioo a b, C b ≤ C c := by
    intro c hc
    have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hc.1.le le_rfl
    have h1 := le_integral_of_dini_right (f := C) (g := fun _ : ℝ => (0 : ℝ)) hc.2.le
      (hC.mono hsub) continuousOn_const ?_
    · simp only [intervalIntegral.integral_zero, sub_nonpos] at h1
      exact h1
    · intro y hy ε hε
      obtain ⟨δ, hδpos, hδ⟩ := h y ⟨lt_of_lt_of_le hc.1 hy.1, hy.2⟩ ε hε
      exact ⟨δ, hδpos, fun h' hh' hb' => by simpa using hδ h' hh' hb'⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδpos, hδ⟩ :=
    (Metric.continuousWithinAt_iff.mp (hC a ⟨le_rfl, hLt.le⟩)) ε hε
  have hpos : (0 : ℝ) < min (δ / 2) ((b - a) / 2) :=
    lt_min (by linarith) (by linarith)
  have hle : min (δ / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
  have hle' : min (δ / 2) ((b - a) / 2) ≤ δ / 2 := min_le_left _ _
  have hmem : a + min (δ / 2) ((b - a) / 2) ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hltb : a + min (δ / 2) ((b - a) / 2) < b := by linarith
  have hgta : a < a + min (δ / 2) ((b - a) / 2) := by linarith
  have hnear : C (a + min (δ / 2) ((b - a) / 2)) < C a + ε := by
    have hd : dist (a + min (δ / 2) ((b - a) / 2)) a < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have h1 := hδ hmem hd
    rw [Real.dist_eq, abs_lt] at h1
    linarith [h1.2]
  have h2 := hkey (a + min (δ / 2) ((b - a) / 2)) ⟨hgta, hltb⟩
  linarith

theorem le_of_dini_off_finset : ∀ (n : ℕ) (a b : ℝ) (C : ℝ → ℝ) (E : Finset ℝ),
    a ≤ b → ContinuousOn C (Icc a b) → E.card ≤ n →
    (∀ x ∈ Ioo a b, x ∉ E → ∀ ε > 0, ∃ δ > 0, ∀ h' ∈ Ioo (0 : ℝ) δ, x + h' ≤ b →
      (C (x + h') - C x) / h' ≤ ε) → C b ≤ C a := by
  intro n
  induction n with
  | zero =>
    intro a b C E hab hC hcard h
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hE
    exact le_of_dini_interior hab hC fun x hx => h x hx (by simp)
  | succ n ih =>
    intro a b C E hab hC hcard h
    by_cases hemp : E.filter (fun x => a < x ∧ x < b) = ∅
    · refine le_of_dini_interior hab hC fun x hx => h x hx fun hxE => ?_
      have hm : x ∈ E.filter (fun y => a < y ∧ y < b) := Finset.mem_filter.mpr ⟨hxE, hx⟩
      rw [hemp] at hm
      exact Finset.notMem_empty x hm
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      rw [Finset.mem_filter] at he
      obtain ⟨heE, hae, heb⟩ := he
      have hcard₁ : (E.filter (fun x => a < x ∧ x < e)).card ≤ n := by
        have hsub : E.filter (fun x => a < x ∧ x < e) ⊆ E.erase e := by
          intro y hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨ne_of_lt hy.2.2, hy.1⟩
        have h1 : (E.filter (fun x => a < x ∧ x < e)).card ≤ (E.erase e).card :=
          Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem heE] at h1
        omega
      have hcard₂ : (E.filter (fun x => e < x ∧ x < b)).card ≤ n := by
        have hsub : E.filter (fun x => e < x ∧ x < b) ⊆ E.erase e := by
          intro y hy
          rw [Finset.mem_filter] at hy
          exact Finset.mem_erase.mpr ⟨ne_of_gt hy.2.1, hy.1⟩
        have h1 : (E.filter (fun x => e < x ∧ x < b)).card ≤ (E.erase e).card :=
          Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem heE] at h1
        omega
      have h1 : C e ≤ C a := ih a e C (E.filter (fun x => a < x ∧ x < e)) hae.le
        (hC.mono (Icc_subset_Icc le_rfl heb.le)) hcard₁
        (fun x hx hxE ε hε => by
          obtain ⟨δ, hδpos, hδ⟩ := h x ⟨hx.1, lt_trans hx.2 heb⟩
            (fun hxE' => hxE (Finset.mem_filter.mpr ⟨hxE', hx⟩)) ε hε
          exact ⟨δ, hδpos, fun h' hh' hxe => hδ h' hh' (le_trans hxe heb.le)⟩)
      have h2 : C b ≤ C e := ih e b C (E.filter (fun x => e < x ∧ x < b)) heb.le
        (hC.mono (Icc_subset_Icc hae.le le_rfl)) hcard₂
        (fun x hx hxE => h x ⟨lt_trans hae hx.1, hx.2⟩
          (fun hxE' => hxE (Finset.mem_filter.mpr ⟨hxE', hx⟩)))
      linarith

theorem area_comparison_ode (A rho F : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hA : ContinuousOn A (Icc s t)) (hrho : ContinuousOn rho (Icc s t))
    (hF : ContinuousOn F (Icc s t)) (exceptional : Finset ℝ)
    (hDini : ∀ v ∈ Ico s t, v ∉ exceptional → ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ t →
        (A (v + h) - A v) / h ≤ -rho v * A v + F v + ε) :
    Real.exp (∫ w in s..t, rho w) * A t ≤ A s +
      ∫ v in s..t, Real.exp (∫ w in s..v, rho w) * F v := by
  have hφc : ContinuousOn (fun v : ℝ => Real.exp (∫ w in s..v, rho w)) (Icc s t) := by
    have hpr : ContinuousOn (fun v : ℝ => ∫ w in s..v, rho w) (Icc s t) := by
      have hgu : IntegrableOn rho (uIcc s t) volume := by
        rw [uIcc_of_le hst]
        exact hrho.integrableOn_compact isCompact_Icc
      simpa only [uIcc_of_le hst] using intervalIntegral.continuousOn_primitive_interval hgu
    exact Real.continuous_exp.comp_continuousOn hpr
  have hWF : ContinuousOn (fun v : ℝ => Real.exp (∫ w in s..v, rho w) * F v) (Icc s t) :=
    hφc.mul hF
  have hPPc : ContinuousOn (fun v : ℝ => ∫ w in s..v,
      Real.exp (∫ z in s..w, rho z) * F w) (Icc s t) := by
    have hgu : IntegrableOn (fun w : ℝ => Real.exp (∫ z in s..w, rho z) * F w)
        (uIcc s t) volume := by
      rw [uIcc_of_le hst]
      exact hWF.integrableOn_compact isCompact_Icc
    simpa only [uIcc_of_le hst] using intervalIntegral.continuousOn_primitive_interval hgu
  have hCc : ContinuousOn (fun v : ℝ => Real.exp (∫ w in s..v, rho w) * A v
      - ∫ w in s..v, Real.exp (∫ z in s..w, rho z) * F w) (Icc s t) :=
    (hφc.mul hA).sub hPPc
  have hDiniC : ∀ x ∈ Ioo s t, x ∉ exceptional → ∀ target > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, x + h ≤ t →
        ((fun v : ℝ => Real.exp (∫ w in s..v, rho w) * A v
            - ∫ w in s..v, Real.exp (∫ z in s..w, rho z) * F w) (x + h)
          - (fun v : ℝ => Real.exp (∫ w in s..v, rho w) * A v
            - ∫ w in s..v, Real.exp (∫ z in s..w, rho z) * F w) x) / h ≤ target := by
    intro x hx hxE target htarget
    have hxIcc : x ∈ Icc s t := ⟨hx.1.le, hx.2.le⟩
    set φx : ℝ := Real.exp (∫ w in s..x, rho w) with hφx
    set B : ℝ := -rho x * A x + F x with hB
    set K : ℝ := |φx| + |B| + |A x| + 1 with hK
    set ε : ℝ := min (target / (10 * K)) 1 with hε
    have hK1 : 1 ≤ K := by
      rw [hK]
      have h1 := abs_nonneg φx
      have h2 := abs_nonneg B
      have h3 := abs_nonneg (A x)
      linarith only [h1, h2, h3]
    have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    have hεpos : 0 < ε := by
      rw [hε]
      exact lt_min (div_pos htarget (by linarith only [hKpos])) one_pos
    have hε1 : ε ≤ 1 := by rw [hε]; exact min_le_right _ _
    have hε2 : ε ≤ target / (10 * K) := by rw [hε]; exact min_le_left _ _
    obtain ⟨δa, hδapos, hδa⟩ := hDini x ⟨hx.1.le, hx.2⟩ hxE ε hεpos
    obtain ⟨δb, hδbpos, hδb⟩ := (Metric.continuousWithinAt_iff.mp (hφc x hxIcc)) ε hεpos
    obtain ⟨δc, hδcpos, hδc⟩ := exp_integral_deriv_bound hrho hx hεpos
    obtain ⟨δd, hδdpos, hδd⟩ := integral_average_ge_sub hWF hxIcc hx.2 hεpos
    refine ⟨min δa (min δb (min δc δd)),
      lt_min hδapos (lt_min hδbpos (lt_min hδcpos hδdpos)), ?_⟩
    intro h hh hb
    have hha : h < δa := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hhb : h < δb := lt_of_lt_of_le hh.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have hhc : h < δc :=
      lt_of_lt_of_le hh.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hhd : h < δd :=
      lt_of_lt_of_le hh.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hS : (A (x + h) - A x) / h ≤ B + ε := hδa h ⟨hh.1, hha⟩ hb
    have hφdist : |Real.exp (∫ w in s..(x + h), rho w) - φx| ≤ ε := by
      have hzh : x + h ∈ Icc s t := ⟨le_trans hx.1.le (le_add_of_nonneg_right hh.1.le), hb⟩
      have hd : dist (x + h) x < δb := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
        exact hhb
      have h1 := hδb hzh hd
      rw [Real.dist_eq, ← hφx] at h1
      exact le_of_lt h1
    have hder : |(Real.exp (∫ w in s..(x + h), rho w) - φx) / h - φx * rho x| ≤ ε := by
      have h1 := hδc h ⟨hh.1, hhc⟩ hb
      rw [← hφx] at h1
      exact le_of_lt h1
    have hIge : φx * F x - ε ≤ h⁻¹ * ∫ w in x..(x + h),
        (Real.exp (∫ z in s..w, rho z) * F w) := by
      have h1 := hδd h ⟨hh.1, hhd⟩ hb
      rw [← hφx] at h1
      exact h1
    have hIzx : IntervalIntegrable (fun w : ℝ => Real.exp (∫ z in s..w, rho z) * F w)
        volume s (x + h) := by
      have hcont : ContinuousOn (fun w : ℝ => Real.exp (∫ z in s..w, rho z) * F w)
          (uIcc s (x + h)) := by
        rw [uIcc_of_le (le_trans hx.1.le (le_add_of_nonneg_right hh.1.le))]
        exact hWF.mono (fun y hy => ⟨hy.1, le_trans hy.2 hb⟩)
      exact hcont.intervalIntegrable
    have hIx : IntervalIntegrable (fun w : ℝ => Real.exp (∫ z in s..w, rho z) * F w)
        volume s x := by
      have hcont : ContinuousOn (fun w : ℝ => Real.exp (∫ z in s..w, rho z) * F w)
          (uIcc s x) := by
        rw [uIcc_of_le hx.1.le]
        exact hWF.mono (Icc_subset_Icc le_rfl hx.2.le)
      exact hcont.intervalIntegrable
    have hIsub : (∫ w in s..(x + h), (Real.exp (∫ z in s..w, rho z) * F w))
        - (∫ w in s..x, (Real.exp (∫ z in s..w, rho z) * F w))
        = ∫ w in x..(x + h), (Real.exp (∫ z in s..w, rho z) * F w) :=
      intervalIntegral.integral_interval_sub_left hIzx hIx
    rw [div_eq_mul_inv]
    dsimp only
    rw [area_expansion h (Real.exp (∫ w in s..(x + h), rho w)) φx (A (x + h)) (A x)
      (∫ w in s..(x + h), (Real.exp (∫ z in s..w, rho z) * F w))
      (∫ w in s..x, (Real.exp (∫ z in s..w, rho z) * F w))
      (∫ w in x..(x + h), (Real.exp (∫ z in s..w, rho z) * F w)) hIsub]
    exact area_comparison_error_bound
      (Real.exp (∫ w in s..(x + h), rho w)) φx (A x) (rho x) (F x) B K ε target
      ((A (x + h) - A x) / h)
      ((Real.exp (∫ w in s..(x + h), rho w) - φx) / h)
      ((∫ w in x..(x + h), (Real.exp (∫ z in s..w, rho z) * F w)) * h⁻¹)
      hB hK hK1 hKpos hεpos hε1 hε2 htarget (Real.exp_pos _).le hS hφdist hder
      (by rwa [mul_comm h⁻¹] at hIge)
  have hmain := le_of_dini_off_finset exceptional.card s t (fun v : ℝ =>
      Real.exp (∫ w in s..v, rho w) * A v
        - ∫ w in s..v, Real.exp (∫ z in s..w, rho z) * F w)
    exceptional hst hCc le_rfl hDiniC
  have h0 : (∫ w in s..s, Real.exp (∫ z in s..w, rho z) * F w) = 0 :=
    intervalIntegral.integral_same
  have hs : Real.exp (∫ w in s..s, rho w) = 1 := by rw [intervalIntegral.integral_same, Real.exp_zero]
  simp only [hs, h0, sub_zero, one_mul] at hmain
  exact sub_le_iff_le_add.mp hmain

theorem integral_comparison_of_uniform_limit
    {A F : ℕ → ℝ → ℝ} {Ainf Finf rho : ℝ → ℝ} {a b : ℝ}
    (hconvA : TendstoUniformlyOn A Ainf atTop (Icc a b))
    (hconvF : TendstoUniformlyOn F Finf atTop (Icc a b))
    (hA : ∀ n, ContinuousOn (A n) (Icc a b))
    (hF : ∀ n, ContinuousOn (F n) (Icc a b))
    (hrho : ContinuousOn rho (Icc a b))
    (hDini : ∀ n, ∃ E : Finset ℝ, ∀ v ∈ Ioo a b, v ∉ E → ∀ ε > 0,
      ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ b →
        (A n (v + h) - A n v) / h ≤ -rho v * A n v + F n v + ε) :
    ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      Real.exp (∫ v in s..t, rho v) * Ainf t ≤ Ainf s +
        ∫ v in s..t, Real.exp (∫ w in s..v, rho w) * Finf v := by
  intro s t has hst htb
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc has htb
  have hconvA' : TendstoUniformlyOn A Ainf atTop (Icc s t) := hconvA.mono hsub
  have hconvF' : TendstoUniformlyOn F Finf atTop (Icc s t) := hconvF.mono hsub
  have hAt : Tendsto (fun n => A n t) atTop (𝓝 (Ainf t)) :=
    hconvA'.tendsto_at ⟨hst, le_rfl⟩
  have hAs : Tendsto (fun n => A n s) atTop (𝓝 (Ainf s)) :=
    hconvA'.tendsto_at ⟨le_rfl, hst⟩
  have hφcont : ContinuousOn (fun v : ℝ => Real.exp (∫ w in s..v, rho w)) (Icc s t) := by
    have hpr : ContinuousOn (fun v : ℝ => ∫ w in s..v, rho w) (Icc s t) := by
      have hgu : IntegrableOn rho (uIcc s t) volume := by
        rw [uIcc_of_le hst]
        exact (hrho.mono hsub).integrableOn_compact isCompact_Icc
      simpa only [uIcc_of_le hst] using intervalIntegral.continuousOn_primitive_interval hgu
    exact Real.continuous_exp.comp_continuousOn hpr
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφcont
  let K : ℝ := max C 0 + 1
  have hKpos : 0 < K := by positivity
  have hKbound : ∀ v ∈ Icc s t, ‖Real.exp (∫ w in s..v, rho w)‖ ≤ K := by
    intro v hv
    exact (hC v hv).trans (by dsimp only [K]; linarith [le_max_left C 0])
  have hφF : TendstoUniformlyOn
      (fun n v => Real.exp (∫ w in s..v, rho w) * F n v)
      (fun v => Real.exp (∫ w in s..v, rho w) * Finf v) atTop (Icc s t) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconvF' (ε / (K + 1))
      (div_pos hε (by positivity))] with n hn v hv
    have hn' := hn v hv
    rw [Real.dist_eq] at hn' ⊢
    have h1 : |Real.exp (∫ w in s..v, rho w)| ≤ K := by
      simpa only [Real.norm_eq_abs] using hKbound v hv
    calc
      |Real.exp (∫ w in s..v, rho w) * Finf v -
          Real.exp (∫ w in s..v, rho w) * F n v|
          = |Real.exp (∫ w in s..v, rho w)| * |Finf v - F n v| := by
            rw [← mul_sub, abs_mul]
      _ ≤ K * (ε / (K + 1)) := mul_le_mul h1 (le_of_lt hn')
        (abs_nonneg _) (by positivity)
      _ = ε * (K / (K + 1)) := by ring
      _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]
        linarith
      _ = ε := by ring
  have hInt : Tendsto
      (fun n => ∫ v in s..t, Real.exp (∫ w in s..v, rho w) * F n v) atTop
      (𝓝 (∫ v in s..t, Real.exp (∫ w in s..v, rho w) * Finf v)) := by
    refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
      (μ := volume) (a := s) (b := t) (Eventually.of_forall ?_) ?_
    · intro n
      rw [uIcc_of_le hst]
      exact hφcont.mul ((hF n).mono hsub)
    · simpa only [uIcc_of_le hst] using hφF
  have hleft : Tendsto
      (fun n => Real.exp (∫ v in s..t, rho v) * A n t) atTop
      (𝓝 (Real.exp (∫ v in s..t, rho v) * Ainf t)) :=
    tendsto_const_nhds.mul hAt
  have hright : Tendsto
      (fun n => A n s + ∫ v in s..t, Real.exp (∫ w in s..v, rho w) * F n v) atTop
      (𝓝 (Ainf s + ∫ v in s..t, Real.exp (∫ w in s..v, rho w) * Finf v)) :=
    hAs.add hInt
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun n => ?_)
  obtain ⟨E, hE⟩ := hDini n
  have hAn : ContinuousOn (A n) (Icc s t) := (hA n).mono hsub
  have hFn : ContinuousOn (F n) (Icc s t) := (hF n).mono hsub
  have hrho' : ContinuousOn rho (Icc s t) := hrho.mono hsub
  refine area_comparison_ode (A n) rho (F n) s t hst hAn hrho' hFn (insert s E) ?_
  intro v hv hvE ε hε
  have hvs : s < v := by
    rcases hv.1.eq_or_lt with h | h
    · exact absurd (h ▸ Finset.mem_insert_self s E) hvE
    · exact h
  have hva : v ∈ Ioo a b := ⟨has.trans_lt hvs, hv.2.trans_le htb⟩
  have hvE' : v ∉ E := fun h => hvE (Finset.mem_insert_of_mem h)
  obtain ⟨δ, hδpos, hδ⟩ := hE v hva hvE' ε hε
  exact ⟨δ, hδpos, fun h hh hvt => hδ h hh (hvt.trans htb)⟩

theorem upperRightDiniLE_of_slopeBound {W : ℝ → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    (hWt : 0 ≤ W t) (h : DifferentialGeometry.Topology.ThreeManifold.UpperRightDiniSlopeBound W c t) :
    UpperRightDiniLE W t (-2 * Real.pi + 3 * W t / (4 * (t + c))) := by
  obtain ⟨m, hm, hbound⟩ := h
  exact DifferentialGeometry.Analysis.upperRightDiniLE_of_incrementBound
    hc ht (Filter.EventuallyEq.refl (𝓝[>] t) W) rfl hWt hm hbound

theorem scalarComparisonHypotheses_of_slopeBound {c H : ℝ} {E : Set ℝ} {W : ℝ → ℝ}
    (hc : 0 < c) (hH : 0 < H) (hfinite : E.Finite) (hsub : E ⊆ Ioc 0 H)
    (hnonneg : ∀ t ∈ Icc 0 H, 0 ≤ W t)
    (hcont : ∀ t ∈ Icc 0 H, t ∉ E → ContinuousWithinAt W (Icc 0 H) t)
    (hrcont : ∀ t ∈ Ico 0 H, ContinuousWithinAt W (Ici t) t)
    (hjump : ∀ e ∈ E, (W e : EReal) ≤ liminf (fun s => (W s : EReal)) (𝓝[<] e))
    (hslope : ∀ t ∈ Ico 0 H, t ∉ E → DifferentialGeometry.Topology.ThreeManifold.UpperRightDiniSlopeBound W c t) :
    ScalarComparisonHypotheses c H E W where
  c_pos := hc
  horizon_pos := hH
  finite_events := hfinite
  events_subset := hsub
  nonneg := hnonneg
  continuous := hcont
  right_continuous := hrcont
  incoming_jump := hjump
  dini := fun t ht htE =>
    upperRightDiniLE_of_slopeBound hc ht.1 (hnonneg t ⟨ht.1, ht.2.le⟩) (hslope t ht htE)

end DifferentialGeometry.Analysis.ODE

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem tendsto_div_atTop_nhds_zero_of_sq_div_le
    {L R : ℕ → ℝ} {A : ℝ} (_hA : 0 < A) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop) (hLR : ∀ n, L n ^ 2 / R n ≤ A) :
    Tendsto (fun n => L n / R n) atTop (𝓝 0) := by
  have hLpos : ∀ᶠ n in atTop, 0 < L n := hL.eventually_gt_atTop 0
  have hzero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hbound : Tendsto (fun n => A / L n) atTop (𝓝 0) := hL.const_div_atTop A
  have hnonneg : ∀ᶠ n in atTop, (0 : ℝ) ≤ L n / R n := by
    filter_upwards [hLpos] with n hn
    exact div_nonneg hn.le (hR n).le
  have hratio : ∀ᶠ n in atTop, L n / R n ≤ A / L n := by
    filter_upwards [hLpos] with n hn
    have heq : L n / R n = (L n ^ 2 / R n) / L n := by
      field_simp [hn.ne', (hR n).ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (hLR n) hn.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero hbound hnonneg hratio

theorem nrDoubling_of_blockRatio {nr : ℝ → ℝ} {b : ℝ} (hb : 4 / 3 ≤ b)
    (hanti : AntitoneOn nr (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 < nr t)
    (hratio : ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → nr (b ^ k) ≤ C * nr (b ^ (k + 1))) :
    ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → nr (3 * t / 4) ≤ C * nr t := by
  obtain ⟨C, k₀, hC⟩ := hratio
  have hb1 : 1 < b := by linarith
  have hbpos : 0 < b := by linarith
  have hpow : ∀ k : ℕ, 0 < b ^ k := fun k => pow_pos hbpos k
  have hCpos : 0 < C := by
    have h1 := hC k₀ le_rfl
    have h2 := hpos (b ^ k₀) (hpow k₀).le
    have h3 := hpos (b ^ (k₀ + 1)) (hpow (k₀ + 1)).le
    by_contra hneg
    have hneg' := not_lt.mp hneg
    nlinarith
  refine ⟨C * C, b ^ (k₀ + 1), fun t ht => ?_⟩
  have ht1 : 1 ≤ t := le_trans (one_le_pow₀ hb1.le) ht
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ht1 hb1
  have hn : k₀ + 1 ≤ n := by
    by_contra hlt
    have hlt' := not_le.mp hlt
    have : b ^ (n + 1) ≤ b ^ (k₀ + 1) := pow_le_pow_right₀ hb1.le (by omega)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : k₀ ≤ m := by omega
  have e1 := hC m hm
  have e2 := hC (m + 1) (by omega)
  have hbm : b ^ m ≤ 3 * t / 4 := by
    have h1 : b ^ (m + 1) = b * b ^ m := by ring
    have h2 : 4 / 3 * b ^ m ≤ b * b ^ m := mul_le_mul_of_nonneg_right hb (hpow m).le
    linarith
  have hnr1 : nr (3 * t / 4) ≤ nr (b ^ m) :=
    hanti (mem_Ici.mpr (hpow m).le) (mem_Ici.mpr (by linarith [hpow m])) hbm
  have hnr2 : nr t ≥ nr (b ^ (m + 1 + 1)) :=
    hanti (mem_Ici.mpr (by linarith)) (mem_Ici.mpr (hpow _).le) hn2.le
  calc nr (3 * t / 4) ≤ nr (b ^ m) := hnr1
    _ ≤ C * nr (b ^ (m + 1)) := e1
    _ ≤ C * (C * nr (b ^ (m + 1 + 1))) := mul_le_mul_of_nonneg_left e2 hCpos.le
    _ = C * C * nr (b ^ (m + 1 + 1)) := by ring
    _ ≤ C * C * nr t := mul_le_mul_of_nonneg_left hnr2 (mul_nonneg hCpos.le hCpos.le)

theorem nrDoubling_of_blockRatio_two {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < nr t)
    (hratio : ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      nr ((2 : ℝ) ^ k) ≤ C * nr ((2 : ℝ) ^ (k + 1))) :
    ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → nr (3 * t / 4) ≤ C * nr t :=
  nrDoubling_of_blockRatio (b := 2) (by norm_num) hanti hpos hratio

theorem seedScale_of_blockRatio {nr : ℝ → ℝ} (hanti : AntitoneOn nr (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < nr t)
    (hratio : ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      nr ((3 : ℝ) ^ k) ≤ C * nr ((3 : ℝ) ^ (k + 1)))
    {Tn r : ℕ → ℝ} (hT : ∀ n, 2 * r n ^ 2 < Tn n) (hlate : Tendsto Tn atTop atTop)
    (hrat : Tendsto (fun n => r n / nr (Tn n)) atTop atTop) :
    ∀ᶠ n in atTop, ∀ v : ℝ, Tn n - r n ^ 2 / 2 ≤ v → v ≤ Tn n → nr v ≤ r n := by
  obtain ⟨C, T₀, hC⟩ := nrDoubling_of_blockRatio (b := 3) (by norm_num) hanti hpos hratio
  filter_upwards [hlate.eventually_ge_atTop T₀, hrat.eventually_ge_atTop (max C 0)] with
    n hTn hrat'
  intro v hv1 _hv2
  have hTn2 := hT n
  have hTpos : 0 < Tn n := by nlinarith [sq_nonneg (r n)]
  have h34 : 3 * Tn n / 4 ≤ v := by nlinarith
  have h1 : nr v ≤ nr (3 * Tn n / 4) :=
    hanti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by linarith)) h34
  have h2 := hC (Tn n) hTn
  have hnrpos := hpos (Tn n) hTpos.le
  have h3 : max C 0 * nr (Tn n) ≤ r n := (le_div_iff₀ hnrpos).mp hrat'
  have h4 : C * nr (Tn n) ≤ max C 0 * nr (Tn n) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hnrpos.le
  linarith

end DifferentialGeometry.Analysis

namespace DifferentialGeometry.Analysis.Asymptotics

theorem hRr_of_selection {xs R r : ℕ → ℝ} (hRQ : ∀ n, xs n ≤ R n)
    (hdiv : Tendsto (fun n => xs n * r n ^ 2) atTop atTop) :
    Tendsto (fun n => R n * r n ^ 2) atTop atTop :=
  tendsto_atTop_mono (fun n => mul_le_mul_of_nonneg_right (hRQ n) (sq_nonneg _)) hdiv

theorem hRr_of_hRn1 (R : ℕ → ℝ) (hR1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n) {rX : ℝ}
    (hrX : 0 < rX) : Tendsto (fun n => R n * rX ^ 2) atTop atTop := by
  have hT : Tendsto R atTop atTop :=
    tendsto_atTop_mono (fun n => (le_add_of_nonneg_right zero_le_one).trans (hR1 n))
      tendsto_natCast_atTop_atTop
  exact hT.atTop_mul_const (pow_pos hrX 2)

theorem div_sqrt_lt_mul_of_tendsto_mul_sq_atTop {d s : ℕ → ℝ} (hd : ∀ i, 0 < d i)
    (hlarge : Tendsto (fun i => s i * d i ^ 2) atTop atTop)
    {L delta : ℝ} (hL : 0 < L) (hdelta : 0 < delta) :
    ∀ᶠ i in atTop, L / Real.sqrt (s i) < delta * d i := by
  have hLd : 0 < L / delta := div_pos hL hdelta
  have hd2 : ∀ i, 0 < d i ^ 2 := fun i => pow_pos (hd i) 2
  filter_upwards [hlarge.eventually_gt_atTop ((L / delta) ^ 2),
    hlarge.eventually_ge_atTop 1] with i hsq hone
  have hs_pos : 0 < s i := by nlinarith [hone, hd2 i]
  have hlt : L / delta < Real.sqrt (s i * d i ^ 2) := by
    rw [Real.lt_sqrt hLd.le]
    exact hsq
  have hsqrt : Real.sqrt (s i * d i ^ 2) = Real.sqrt (s i) * d i := by
    rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq (hd i).le]
  rw [hsqrt] at hlt
  have hmain : L < delta * (Real.sqrt (s i) * d i) := by
    have h := mul_lt_mul_of_pos_left hlt hdelta
    have heq : delta * (L / delta) = L := by field_simp
    rwa [heq] at h
  have hsqrt_pos : 0 < Real.sqrt (s i) := Real.sqrt_pos.mpr hs_pos
  rw [div_lt_iff₀ hsqrt_pos]
  calc L < delta * (Real.sqrt (s i) * d i) := hmain
    _ = delta * d i * Real.sqrt (s i) := by ring

theorem tendsto_neg_mul_atBot_of_theta
    {Q tSeq : ℕ → ℝ} {theta : ℝ} (htheta : 0 < theta)
    (hQ : Tendsto Q atTop atTop)
    (ht : ∀ i : ℕ, theta ≤ tSeq i) :
    Tendsto (fun i : ℕ => -(Q i * tSeq i)) atTop atBot := by
  rw [Filter.tendsto_neg_atBot_iff]
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (hQ.atTop_mul_const htheta)
  filter_upwards [hQ.eventually_ge_atTop 0] with i hi
  exact mul_le_mul_of_nonneg_left (ht i) hi

theorem tendsto_time_mul_scale {t r q : ℕ → ℝ} {H0 : ℝ} (hH0 : 0 < H0)
    (hr : ∀ n, 0 < r n) (ht : ∀ n, 0 < t n) (hq : ∀ n, 1 ≤ q n)
    (hratio : Tendsto (fun n => r n / Real.sqrt (t n)) atTop (𝓝 0)) :
    Tendsto (fun n => t n * (H0 * (r n ^ 2)⁻¹ * q n)) atTop atTop := by
  have hu0 : Tendsto (fun n => (r n / Real.sqrt (t n)) ^ 2) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hratio.pow 2
    · exact pow_pos (div_pos (hr n) (Real.sqrt_pos.mpr (ht n))) 2
  have hinv := (tendsto_inv_nhdsGT_zero.comp hu0).const_mul_atTop hH0
  refine tendsto_atTop_mono (fun n => ?_) hinv
  have hsq : Real.sqrt (t n) ^ 2 = t n := Real.sq_sqrt (ht n).le
  have hr2 : 0 < r n ^ 2 := pow_pos (hr n) 2
  have heq : ((r n / Real.sqrt (t n)) ^ 2)⁻¹ = t n * (r n ^ 2)⁻¹ := by
    rw [div_pow, hsq, inv_div, div_eq_mul_inv]
  change H0 * ((r n / Real.sqrt (t n)) ^ 2)⁻¹ ≤ t n * (H0 * (r n ^ 2)⁻¹ * q n)
  rw [heq]
  have hpos : 0 ≤ t n * (H0 * (r n ^ 2)⁻¹) :=
    mul_nonneg (ht n).le (mul_nonneg hH0.le (inv_nonneg.mpr hr2.le))
  nlinarith [hq n]

theorem hsepX_of_ratio (R scale δ : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hδ : Tendsto δ atTop (𝓝 0)) (hrat : ∀ n, R n < δ n ^ 2 * scale n) :
    ∀ M : ℝ, ∀ᶠ n in atTop, M * R n < scale n := by
  intro M
  have hM : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ2 : Tendsto (fun n => δ n ^ 2) atTop (𝓝 0) := by
    simpa using hδ.pow 2
  filter_upwards [hδ2.eventually (gt_mem_nhds (one_div_pos.mpr hM))] with n hn
  have hRn := hR n
  have hrn := hrat n
  have hs : 0 < scale n := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith [sq_nonneg (δ n)]
  have hk : max M 1 * δ n ^ 2 < 1 := by
    rw [lt_div_iff₀ hM] at hn
    linarith
  calc M * R n ≤ max M 1 * R n := mul_le_mul_of_nonneg_right (le_max_left _ _) hRn.le
    _ < max M 1 * (δ n ^ 2 * scale n) := mul_lt_mul_of_pos_left hrn hM
    _ = (max M 1 * δ n ^ 2) * scale n := by ring
    _ < 1 * scale n := mul_lt_mul_of_pos_right hk hs
    _ = scale n := one_mul _

end DifferentialGeometry.Analysis.Asymptotics

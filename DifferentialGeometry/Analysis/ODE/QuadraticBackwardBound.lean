module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Tactic.FieldSimp
public import DifferentialGeometry.Analysis.Calculus.Derivative.ClippedReciprocal

@[expose] public section

set_option autoImplicit false

open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.ODE

theorem le_of_quadratic_deriv_bound
    {r r' : ℝ → ℝ} {a b q A B t : ℝ} {C : ℝ≥0}
    (hA : 0 < A) (hB : 0 < B) (hqA : q ≤ A)
    (hc : ContinuousOn r (Icc a b))
    (hd : ∀ s ∈ Ioo a b, q < r s → HasDerivAt r (r' s) s)
    (hb : ∀ s ∈ Ioo a b, q < r s → |r' s| ≤ C * r s ^ 2)
    (hend : r b ≤ A) (ht : t ∈ Icc a b)
    (htime : C * (b - t) ≤ A⁻¹ - B⁻¹) : r t ≤ B := by
  have hlip := DifferentialGeometry.Analysis.lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc
    hA hc (fun s hs hAs => hd s hs (hqA.trans_lt hAs))
    (fun s hs hAs => hb s hs (hqA.trans_lt hAs))
  have hrec := hlip.dist_le_mul b ⟨ht.1.trans ht.2, le_rfl⟩ t ht
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2),
    max_eq_left hend] at hrec
  have hlow : B⁻¹ ≤ (max A (r t))⁻¹ := by linarith [(le_abs_self (A⁻¹ - (max A (r t))⁻¹))]
  exact (le_max_right _ _).trans
    ((inv_le_inv₀ hB (hA.trans_le (le_max_left _ _))).mp hlow)

theorem eventually_le_two_mul_of_tendstoUniformlyOn_of_quadratic_deriv_bound
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {r r' : ι → ℝ → X → ℝ} {rInf : X → ℝ}
    {q : ι → ℝ} {σ b ε : ℝ} {C : ℝ≥0}
    (htime : 6 * C * ε * max σ 1 ≤ 1)
    (hconv : TendstoUniformlyOn (fun i x => r i b x) rInf l K)
    (hlim : ∀ x ∈ K, rInf x ≤ σ)
    (hq : ∀ᶠ i in l, q i ≤ max σ 1)
    (hc : ∀ᶠ i in l, ∀ x ∈ K, ContinuousOn (fun t => r i t x) (Icc (b - ε) b))
    (hd : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - ε) b,
      q i < r i t x → HasDerivAt (fun s => r i s x) (r' i t x) t)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - ε) b,
      q i < r i t x → |r' i t x| ≤ C * r i t x ^ 2) :
    ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - ε) b, r i t x ≤ 2 * max σ 1 := by
  let Q := max σ 1
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_right _ _)
  have hclose := (Metric.tendstoUniformlyOn_iff.mp hconv) (Q / 2) (by positivity)
  filter_upwards [hq, hc, hd, hb, hclose] with i hiq hic hid hib hiclose
  intro x hx t ht
  have hend : r i b x ≤ (3 / 2 : ℝ) * Q := by
    have hdist := hiclose x hx
    rw [Real.dist_eq] at hdist
    have hsQ : σ ≤ Q := le_max_left _ _
    have hdiff := (abs_lt.mp hdist).1
    have hlimx := hlim x hx
    linarith
  apply le_of_quadratic_deriv_bound (q := q i) (r' := fun s => r' i s x)
    (by positivity : 0 < (3 / 2 : ℝ) * Q) (by positivity : 0 < 2 * Q)
    (by dsimp [Q] at *; linarith) (hic x hx) (hid x hx) (hib x hx) hend ht
  have hsmall : C * (b - t) ≤ (6 * Q)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (by positivity : 0 < 6 * Q)).mpr
    have htε : b - t ≤ ε := by linarith [ht.1]
    have hmul := mul_le_mul_of_nonneg_left htε C.coe_nonneg
    change 6 * C * ε * Q ≤ 1 at htime
    nlinarith
  have heq : ((3 / 2 : ℝ) * Q)⁻¹ - (2 * Q)⁻¹ = (6 * Q)⁻¹ := by
    field_simp
    ring
  rw [heq]
  exact hsmall

theorem eventually_le_two_mul_on_backward_interval_of_tendstoUniformlyOn
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {r r' : ι → ℝ → X → ℝ} {q : ι → ℝ} {σ b : ℝ} {C : ℝ≥0}
    (hC : 0 < C)
    (hconv : TendstoUniformlyOn (fun i x => r i b x) (fun _ => σ) l K)
    (hq : ∀ᶠ i in l, q i ≤ max σ 1)
    (hc : ∀ᶠ i in l, ∀ x ∈ K,
      ContinuousOn (fun t => r i t x) (Icc (b - (6 * C * max σ 1)⁻¹) b))
    (hd : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (6 * C * max σ 1)⁻¹) b,
      q i < r i t x → HasDerivAt (fun s => r i s x) (r' i t x) t)
    (hb : ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Ioo (b - (6 * C * max σ 1)⁻¹) b,
      q i < r i t x → |r' i t x| ≤ C * r i t x ^ 2) :
    0 < (6 * C * max σ 1)⁻¹ ∧
      ∀ᶠ i in l, ∀ x ∈ K, ∀ t ∈ Icc (b - (6 * C * max σ 1)⁻¹) b,
        r i t x ≤ 2 * max σ 1 := by
  have hQ : 0 < max σ 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hC' : 0 < (C : ℝ) := hC
  have hpos : 0 < 6 * (C : ℝ) * max σ 1 := by positivity
  refine ⟨inv_pos.mpr hpos, ?_⟩
  apply eventually_le_two_mul_of_tendstoUniformlyOn_of_quadratic_deriv_bound
    (σ := σ) (C := C) ?_ hconv (fun _ _ => le_rfl) hq hc hd hb
  have heq : 6 * C * (6 * C * max σ 1)⁻¹ * max σ 1 = 1 := by
    calc
      6 * C * (6 * C * max σ 1)⁻¹ * max σ 1 =
          (6 * C * max σ 1) * (6 * C * max σ 1)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hpos.ne'
  exact heq.le

theorem lipschitzOnWith_inv_max_of_piecewise_quadratic_deriv_bound
    {r r' : ℝ → ℝ} {a b q : ℝ} {C : ℝ≥0} {breaks : Finset ℝ}
    (hq : 0 < q) (hcont : ContinuousOn r (Icc a b))
    (hd : ∀ t ∈ Ioo a b, t ∉ breaks → q < r t → HasDerivAt r (r' t) t)
    (hb : ∀ t ∈ Ioo a b, t ∉ breaks → q < r t → |r' t| ≤ C * r t ^ 2) :
    LipschitzOnWith C (fun t => (max q (r t))⁻¹) (Icc a b) := by
  have key : ∀ n : ℕ, ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (breaks.filter (fun c => u < c ∧ c < v)).card ≤ n →
      dist ((max q (r u))⁻¹) ((max q (r v))⁻¹) ≤ C * dist u v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u v hau huv hvb hcard
      by_cases hbr : ∃ c ∈ breaks, u < c ∧ c < v
      · obtain ⟨c, hcB, huc, hcv⟩ := hbr
        have hmem2 : c ∈ breaks.filter (fun d => u < d ∧ d < v) := by
          simp only [Finset.mem_filter]
          exact ⟨hcB, huc, hcv⟩
        have hsub1 : breaks.filter (fun d => u < d ∧ d < c) ⊆
            breaks.filter (fun d => u < d ∧ d < v) := by
          intro d hdmem
          simp only [Finset.mem_filter] at hdmem ⊢
          exact ⟨hdmem.1, hdmem.2.1, hdmem.2.2.trans hcv⟩
        have hssub1 : breaks.filter (fun d => u < d ∧ d < c) ⊂
            breaks.filter (fun d => u < d ∧ d < v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub1, fun heq => ?_⟩
          rw [← heq] at hmem2
          simp only [Finset.mem_filter] at hmem2
          exact absurd hmem2.2.2 (lt_irrefl c)
        have hsub2 : breaks.filter (fun d => c < d ∧ d < v) ⊆
            breaks.filter (fun d => u < d ∧ d < v) := by
          intro d hdmem
          simp only [Finset.mem_filter] at hdmem ⊢
          exact ⟨hdmem.1, huc.trans hdmem.2.1, hdmem.2.2⟩
        have hssub2 : breaks.filter (fun d => c < d ∧ d < v) ⊂
            breaks.filter (fun d => u < d ∧ d < v) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub2, fun heq => ?_⟩
          rw [← heq] at hmem2
          simp only [Finset.mem_filter] at hmem2
          exact absurd hmem2.2.1 (lt_irrefl c)
        have h1 := ih (breaks.filter (fun d => u < d ∧ d < c)).card
          (by have := Finset.card_lt_card hssub1; omega)
          u c hau huc.le (hcv.le.trans hvb) le_rfl
        have h2 := ih (breaks.filter (fun d => c < d ∧ d < v)).card
          (by have := Finset.card_lt_card hssub2; omega)
          c v (hau.trans huc.le) hcv.le hvb le_rfl
        have hdist : dist u v = dist u c + dist c v := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr huv), abs_of_nonpos (sub_nonpos.mpr huc.le),
            abs_of_nonpos (sub_nonpos.mpr hcv.le)]
          ring
        calc dist ((max q (r u))⁻¹) ((max q (r v))⁻¹) ≤
              dist ((max q (r u))⁻¹) ((max q (r c))⁻¹) +
                dist ((max q (r c))⁻¹) ((max q (r v))⁻¹) := dist_triangle _ _ _
          _ ≤ C * dist u c + C * dist c v := add_le_add h1 h2
          _ = C * dist u v := by rw [hdist]; ring
      · have hnb : ∀ t, u < t → t < v → t ∉ breaks := fun t hut htv hmem =>
          hbr ⟨t, hmem, hut, htv⟩
        have hcont' : ContinuousOn r (Icc u v) := hcont.mono fun t ht =>
          ⟨hau.trans ht.1, ht.2.trans hvb⟩
        have hd' : ∀ t ∈ Ioo u v, q < r t → HasDerivAt r (r' t) t := fun t ht hqt =>
          hd t ⟨hau.trans_lt ht.1, ht.2.trans_le hvb⟩ (hnb t ht.1 ht.2) hqt
        have hb' : ∀ t ∈ Ioo u v, q < r t → |r' t| ≤ C * r t ^ 2 := fun t ht hqt =>
          hb t ⟨hau.trans_lt ht.1, ht.2.trans_le hvb⟩ (hnb t ht.1 ht.2) hqt
        have hlip := lipschitzOnWith_inv_max_of_quadratic_deriv_bound_Icc hq hcont' hd' hb'
        exact hlip.dist_le_mul u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u hu v hv
  rcases le_total u v with huv | hvu
  · exact key (breaks.filter (fun c => u < c ∧ c < v)).card u v hu.1 huv hv.2 le_rfl
  · rw [dist_comm u v, dist_comm ((max q (r u))⁻¹) ((max q (r v))⁻¹)]
    exact key (breaks.filter (fun c => v < c ∧ c < u)).card v u hv.1 hvu hu.2 le_rfl

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis

theorem derivWithin_const_mul_comp_affine_Iic
    {f : ℝ → ℝ} {T Q s : ℝ} (hQ : 0 < Q)
    (hf : DifferentiableWithinAt ℝ f (Iic (T + s / Q)) (T + s / Q)) :
    derivWithin (fun u => Q⁻¹ * f (T + u / Q)) (Iic s) s =
      Q⁻¹ ^ 2 * derivWithin f (Iic (T + s / Q)) (T + s / Q) := by
  have htime : HasDerivAt (fun u : ℝ => T + u / Q) Q⁻¹ s := by
    have hh : HasDerivAt (fun u : ℝ => u / Q) (1 / Q) s :=
      (hasDerivAt_id s).div_const Q
    rw [one_div] at hh
    exact hh.const_add T
  have hmaps : MapsTo (fun u : ℝ => T + u / Q) (Iic s) (Iic (T + s / Q)) := by
    intro u hu
    exact add_le_add_right (div_le_div_of_nonneg_right hu hQ.le) T
  have hd := (hf.hasDerivWithinAt.comp s htime.hasDerivWithinAt hmaps).const_mul Q⁻¹
  calc
    _ = Q⁻¹ * (derivWithin f (Iic (T + s / Q)) (T + s / Q) * Q⁻¹) :=
      hd.derivWithin (uniqueDiffWithinAt_Iic s)
    _ = _ := by ring

theorem abs_derivWithin_comp_affine_le_sq
    {f : ℝ → ℝ} {T Q s q C : ℝ} (hQ : 0 < Q)
    (hf : DifferentiableWithinAt ℝ f (Iic (T + s / Q)) (T + s / Q))
    (hb : q < f (T + s / Q) →
      |derivWithin f (Iic (T + s / Q)) (T + s / Q)| ≤ C * f (T + s / Q) ^ 2)
    (hhigh : q / Q < Q⁻¹ * f (T + s / Q)) :
    |derivWithin (fun u => Q⁻¹ * f (T + u / Q)) (Iic s) s| ≤
      C * (Q⁻¹ * f (T + s / Q)) ^ 2 := by
  have hh : q < f (T + s / Q) := by
    rw [inv_mul_eq_div] at hhigh
    exact (div_lt_div_iff_of_pos_right hQ).mp hhigh
  rw [derivWithin_const_mul_comp_affine_Iic hQ hf, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    Q⁻¹ ^ 2 * |derivWithin f (Iic (T + s / Q)) (T + s / Q)| ≤
        Q⁻¹ ^ 2 * (C * f (T + s / Q) ^ 2) :=
      mul_le_mul_of_nonneg_left (hb hh) (sq_nonneg _)
    _ = _ := by ring

theorem abs_derivWithin_le_sq_iff_comp_affine
    {f : ℝ → ℝ} {T Q s C : ℝ} (hQ : 0 < Q)
    (hf : DifferentiableWithinAt ℝ f (Iic (T + s / Q)) (T + s / Q)) :
    (|derivWithin f (Iic (T + s / Q)) (T + s / Q)| ≤ C * f (T + s / Q) ^ 2) ↔
      |derivWithin (fun u => Q⁻¹ * f (T + u / Q)) (Iic s) s| ≤
        C * (Q⁻¹ * f (T + s / Q)) ^ 2 := by
  rw [derivWithin_const_mul_comp_affine_Iic hQ hf, abs_mul]
  simp only [abs_of_nonneg (sq_nonneg (Q⁻¹))]
  have heq : C * (Q⁻¹ * f (T + s / Q)) ^ 2 = Q⁻¹ ^ 2 * (C * f (T + s / Q) ^ 2) := by ring
  rw [heq]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos (inv_pos.mpr hQ))).symm

theorem abs_derivWithin_le_sq_iff_of_eventuallyEq_comp_affine
    {f fhat : ℝ → ℝ} {T Q s C : ℝ} (hQ : 0 < Q)
    (hf : DifferentiableWithinAt ℝ f (Iic (T + s / Q)) (T + s / Q))
    (heq : fhat =ᶠ[𝓝[Iic s] s] fun u => Q⁻¹ * f (T + u / Q)) :
    (|derivWithin f (Iic (T + s / Q)) (T + s / Q)| ≤ C * f (T + s / Q) ^ 2) ↔
      |derivWithin fhat (Iic s) s| ≤ C * fhat s ^ 2 := by
  rw [heq.derivWithin_eq_of_mem (mem_Iic.mpr le_rfl),
    heq.eq_of_nhdsWithin (mem_Iic.mpr le_rfl)]
  exact abs_derivWithin_le_sq_iff_comp_affine hQ hf

theorem abs_derivWithin_le_sq_iff_of_eqOn_comp_affine_Icc
    {f fhat : ℝ → ℝ} {T Q a b s C : ℝ} (hQ : 0 < Q)
    (hf : DifferentiableWithinAt ℝ f (Iic (T + s / Q)) (T + s / Q))
    (heq : EqOn fhat (fun u => Q⁻¹ * f (T + u / Q)) (Icc a b))
    (hs : s ∈ Ioc a b) :
    (|derivWithin f (Iic (T + s / Q)) (T + s / Q)| ≤ C * f (T + s / Q) ^ 2) ↔
      |derivWithin fhat (Iic s) s| ≤ C * fhat s ^ 2 := by
  apply abs_derivWithin_le_sq_iff_of_eventuallyEq_comp_affine hQ hf
  filter_upwards [Icc_mem_nhdsLE_of_mem hs] with u hu
  exact heq hu

theorem differentiableWithinAt_of_eqOn_comp_affine_Icc
    {f fhat : ℝ → ℝ} {T Q a b s : ℝ} (hQ : 0 < Q)
    (hfhat : DifferentiableWithinAt ℝ fhat (Icc a b) s)
    (heq : EqOn fhat (fun u => Q⁻¹ * f (T + u / Q)) (Icc a b))
    (hs : s ∈ Ioc a b) :
    DifferentiableWithinAt ℝ f (Iic (T + s / Q)) (T + s / Q) := by
  have hback : Q * (T + s / Q - T) = s := by field_simp; ring
  have hdhat : DifferentiableWithinAt ℝ fhat (Iic s) (Q * (T + s / Q - T)) := by
    rw [hback]
    exact hfhat.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem hs)
  have hdback : DifferentiableWithinAt ℝ (fun t => Q * (t - T))
      (Iic (T + s / Q)) (T + s / Q) := by fun_prop
  have hmaps : MapsTo (fun t => Q * (t - T)) (Iic (T + s / Q)) (Iic s) := by
    intro t ht
    change Q * (t - T) ≤ s
    rw [← hback]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht T) hQ.le
  have hd := (hdhat.comp (T + s / Q) hdback hmaps).const_mul Q
  apply hd.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
  have hphys : T + s / Q ∈ Ioc (T + a / Q) (T + b / Q) := by
    constructor
    · have h := div_lt_div_of_pos_right hs.1 hQ
      linarith
    · have h := div_le_div_of_nonneg_right hs.2 hQ.le
      linarith
  filter_upwards [Icc_mem_nhdsLE_of_mem hphys] with t ht
  have hnorm : Q * (t - T) ∈ Icc a b := by
    constructor
    · have h := (div_le_iff₀ hQ).mp (show a / Q ≤ t - T by linarith [ht.1])
      nlinarith
    · have h := (le_div_iff₀ hQ).mp (show t - T ≤ b / Q by linarith [ht.2])
      nlinarith
  have htime : T + Q * (t - T) / Q = t := by field_simp; ring
  have hvalue := heq hnorm
  dsimp only at hvalue
  rw [htime] at hvalue
  change f t = Q * fhat (Q * (t - T))
  rw [hvalue, ← mul_assoc, mul_inv_cancel₀ hQ.ne', one_mul]

end DifferentialGeometry.Analysis

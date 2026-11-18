module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Analysis.Calculus.SecondDifference

@[expose] public section

section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem limsup_right_slope_le_of_upper_contact
    {f F : ℝ → ℝ} {x d : ℝ} (hF : HasDerivAt F d x)
    (hle : ∀ᶠ t in 𝓝[>] x, f t ≤ F t) (heq : f x = F x) :
    limsup (fun t => (slope f x t : EReal)) (𝓝[>] x) ≤ (d : EReal) := by
  have hsl : (fun t => (slope f x t : EReal)) ≤ᶠ[𝓝[>] x]
      (fun t => (slope F x t : EReal)) := by
    filter_upwards [hle, self_mem_nhdsWithin] with t ht hxt
    apply EReal.coe_le_coe_iff.mpr
    rw [slope_def_field, slope_def_field, heq]
    exact div_le_div_of_nonneg_right (sub_le_sub_right ht _) (sub_nonneg.mpr (le_of_lt hxt))
  have ht : Tendsto (slope F x) (𝓝[>] x) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Ioi x from lt_irrefl x)).mp
      hF.hasDerivWithinAt
  exact (limsup_le_limsup hsl).trans_eq
    ((continuous_coe_real_ereal.tendsto d).comp ht).limsup_eq

theorem limsup_right_slope_dist_le_of_upper_contact
    {X : Type*} {ρ : ℝ → X → X → ℝ}
    {x y : ℝ → X} {φ : ℝ → ℝ} {τ d vx vy : ℝ}
    (hcontact : φ τ = ρ τ (x τ) (y τ))
    (hupper : ∀ᶠ s in 𝓝[>] τ, ρ s (x τ) (y τ) ≤ φ s)
    (htri : ∀ᶠ s in 𝓝[>] τ,
      ρ s (x s) (y s) ≤ ρ s (x s) (x τ) + ρ s (x τ) (y τ) + ρ s (y τ) (y s))
    (hφ : HasDerivWithinAt φ d (Ioi τ) τ)
    (hx : ∀ ε > 0, ∀ᶠ s in 𝓝[>] τ,
      ρ s (x s) (x τ) / (s - τ) < vx + ε)
    (hy : ∀ ε > 0, ∀ᶠ s in 𝓝[>] τ,
      ρ s (y τ) (y s) / (s - τ) < vy + ε) :
    limsup (fun s => (slope (fun u => ρ u (x u) (y u)) τ s : EReal))
      (𝓝[>] τ) ≤ (d + vx + vy : EReal) := by
  have hevent : ∀ ε > 0, ∀ᶠ s in 𝓝[>] τ,
      slope (fun u => ρ u (x u) (y u)) τ s < d + vx + vy + ε := by
    intro ε hε
    let q : ℝ := ε / 3
    have hq : 0 < q := by
      dsimp only [q]
      positivity
    have hφslope : ∀ᶠ s in 𝓝[>] τ, slope φ τ s < d + q :=
      ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hφ).eventually_lt_const
        (by linarith)
    filter_upwards [hupper, htri, hx q hq, hy q hq, hφslope,
      self_mem_nhdsWithin] with s hsupper hstr hsx hsy hsφ hsτ
    have hden : 0 < s - τ := sub_pos.mpr hsτ
    have hmove : ρ s (x s) (y s) ≤
        ρ s (x s) (x τ) + φ s + ρ s (y τ) (y s) := by
      linarith
    have hslope : slope (fun u => ρ u (x u) (y u)) τ s ≤
        ρ s (x s) (x τ) / (s - τ) + slope φ τ s +
          ρ s (y τ) (y s) / (s - τ) := by
      rw [slope_def_field, hcontact.symm]
      have hdiv := (div_le_div_iff_of_pos_right hden).2
        (sub_le_sub_right hmove (φ τ))
      rw [slope_def_field]
      calc
        (ρ s (x s) (y s) - φ τ) / (s - τ) ≤
            (ρ s (x s) (x τ) + φ s + ρ s (y τ) (y s) - φ τ) /
              (s - τ) := hdiv
        _ = ρ s (x s) (x τ) / (s - τ) + (φ s - φ τ) / (s - τ) +
              ρ s (y τ) (y s) / (s - τ) := by ring
    calc
      slope (fun u => ρ u (x u) (y u)) τ s ≤
          ρ s (x s) (x τ) / (s - τ) + slope φ τ s +
            ρ s (y τ) (y s) / (s - τ) := hslope
      _ < (vx + q) + (d + q) + (vy + q) := by linarith
      _ ≤ d + vx + vy + ε := by
        dsimp only [q]
        linarith
  refine (Filter.limsup_le_iff' (f := 𝓝[>] τ)
    (u := fun s => (slope (fun u => ρ u (x u) (y u)) τ s : EReal))).2 ?_
  intro z hz
  obtain ⟨e, hce, hez⟩ := EReal.exists_between_coe_real hz
  have hce' : d + vx + vy < e := EReal.coe_lt_coe_iff.mp hce
  have heps : 0 < e - (d + vx + vy) := sub_pos.mpr hce'
  filter_upwards [hevent (e - (d + vx + vy)) heps] with s hs
  have hse : slope (fun u => ρ u (x u) (y u)) τ s < e := by linarith
  exact ((EReal.coe_lt_coe_iff.mpr hse).trans hez).le


theorem right_slope_le_of_upper_contact
    {F L : ℝ → ℝ} {t₀ variation : ℝ} {a b : ℝ} (ht₀ : t₀ ∈ Ico a b)
    (hderiv : HasDerivWithinAt F variation (Icc a b) t₀)
    (hle : ∀ t ∈ Icc a b, L t ≤ F t) (heq : L t₀ = F t₀) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
      (L (t₀ + h) - L t₀) / h ≤ variation + epsilon := by
  intro epsilon hepsilon
  let G : ℝ → ℝ := fun t => if t ≤ t₀ then F t₀ + variation * (t - t₀) else F t
  have hFIoi : HasDerivWithinAt F variation (Ioi t₀) t₀ := by
    refine hderiv.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT ht₀.2) ?_)
    intro t ht
    exact ⟨le_trans ht₀.1 ht.1.le, ht.2.le⟩
  have hright : HasDerivWithinAt G variation (Ioi t₀) t₀ := by
    refine hFIoi.congr ?_ ?_
    · intro t ht
      have ht' : ¬ t ≤ t₀ := not_le_of_gt (show t₀ < t from ht)
      simp [G, ht']
    · simp [G]
  have hlin : HasDerivAt (fun t : ℝ => F t₀ + variation * (t - t₀)) variation t₀ := by
    have h1 : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ :=
      (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun t : ℝ => variation * (t - t₀)) (variation * 1) t₀ :=
      h1.const_mul variation
    have h3 : HasDerivAt (fun t : ℝ => F t₀ + variation * (t - t₀))
        (0 + variation * 1) t₀ :=
      (hasDerivAt_const (x := t₀) (c := F t₀)).add h2
    simpa using h3
  have hleft : HasDerivWithinAt G variation (Iic t₀) t₀ := by
    refine hlin.hasDerivWithinAt.congr ?_ ?_
    · intro t ht
      have ht' : t ≤ t₀ := ht
      simp [G, ht']
    · simp [G]
  have hG : HasDerivAt G variation t₀ := by
    have h := hleft.union hright
    simpa [Iic_union_Ioi] using h
  have hleG : ∀ᶠ t in 𝓝[>] t₀, L t ≤ G t := by
    filter_upwards [Ioo_mem_nhdsGT ht₀.2] with t ht
    have hGt : G t = F t := by
      have ht' : ¬ t ≤ t₀ := not_le_of_gt (show t₀ < t from ht.1)
      simp [G, ht']
    rw [hGt]
    exact hle t ⟨le_trans ht₀.1 ht.1.le, ht.2.le⟩
  have heqG : L t₀ = G t₀ := by
    rw [heq]
    simp [G]
  have hlimsup :=
    DifferentialGeometry.Analysis.limsup_right_slope_le_of_upper_contact hG hleG heqG
  have hev : ∀ᶠ t in 𝓝[>] t₀,
      (slope L t₀ t : EReal) < ((variation + epsilon / 2 : ℝ) : EReal) := by
    refine (limsup_le_iff (x := (variation : EReal))).mp hlimsup
      ((variation + epsilon / 2 : ℝ) : EReal) ?_
    rw [EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨delta, hdelta, hdelta'⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  refine ⟨delta, hdelta, fun h hh hb => ?_⟩
  have hdist : dist (t₀ + h) t₀ < delta := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
    exact hh.2
  have hmem : t₀ + h ∈ Ioi t₀ := by simpa using hh.1
  have hsl : slope L t₀ (t₀ + h) = (L (t₀ + h) - L t₀) / h := by
    rw [slope_def_field, add_sub_cancel_left]
  have hlt := hdelta' hdist hmem
  rw [hsl] at hlt
  have hreal : (L (t₀ + h) - L t₀) / h < variation + epsilon / 2 :=
    EReal.coe_lt_coe_iff.mp hlt
  linarith

theorem slope_le_add_of_upper_bound
    {S L : ℝ → ℝ} {t₀ variation upper : ℝ} {a b : ℝ} (ht₀ : t₀ ∈ Ico a b)
    (hderiv : HasDerivWithinAt S variation (Icc a b) t₀) (hvar : variation ≤ upper)
    (hle : ∀ t ∈ Icc a b, L t ≤ S t) (heq : L t₀ = S t₀) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
      (L (t₀ + h) - L t₀) / h ≤ upper + epsilon := by
  intro epsilon hepsilon
  obtain ⟨delta, hdelta, hdelta'⟩ :=
    DifferentialGeometry.Analysis.right_slope_le_of_upper_contact ht₀ hderiv hle heq
      (epsilon / 2) (by linarith)
  refine ⟨delta, hdelta, fun h hh hb => ?_⟩
  have h := hdelta' h hh hb
  have hhalf : variation + epsilon / 2 ≤ upper + epsilon := by linarith
  linarith

theorem upper_right_slope_le_of_comparison {W f : ℝ → ℝ} {a b t L : ℝ}
    (ht : t ∈ Ico a b) (heq : W t = f t)
    (hcompare : ∀ h : ℝ, 0 < h → t + h ≤ b → W (t + h) ≤ f (t + h))
    (hd : HasDerivWithinAt f L (Icc a b) t) :
    ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t + h ≤ b →
      (W (t + h) - W t) / h ≤ L + epsilon := by
  intro epsilon hepsilon
  have hevent := hd.limsup_slope_le (by linarith : L < L + epsilon)
  obtain ⟨delta, hdelta, hclose⟩ := Metric.mem_nhdsWithin_iff.mp hevent
  refine ⟨delta, hdelta, ?_⟩
  intro h hh htb
  have hball : t + h ∈ Metric.ball t delta := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1]
    exact hh.2
  have hwindow : t + h ∈ Icc a b \ {t} := by
    refine ⟨⟨?_, htb⟩, ?_⟩
    · linarith [ht.1, hh.1]
    · simp only [mem_singleton_iff]
      linarith [hh.1]
  have hslope : (f (t + h) - f t) / h < L + epsilon := by
    have hc := hclose ⟨hball, hwindow⟩
    change slope f t (t + h) < L + epsilon at hc
    simpa only [slope, vsub_eq_sub, add_sub_cancel_left, smul_eq_mul,
      div_eq_mul_inv, mul_comm] using hc
  calc
    (W (t + h) - W t) / h ≤ (f (t + h) - f t) / h := by
      rw [heq]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (hcompare h hh.1 htb) _) hh.1.le
    _ ≤ L + epsilon := hslope.le

end DifferentialGeometry.Analysis

end

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators Topology

namespace DifferentialGeometry.Analysis

theorem directional_second_difference_limit_le_of_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f psi : E → Real} {x : E} {q : Real} (hpsi : ContDiffAt Real 2 psi x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ psi y) (heq : f x = psi x) (v : E)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : Tendsto
      (fun i ↦ (f (x + h i • v) - 2 * f x + f (x - h i • v)) / (h i) ^ 2)
      l (𝓝 q)) :
    q ≤ fderiv Real (fun y ↦ fderiv Real psi y v) x v := by
  have hm : Tendsto (fun i ↦ -h i) l (𝓝 0) := by
    simpa only [neg_zero] using hh.neg
  have hhne : Tendsto h l (𝓝[≠] (0 : Real)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh, hne⟩
  have hpsilim : Tendsto
      (fun i ↦ (psi (x + h i • v) - 2 * psi x + psi (x - h i • v)) / (h i) ^ 2)
      l (𝓝 (fderiv Real (fun y ↦ fderiv Real psi y v) x v)) := by
    simpa only [Function.comp_def] using
      (hpsi.tendsto_directional_second_difference v).comp hhne
  have hline_lim : Tendsto (fun t : Real ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (contDiff_const.add (contDiff_id.smul_const v) : ContDiff Real 2
        (fun t : Real ↦ x + t • v)).continuous.tendsto (0 : Real)
  apply le_of_tendsto_of_tendsto hlim hpsilim
  filter_upwards [hh.eventually (hline_lim.eventually hle),
    hm.eventually (hline_lim.eventually hle)] with i hip him
  have him' : f (x - h i • v) ≤ psi (x - h i • v) := by
    simpa only [neg_smul, ← sub_eq_add_neg] using him
  apply div_le_div_of_nonneg_right _ (sq_nonneg (h i))
  rw [heq]
  linarith

theorem directional_second_difference_limit_le_of_scalar_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f : E → Real} {psi : Real → Real} {x : E} {q : Real} (v : E)
    (hpsi : ContDiffAt Real 2 psi 0)
    (hle : ∀ᶠ t in 𝓝 0, f (x + t • v) ≤ psi t) (heq : f x = psi 0)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : Tendsto
      (fun i ↦ (f (x + h i • v) - 2 * f x + f (x - h i • v)) / (h i) ^ 2)
      l (𝓝 q)) :
    q ≤ deriv (deriv psi) 0 := by
  let F : Real → Real := fun t ↦ f (x + t • v)
  have hleF : ∀ᶠ t in 𝓝 0, F t ≤ psi t := hle
  have heqF : F 0 = psi 0 := by
    simpa only [F, zero_smul, add_zero] using heq
  have hlimF : Tendsto
      (fun i ↦
        (F (0 + h i • (1 : Real)) - 2 * F 0 + F (0 - h i • (1 : Real))) /
          (h i) ^ 2) l (𝓝 q) := by
    simpa only [F, one_smul, zero_smul, zero_add, zero_sub, neg_smul,
      sub_eq_add_neg, smul_eq_mul, mul_one, add_zero] using hlim
  have hgen := directional_second_difference_limit_le_of_upper_contact
    (E := Real) (f := F) (psi := psi) (x := 0) (q := q)
    hpsi hleF heqF (1 : Real) h hh hne hlimF
  change q ≤ (fderiv Real (fun y ↦ deriv psi y) 0) 1
  simpa only [deriv] using hgen

theorem sum_mul_directional_second_difference_limit_le_of_scalar_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f : E → Real} {x : E} {κ : Type*} (s : Finset κ)
    (a q : κ → Real) (v : κ → E) (psi : κ → Real → Real)
    (ha : ∀ k ∈ s, 0 ≤ a k) (hpsi : ∀ k ∈ s, ContDiffAt Real 2 (psi k) 0)
    (hle : ∀ k ∈ s, ∀ᶠ t in 𝓝 0, f (x + t • v k) ≤ psi k t)
    (heq : ∀ k ∈ s, f x = psi k 0)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : ∀ k ∈ s, Tendsto
      (fun i ↦ (f (x + h i • v k) - 2 * f x + f (x - h i • v k)) / (h i) ^ 2)
      l (𝓝 (q k))) :
    (∑ k ∈ s, a k * q k) ≤ ∑ k ∈ s, a k * deriv (deriv (psi k)) 0 := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (directional_second_difference_limit_le_of_scalar_upper_contact
      (v k) (hpsi k hk) (hle k hk) (heq k hk) h hh hne (hlim k hk)) (ha k hk)

theorem sum_mul_directional_second_difference_limit_le_of_upper_contact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {f psi : E → Real} {x : E} (hpsi : ContDiffAt Real 2 psi x)
    (hle : ∀ᶠ y in 𝓝 x, f y ≤ psi y) (heq : f x = psi x)
    {κ : Type*} (s : Finset κ) (a q : κ → Real) (v : κ → E)
    (ha : ∀ k ∈ s, 0 ≤ a k)
    {α : Type*} {l : Filter α} [NeBot l] (h : α → Real)
    (hh : Tendsto h l (𝓝 0)) (hne : ∀ᶠ i in l, h i ≠ 0)
    (hlim : ∀ k ∈ s, Tendsto
      (fun i ↦ (f (x + h i • v k) - 2 * f x + f (x - h i • v k)) / (h i) ^ 2)
      l (𝓝 (q k))) :
    (∑ k ∈ s, a k * q k) ≤
      ∑ k ∈ s, a k * fderiv Real (fun y ↦ fderiv Real psi y (v k)) x (v k) := by
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (directional_second_difference_limit_le_of_upper_contact
      hpsi hle heq (v k) h hh hne (hlim k hk)) (ha k hk)

end DifferentialGeometry.Analysis

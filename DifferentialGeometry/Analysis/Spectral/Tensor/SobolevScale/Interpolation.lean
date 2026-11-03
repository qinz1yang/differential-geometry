module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

lemma summable_weighted_sq_of_le {ι : Type*} {w : ι → ℝ}
    (hw : ∀ i, 1 ≤ w i) {σ σ' : ℝ} (hσσ' : σ ≤ σ') (f : ι → ℝ)
    (hf : Summable (fun i => w i ^ σ' * (f i) ^ 2)) :
    Summable (fun i => w i ^ σ * (f i) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hf
  · exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hw i)) _) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (hw i) hσσ') (sq_nonneg _)

private lemma weighted_sq_sub_le {a b w : ℝ} (hw : 0 ≤ w) (σ : ℝ) :
    w ^ σ * (a - b) ^ 2 ≤ 2 * (w ^ σ * a ^ 2) + 2 * (w ^ σ * b ^ 2) := by
  have h : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    nlinarith [sq_nonneg (a + b)]
  calc
    w ^ σ * (a - b) ^ 2 ≤ w ^ σ * (2 * a ^ 2 + 2 * b ^ 2) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hw σ)
    _ = 2 * (w ^ σ * a ^ 2) + 2 * (w ^ σ * b ^ 2) := by ring

private lemma summable_weighted_sq_sub {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 1 ≤ w i)
    {σ : ℝ} {u v : ι → ℝ}
    (hu : Summable (fun i => w i ^ σ * (u i) ^ 2))
    (hv : Summable (fun i => w i ^ σ * (v i) ^ 2)) :
    Summable (fun i => w i ^ σ * (u i - v i) ^ 2) := by
  have hdom : Summable (fun i => 2 * (w i ^ σ * (u i) ^ 2) + 2 * (w i ^ σ * (v i) ^ 2)) :=
    (hu.mul_left 2).add (hv.mul_left 2)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hdom
  · exact mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hw i)) _) (sq_nonneg _)
  · exact weighted_sq_sub_le (le_trans zero_le_one (hw i)) σ

theorem tendsto_of_tendsto_of_uniform_weighted_mass
    {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hfin : ∀ Λ : ℝ, {i | w i < Λ}.Finite)
    {σ' σ'' : ℝ} (hσ'σ'' : σ' < σ'')
    (u : ℕ → ι → ℝ) (ulim : ι → ℝ) {B : ℝ}
    (hu_summ : ∀ n, Summable (fun i => w i ^ σ'' * (u n i) ^ 2))
    (hl_summ : Summable (fun i => w i ^ σ'' * (ulim i) ^ 2))
    (humass : ∀ n, ∑' i, w i ^ σ'' * (u n i) ^ 2 ≤ B)
    (hlmass : ∑' i, w i ^ σ'' * (ulim i) ^ 2 ≤ B)
    (hconv : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (ulim i))) :
    Tendsto (fun n => ∑' i, w i ^ σ' * ((u n i) - ulim i) ^ 2) atTop (𝓝 0) := by
  classical
  have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le zero_lt_one (hw i)
  have hBnn : 0 ≤ B :=
    le_trans (tsum_nonneg (fun i => mul_nonneg (Real.rpow_nonneg (hwpos i).le _) (sq_nonneg _)))
      (humass 0)
  have hdiff_summ'' : ∀ n,
      Summable (fun i => w i ^ σ'' * ((u n i) - ulim i) ^ 2) :=
    fun n => summable_weighted_sq_sub hw (hu_summ n) hl_summ
  have hu_summ' : ∀ n, Summable (fun i => w i ^ σ' * (u n i) ^ 2) :=
    fun n => summable_weighted_sq_of_le hw hσ'σ''.le _ (hu_summ n)
  have hl_summ' : Summable (fun i => w i ^ σ' * (ulim i) ^ 2) :=
    summable_weighted_sq_of_le hw hσ'σ''.le _ hl_summ
  have hdiff_summ' : ∀ n,
      Summable (fun i => w i ^ σ' * ((u n i) - ulim i) ^ 2) :=
    fun n => summable_weighted_sq_sub hw (hu_summ' n) hl_summ'
  have htail_mass : ∀ n,
      ∑' i, w i ^ σ'' * ((u n i) - ulim i) ^ 2 ≤ 4 * B := by
    intro n
    have h1 : ∑' i, w i ^ σ'' * ((u n i) - ulim i) ^ 2 ≤
        ∑' i, (2 * (w i ^ σ'' * (u n i) ^ 2) + 2 * (w i ^ σ'' * (ulim i) ^ 2)) :=
      Summable.tsum_le_tsum (fun i => weighted_sq_sub_le (hwpos i).le σ'')
        (hdiff_summ'' n) ((hu_summ n).mul_left 2 |>.add (hl_summ.mul_left 2))
    have h2 : ∑' i, (2 * (w i ^ σ'' * (u n i) ^ 2) + 2 * (w i ^ σ'' * (ulim i) ^ 2)) =
        2 * (∑' i, w i ^ σ'' * (u n i) ^ 2) + 2 * (∑' i, w i ^ σ'' * (ulim i) ^ 2) := by
      rw [Summable.tsum_add ((hu_summ n).mul_left 2) (hl_summ.mul_left 2), tsum_mul_left, tsum_mul_left]
    rw [h2] at h1
    nlinarith [humass n, hlmass]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hexp : σ' - σ'' < 0 := sub_neg.mpr hσ'σ''
  obtain ⟨Λ, hΛ1, hΛtail⟩ :
      ∃ Λ : ℝ, 1 < Λ ∧ Λ ^ (σ' - σ'') * (4 * B + 1) < ε / 2 := by
    set δ : ℝ := (ε / 2) / (4 * B + 1) with hδ_def
    have hdenom : (0 : ℝ) < 4 * B + 1 := by linarith
    have hδ_pos : 0 < δ := div_pos (half_pos hε) hdenom
    have htend : Tendsto (fun x : ℝ => x ^ (σ' - σ'')) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (y := σ'' - σ') (sub_pos.mpr hσ'σ'')
      rwa [neg_sub] at h
    have hev : ∀ᶠ x : ℝ in atTop, x ^ (σ' - σ'') < δ :=
      htend.eventually_lt_const hδ_pos
    obtain ⟨Λ, hΛ1, hΛδ⟩ := ((eventually_gt_atTop (1 : ℝ)).and hev).exists
    refine ⟨Λ, hΛ1, ?_⟩
    have hmul : Λ ^ (σ' - σ'') * (4 * B + 1) < δ * (4 * B + 1) :=
      mul_lt_mul_of_pos_right hΛδ hdenom
    calc
      Λ ^ (σ' - σ'') * (4 * B + 1) < δ * (4 * B + 1) := hmul
      _ = ε / 2 := by rw [hδ_def, div_mul_cancel₀ _ (ne_of_gt hdenom)]
  have hΛpos : 0 < Λ := lt_trans zero_lt_one hΛ1
  have hΛnonneg : 0 ≤ Λ := hΛpos.le
  set F : Finset ι := (hfin Λ).toFinset with hF_def
  have hmemF : ∀ i : ι, i ∈ F ↔ w i < Λ := by
    intro i
    rw [hF_def, Set.Finite.mem_toFinset]
    rfl
  have hcompl_bound : ∀ (n : ℕ) (i : ι), i ∉ F →
      w i ^ σ' * ((u n i) - ulim i) ^ 2 ≤
        Λ ^ (σ' - σ'') * (w i ^ σ'' * ((u n i) - ulim i) ^ 2) := by
    intro n i hi
    have hΛle : Λ ≤ w i := by
      by_contra hcon
      exact hi ((hmemF i).2 (lt_of_not_ge hcon))
    have hsplit : w i ^ σ' = w i ^ (σ' - σ'') * w i ^ σ'' := by
      rw [← Real.rpow_add (hwpos i), sub_add_cancel]
    have hratio : w i ^ (σ' - σ'') ≤ Λ ^ (σ' - σ'') :=
      Real.rpow_le_rpow_of_nonpos hΛpos hΛle hexp.le
    have hw''_nn : 0 ≤ w i ^ σ'' := Real.rpow_nonneg (hwpos i).le _
    have hcoeff_nn : 0 ≤ ((u n i) - ulim i) ^ 2 := sq_nonneg _
    calc
      w i ^ σ' * ((u n i) - ulim i) ^ 2
          = w i ^ (σ' - σ'') * (w i ^ σ'' * ((u n i) - ulim i) ^ 2) := by
            rw [hsplit, mul_assoc]
      _ ≤ Λ ^ (σ' - σ'') * (w i ^ σ'' * ((u n i) - ulim i) ^ 2) :=
            mul_le_mul_of_nonneg_right hratio (mul_nonneg hw''_nn hcoeff_nn)
  have htail : ∀ n,
      ∑' i : { i : ι // i ∉ F },
          w i ^ σ' * ((u n i) - ulim i) ^ 2 ≤
        Λ ^ (σ' - σ'') * (4 * B) := by
    intro n
    have hsub_summ' : Summable (fun i : { i : ι // i ∉ F } =>
        w i ^ σ' * ((u n i) - ulim i) ^ 2) :=
      (hdiff_summ' n).subtype _
    have hsub_summ'' : Summable (fun i : { i : ι // i ∉ F } =>
        Λ ^ (σ' - σ'') * (w i ^ σ'' * ((u n i) - ulim i) ^ 2)) :=
      ((hdiff_summ'' n).subtype _).mul_left _
    calc
      ∑' i : { i : ι // i ∉ F },
            w i ^ σ' * ((u n i) - ulim i) ^ 2
          ≤ ∑' i : { i : ι // i ∉ F },
              Λ ^ (σ' - σ'') * (w i ^ σ'' * ((u n i) - ulim i) ^ 2) :=
            hsub_summ'.tsum_le_tsum (fun i => hcompl_bound n i i.2) hsub_summ''
      _ = Λ ^ (σ' - σ'') *
            ∑' i : { i : ι // i ∉ F },
              w i ^ σ'' * ((u n i) - ulim i) ^ 2 := by
            rw [tsum_mul_left]
      _ ≤ Λ ^ (σ' - σ'') *
            ∑' i : ι, w i ^ σ'' * ((u n i) - ulim i) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hΛnonneg _)
            refine ((hdiff_summ'' n).subtype _).tsum_le_tsum_of_inj
              Subtype.val Subtype.val_injective (fun i _ => ?_) (fun i => le_refl _)
              (hdiff_summ'' n)
            exact mul_nonneg (Real.rpow_nonneg (hwpos i).le _) (sq_nonneg _)
      _ ≤ Λ ^ (σ' - σ'') * (4 * B) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hΛnonneg _)
            exact htail_mass n
  have htail_lt : ∀ n,
      ∑' i : { i : ι // i ∉ F },
          w i ^ σ' * ((u n i) - ulim i) ^ 2 < ε / 2 := by
    intro n
    have h4B : 0 ≤ 4 * B := by linarith
    have hlt : Λ ^ (σ' - σ'') * (4 * B) < ε / 2 := by
      have hpos : 0 < 4 * B + 1 := by linarith
      have hle : Λ ^ (σ' - σ'') * (4 * B) ≤ Λ ^ (σ' - σ'') * (4 * B + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hΛnonneg _)
      exact lt_of_le_of_lt hle hΛtail
    exact lt_of_le_of_lt (htail n) hlt
  have hfin0 : Tendsto (fun n =>
      ∑ i ∈ F, w i ^ σ' * ((u n i) - ulim i) ^ 2) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (s := F)
      (f := fun i n => w i ^ σ' * ((u n i) - ulim i) ^ 2)
      (a := fun _ : ι => (0 : ℝ))
      (fun i _ => by
        have hc : Tendsto (fun n => u n i - ulim i) atTop (𝓝 0) := by
          simpa using (hconv i).sub (tendsto_const_nhds (x := ulim i))
        have hc2 : Tendsto (fun n => (u n i - ulim i) ^ 2) atTop (𝓝 0) := by
          simpa using hc.pow 2
        have := hc2.const_mul (w i ^ σ')
        simpa only [mul_zero] using this)
    simpa only [Finset.sum_const_zero] using h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hfin0) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hfin_lt : ∑ i ∈ F, w i ^ σ' * ((u n i) - ulim i) ^ 2 < ε / 2 := by
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact lt_of_le_of_lt (le_abs_self _) hd
  have hsplit_sum :
      ∑' i : ι, w i ^ σ' * ((u n i) - ulim i) ^ 2 =
        (∑ i ∈ F, w i ^ σ' * ((u n i) - ulim i) ^ 2) +
          ∑' i : { i : ι // i ∉ F },
            w i ^ σ' * ((u n i) - ulim i) ^ 2 :=
    ((hdiff_summ' n).sum_add_tsum_subtype_compl F).symm
  have htotal : ∑' i : ι, w i ^ σ' * ((u n i) - ulim i) ^ 2 < ε := by
    rw [hsplit_sum]
    exact (add_lt_add hfin_lt (htail_lt n)).trans_eq (add_halves ε)
  rw [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (tsum_nonneg (fun i =>
    mul_nonneg (Real.rpow_nonneg (hwpos i).le _) (sq_nonneg _)))]
  exact htotal

end Spectral
end Analysis
end DifferentialGeometry

end

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open Filter
open scoped Topology

theorem tendsto_coeff_of_tendsto_weighted_mass
    {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i) {σ : ℝ}
    (u : ℕ → ι → ℝ) (ulim : ι → ℝ)
    (hsumm : ∀ n, Summable (fun i => w i ^ σ * (u n i - ulim i) ^ 2))
    (h : Tendsto (fun n => ∑' i, w i ^ σ * (u n i - ulim i) ^ 2) atTop (𝓝 0)) :
    ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (ulim i)) := by
  intro i
  have hwpos : 0 < w i := lt_of_lt_of_le zero_lt_one (hw i)
  have hterm : Tendsto (fun n => w i ^ σ * (u n i - ulim i) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h
    · exact mul_nonneg (Real.rpow_nonneg hwpos.le _) (sq_nonneg _)
    · exact (hsumm n).le_tsum i (fun j _ =>
        mul_nonneg (Real.rpow_nonneg (le_trans zero_le_one (hw j)) _) (sq_nonneg _))
  have hd2 : Tendsto (fun n => (u n i - ulim i) ^ 2) atTop (𝓝 0) := by
    have hinv : 0 < (w i ^ σ)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hwpos σ)
    have := hterm.const_mul ((w i ^ σ)⁻¹)
    have hwne : w i ^ σ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hwpos σ)
    have hsimp : (fun n => (w i ^ σ)⁻¹ * (w i ^ σ * (u n i - ulim i) ^ 2)) =
        (fun n => (u n i - ulim i) ^ 2) := by
      funext n
      rw [← mul_assoc, inv_mul_cancel₀ hwne, one_mul]
    rwa [hsimp, mul_zero] at this
  have habs : Tendsto (fun n => |u n i - ulim i|) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => |u n i - ulim i| ^ 2) atTop (𝓝 0) := by
      simpa only [sq_abs] using hd2
    have hsqrt' : Tendsto (fun n => Real.sqrt (|u n i - ulim i| ^ 2))
        atTop (𝓝 (Real.sqrt 0)) := by
      simpa only [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt'
    simpa only [Real.sqrt_sq_eq_abs, abs_abs] using hsqrt'
  have hdiff : Tendsto (fun n => u n i - ulim i) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  simpa only [sub_eq_add_neg, sub_neg_eq_add, add_zero] using
    (tendsto_sub_nhds_zero_iff.mp hdiff)

end Spectral
end Analysis
end DifferentialGeometry

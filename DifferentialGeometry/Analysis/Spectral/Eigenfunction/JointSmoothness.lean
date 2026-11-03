module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import DifferentialGeometry.Analysis.Calculus.Smoothness.Tsum

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

lemma norm_iteratedFDeriv_continuousLinearMap_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (i : ℕ) (hi : 1 ≤ i) (x : F) :
    ‖iteratedFDeriv ℝ i (fun p => L p) x‖ ≤ (‖L‖ + 1) ^ i := by
  have hD1 : (1 : ℝ) ≤ ‖L‖ + 1 := by have := norm_nonneg L; linarith
  rcases Nat.lt_or_ge i 2 with hlt | hge
  · interval_cases i
    rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    simp only [pow_one]
    linarith [norm_nonneg L]
  · obtain ⟨j, rfl⟩ : ∃ jj, i = (jj + 1) + 1 := ⟨i - 2, by omega⟩
    have hz : ‖iteratedFDeriv ℝ ((j + 1) + 1) (fun p : F => L p) x‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv]
      have hfd : fderiv ℝ (fun p : F => L p) = fun _ : F => (L : F →L[ℝ] G) := by
        funext y
        exact ContinuousLinearMap.fderiv L
      rw [hfd, iteratedFDeriv_const_of_ne (by omega) (L : F →L[ℝ] G)]
      simp
    rw [hz]
    positivity

lemma norm_iteratedFDerivWithin_compFst_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (N : WithTop ℕ∞) (f : ℝ → ℝ) (hf : ContDiff ℝ N f) {a b : ℝ} {B : Set X}
    (hUD : UniqueDiffOn ℝ (Set.Icc a b ×ˢ B)) (hab : a < b)
    (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ N) (q : ℝ × X) (hq : q ∈ Set.Icc a b ×ˢ B)
    (C : ℝ) (hC : ∀ j ≤ n, ‖iteratedDeriv j f q.1‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × X => f p.1) (Set.Icc a b ×ˢ B) q‖ ≤
      (n.factorial : ℝ) * C * (‖ContinuousLinearMap.fst ℝ ℝ X‖ + 1) ^ n := by
  classical
  set s := Set.Icc a b ×ˢ B with hs_def
  set t := Set.Icc a b with ht_def
  set L : (ℝ × X) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ X with hL_def
  have hUDt : UniqueDiffOn ℝ t := uniqueDiffOn_Icc hab
  have hmaps : Set.MapsTo (fun p : ℝ × X => p.1) s t := fun p hp => hp.1
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := f)
    (f := fun p : ℝ × X => p.1) (n := n) (s := s) (t := t) (x := q) (N := N)
    hf.contDiffOn contDiffOn_fst hn hUDt hUD hmaps hq
    (C := C) (D := ‖L‖ + 1)
    (fun i hi => by
      have heq : iteratedFDerivWithin ℝ i f t q.1 = iteratedFDeriv ℝ i f q.1 :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUDt
          (hf.contDiffAt.of_le (le_trans (by exact_mod_cast hi) hn)) (hmaps hq)
      rw [heq, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact hC i hi)
    (fun i hi1 hin => by
      have hwithin : iteratedFDerivWithin ℝ i (fun p : ℝ × X => p.1) s q =
          iteratedFDeriv ℝ i (fun p : ℝ × X => p.1) q :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUD
          ((contDiff_fst (𝕜 := ℝ)).contDiffAt.of_le le_top) hq
      rw [hwithin]
      exact norm_iteratedFDeriv_continuousLinearMap_le L i hi1 q)
  have hcomp : (f ∘ (fun p : ℝ × X => p.1)) = (fun p : ℝ × X => f p.1) := rfl
  rw [hcomp] at hbound
  exact hbound

private lemma norm_iteratedFDerivWithin_compSnd_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (spatial : X → ℝ) {O : Set X} (hO_open : IsOpen O)
    (hspatial : ContDiffOn ℝ ∞ spatial O)
    {a b : ℝ} {B : Set X} (hBO : B ⊆ O)
    (hUD : UniqueDiffOn ℝ (Set.Icc a b ×ˢ B))
    (n : ℕ) (q : ℝ × X) (hq : q ∈ Set.Icc a b ×ˢ B)
    (C : ℝ) (hC : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j spatial O q.2‖ ≤ C) :
    ‖iteratedFDerivWithin ℝ n (fun p : ℝ × X => spatial p.2)
        (Set.Icc a b ×ˢ B) q‖ ≤
      (n.factorial : ℝ) * C * (‖ContinuousLinearMap.snd ℝ ℝ X‖ + 1) ^ n := by
  classical
  set s := Set.Icc a b ×ˢ B with hs_def
  set L : (ℝ × X) →L[ℝ] X := ContinuousLinearMap.snd ℝ ℝ X with hL_def
  have hUDO : UniqueDiffOn ℝ O := hO_open.uniqueDiffOn
  have hmaps : Set.MapsTo (fun p : ℝ × X => p.2) s O := fun p hp => hBO hp.2
  have hbound := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (g := spatial)
    (f := fun p : ℝ × X => p.2) (n := n) (s := s) (t := O) (x := q) (N := ∞)
    hspatial contDiffOn_snd (by exact_mod_cast le_top) hUDO hUD hmaps hq
    (C := C) (D := ‖L‖ + 1)
    (fun i hi => hC i hi)
    (fun i hi1 hin => by
      have hwithin : iteratedFDerivWithin ℝ i (fun p : ℝ × X => p.2) s q =
          iteratedFDeriv ℝ i (fun p : ℝ × X => p.2) q :=
        iteratedFDerivWithin_eq_iteratedFDeriv hUD
          ((contDiff_snd (𝕜 := ℝ)).contDiffAt.of_le (by exact_mod_cast le_top)) hq
      rw [hwithin]
      exact norm_iteratedFDeriv_continuousLinearMap_le L i hi1 q)
  have hcomp : (spatial ∘ (fun p : ℝ × X => p.2)) = (fun p : ℝ × X => spatial p.2) := rfl
  rw [hcomp] at hbound
  exact hbound

private lemma abs_le_sqrt_mul_rpow_neg
    {w C x A sigma : ℝ} (hw : 1 ≤ w) (hsigma : sigma = 2 * A)
    (h : w ^ sigma * x ^ 2 ≤ C) :
    |x| ≤ Real.sqrt C * w ^ (-A) := by
  have hwpos : 0 < w := lt_of_lt_of_le zero_lt_one hw
  have hApos : 0 < w ^ A := Real.rpow_pos_of_pos hwpos A
  have hC_nonneg : 0 ≤ C := by
    refine le_trans ?_ h
    exact mul_nonneg (Real.rpow_nonneg hwpos.le sigma) (sq_nonneg x)
  have hsq : (w ^ A * |x|) ^ 2 = w ^ sigma * x ^ 2 := by
    rw [mul_pow, sq_abs, ← Real.rpow_natCast (w ^ A) 2, ← Real.rpow_mul hwpos.le]
    congr 1
    rw [hsigma]
    ring_nf
  have hle : w ^ A * |x| ≤ Real.sqrt C := by
    apply Real.le_sqrt_of_sq_le
    rwa [hsq]
  have hle' : |x| ≤ Real.sqrt C / w ^ A := (le_div_iff₀ hApos).mpr (by simpa [mul_comm] using hle)
  rw [div_eq_mul_inv, ← Real.rpow_neg hwpos.le] at hle'
  exact hle'

private lemma summable_sqrt_mul_rpow_neg
    {ι : Type*} {C W : ι → ℝ} (hC : Summable C)
    (hW2 : Summable (fun i => W i ^ 2))
    (hC_nn : ∀ i, 0 ≤ C i) (hW_nn : ∀ i, 0 ≤ W i) :
    Summable (fun i => Real.sqrt (C i) * W i) := by
  have hle : ∀ i, Real.sqrt (C i) * W i ≤ (C i + W i ^ 2) / 2 := by
    intro i
    nlinarith [sq_nonneg (Real.sqrt (C i) - W i), Real.sq_sqrt (hC_nn i)]
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (Real.sqrt_nonneg _) (hW_nn i)) hle
    (((hC.add hW2)).div_const 2)

lemma choose_mul_factorial_mul_pow_mul_factorial_mul_pow_le
    (k a : ℕ) (hak : a ≤ k) (F G C S U V W : ℝ)
    (hF : 1 ≤ F) (hG : 1 ≤ G) (hC : 0 ≤ C) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hUV : U * V = W) :
    (k.choose a : ℝ) * (((a.factorial : ℝ) * (S * U) * F ^ a) *
      (((k - a).factorial : ℝ) * (C * V) * G ^ (k - a))) ≤
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) * F ^ k * G ^ k * C) *
        (S * W) := by
  have hbinom : (k.choose a : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast Nat.choose_le_two_pow k a
  have hfa : (a.factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hak
  have hfka : ((k - a).factorial : ℝ) ≤ (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.sub_le k a)
  have hFpow : F ^ a ≤ F ^ k := pow_le_pow_right₀ hF hak
  have hGpow : G ^ (k - a) ≤ G ^ k := pow_le_pow_right₀ hG (Nat.sub_le k a)
  have heq : (k.choose a : ℝ) * (((a.factorial : ℝ) * (S * U) * F ^ a) *
      (((k - a).factorial : ℝ) * (C * V) * G ^ (k - a))) =
      ((k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) *
        F ^ a * G ^ (k - a) * C) * (S * (U * V)) := by ring_nf
  rw [heq, hUV]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hS hW)
  have hF_nn : 0 ≤ F := le_trans zero_le_one hF
  have hG_nn : 0 ≤ G := le_trans zero_le_one hG
  gcongr

theorem exists_iteratedFDerivWithin_summable_majorant_of_weighted_deriv_bounds
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hweyl : ∃ r : ℝ, 0 < r ∧ Summable (fun i => w i ^ (-r)))
    (phi : ι → ℝ → ℝ) (psi : ι → X → ℝ) {T : ℝ} (hT : 0 < T)
    {O B : Set X} (hO : IsOpen O) (hB_uniq : UniqueDiffOn ℝ B) (hBO : B ⊆ O)
    (N : WithTop ℕ∞) (hN : N ≤ ∞)
    (hphi : ∀ i, ContDiff ℝ N (phi i))
    (hpsi : ∀ i, ContDiffOn ℝ ∞ (psi i) O)
    (hmass : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ N → ∀ sigma : ℝ, 0 ≤ sigma →
      ∃ C : ι → ℝ, Summable C ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          w i ^ sigma * (iteratedDeriv k (phi i) t) ^ 2 ≤ C i)
    (hjet : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ N → ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧
      ∀ i, ∀ x ∈ B,
        ‖iteratedFDerivWithin ℝ k (psi i) O x‖ ≤ C * w i ^ p) :
    ∀ n : ℕ, (n : WithTop ℕ∞) ≤ N →
      ∃ v : ι → ℝ, Summable v ∧
        ∀ i (q : ℝ × X), q ∈ Set.Icc (0 : ℝ) T ×ˢ B →
          ‖iteratedFDerivWithin ℝ n (fun q : ℝ × X => phi i q.1 * psi i q.2)
              (Set.Icc (0 : ℝ) T ×ˢ B) q‖ ≤ v i := by
  classical
  obtain ⟨r, hr_pos, hw_r⟩ := hweyl
  have hspatial : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ N →
      ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧ ∀ b ≤ n, ∀ i, ∀ x ∈ B,
        ‖iteratedFDerivWithin ℝ b (psi i) O x‖ ≤ C * w i ^ p := by
    intro n hn
    induction n with
    | zero =>
        obtain ⟨C, p, hC, hb⟩ := hjet 0 hn
        refine ⟨C, p, hC, fun b hb0 i x hx => ?_⟩
        have hb_eq : b = 0 := Nat.le_zero.mp hb0
        subst hb_eq
        exact hb i x hx
    | succ n ih =>
        obtain ⟨C, p, hC, hb⟩ := ih (le_trans (by exact_mod_cast Nat.le_succ n) hn)
        obtain ⟨C', p', hC', hb'⟩ := hjet (n + 1) hn
        refine ⟨C + C', p + p', by positivity, fun b hb_succ i x hx => ?_⟩
        by_cases hbn : b ≤ n
        · have h := hb b hbn i x hx
          refine le_trans h ?_
          have hp_le : w i ^ p ≤ w i ^ (p + p') :=
            pow_le_pow_right₀ (hw i) (Nat.le_add_right p p')
          have hC_le : C ≤ C + C' := le_add_of_nonneg_right hC'
          exact mul_le_mul hC_le hp_le (pow_nonneg (le_trans zero_le_one (hw i)) _) (add_nonneg hC hC')
        · have hb_eq : b = n + 1 := by omega
          subst hb_eq
          have h := hb' i x hx
          refine le_trans h ?_
          have hp_le : w i ^ p' ≤ w i ^ (p + p') :=
            pow_le_pow_right₀ (hw i) (Nat.le_add_left p' p)
          have hC_le : C' ≤ C + C' := le_add_of_nonneg_left hC
          exact mul_le_mul hC_le hp_le (pow_nonneg (le_trans zero_le_one (hw i)) _) (add_nonneg hC hC')
  intro n hn
  obtain ⟨Csp, P, hCsp_nn, hCsp⟩ := hspatial n hn
  set A : ℝ := (P : ℝ) + r with hA_def
  set sigma : ℝ := 2 * A with hsigma_def
  have hP_nonneg : (0 : ℝ) ≤ P := by exact_mod_cast Nat.zero_le P
  have hsigma_nn : 0 ≤ sigma := by
    rw [hsigma_def, hA_def]
    linarith
  have htime : ∀ a : ℕ, ∃ Cm : ι → ℝ, a ≤ n → Summable Cm ∧
      ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
        w i ^ sigma * (iteratedDeriv a (phi i) t) ^ 2 ≤ Cm i := by
    intro a
    by_cases ha : a ≤ n
    · obtain ⟨Cm, hsum, hbound⟩ :=
        hmass a (le_trans (by exact_mod_cast ha) hn) sigma hsigma_nn
      exact ⟨Cm, fun _ => ⟨hsum, hbound⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h ha⟩
  choose Cmf hCmf using htime
  have hCm_nn : ∀ a, a ≤ n → ∀ i, 0 ≤ Cmf a i := by
    intro a ha i
    have h := (hCmf a ha).2 i 0 (Set.left_mem_Icc.mpr hT.le)
    have hw_nonneg : 0 ≤ w i ^ sigma :=
      Real.rpow_nonneg (le_trans zero_le_one (hw i)) sigma
    nlinarith [mul_nonneg hw_nonneg (sq_nonneg (iteratedDeriv a (phi i) 0))]
  have htime_pt : ∀ a, a ≤ n → ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
      |iteratedDeriv a (phi i) t| ≤ Real.sqrt (Cmf a i) * w i ^ (-A) := by
    intro a ha i t ht
    exact abs_le_sqrt_mul_rpow_neg (hw i) hsigma_def ((hCmf a ha).2 i t ht)
  let wfun : ι → ℝ := fun i => w i ^ (-r)
  have hwfun_nn : ∀ i, 0 ≤ wfun i := fun i => Real.rpow_nonneg (le_trans zero_le_one (hw i)) _
  have hwfun_sq : ∀ i, wfun i ^ 2 = w i ^ (-(2 * r)) := by
    intro i
    have hwpos : 0 < w i := lt_of_lt_of_le zero_lt_one (hw i)
    dsimp only [wfun]
    rw [← Real.rpow_natCast (w i ^ (-r)) 2, ← Real.rpow_mul hwpos.le]
    congr 1
    ring_nf
  have hw2 : Summable (fun i => w i ^ (-(2 * r))) := by
    refine Summable.of_nonneg_of_le
      (fun i => Real.rpow_nonneg (le_trans zero_le_one (hw i)) _)
      (fun i => Real.rpow_le_rpow_of_exponent_le (hw i) (by linarith)) hw_r
  have hwfun2 : Summable (fun i => wfun i ^ 2) := by
    simpa [hwfun_sq] using hw2
  have hsqrt_summable : ∀ a, a ≤ n →
      Summable (fun i => Real.sqrt (Cmf a i) * wfun i) := by
    intro a ha
    exact summable_sqrt_mul_rpow_neg (hCmf a ha).1 hwfun2 (hCm_nn a ha) hwfun_nn
  set Kconst : ℝ := (2 : ℝ) ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) *
    (‖ContinuousLinearMap.fst ℝ ℝ X‖ + 1) ^ n *
    (‖ContinuousLinearMap.snd ℝ ℝ X‖ + 1) ^ n * Csp with hKconst_def
  have hKconst_nn : 0 ≤ Kconst := by rw [hKconst_def]; positivity
  set termf : ℕ → ι → ℝ := fun a i =>
    Kconst * ((∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i)
      with htermf_def
  have htermf_summable : ∀ a, a ≤ n → Summable (termf a) := by
    intro a ha
    refine Summable.mul_left Kconst ?_
    have heq : (fun i => (∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i)) * wfun i) =
        fun i => ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) * wfun i := by
      funext i
      rw [Finset.sum_mul]
    rw [heq]
    exact summable_sum (fun j hj =>
      hsqrt_summable j (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) ha))
  refine ⟨fun i => ∑ a ∈ Finset.range (n + 1), termf a i, ?_, ?_⟩
  · exact summable_sum (fun a ha =>
      htermf_summable a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)))
  · intro i q hq
    have hqt : q.1 ∈ Set.Icc (0 : ℝ) T := hq.1
    have hqO : q.2 ∈ O := hBO hq.2
    have hbase_nn : 0 ≤ w i := le_trans zero_le_one (hw i)
    have hUD : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T ×ˢ B) :=
      UniqueDiffOn.prod (uniqueDiffOn_Icc hT) hB_uniq
    have hcd_fst : ContDiffOn ℝ N (fun p : ℝ × X => phi i p.1)
        (Set.Icc (0 : ℝ) T ×ˢ B) :=
      ((hphi i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)
    have hcd_snd : ContDiffOn ℝ N (fun p : ℝ × X => psi i p.2)
        (Set.Icc (0 : ℝ) T ×ˢ B) :=
      ((hpsi i).of_le hN).comp contDiffOn_snd (fun p hp => hBO hp.2)
    have heqmode : (fun q : ℝ × X => phi i q.1 * psi i q.2) =
        (fun p : ℝ × X => phi i p.1) * (fun p : ℝ × X => psi i p.2) := rfl
    rw [heqmode]
    have hleib := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ)
      (f := fun p : ℝ × X => phi i p.1)
      (g := fun p : ℝ × X => psi i p.2)
      hcd_fst hcd_snd hUD hq hn
    refine le_trans hleib ?_
    change _ ≤ ∑ a ∈ Finset.range (n + 1), termf a i
    refine Finset.sum_le_sum (fun a ha => ?_)
    have han : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hanN : (a : WithTop ℕ∞) ≤ N := le_trans (by exact_mod_cast han) hn
    set S : ℝ := ∑ j ∈ Finset.range (a + 1), Real.sqrt (Cmf j i) with hS_def
    have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
    set Uexp : ℝ := w i ^ (-A) with hUexp_def
    set Vexp : ℝ := w i ^ (P : ℝ) with hVexp_def
    set Wexp : ℝ := wfun i with hWexp_def
    have hU_nn : 0 ≤ Uexp := Real.rpow_nonneg hbase_nn _
    have hV_nn : 0 ≤ Vexp := by
      rw [hVexp_def]
      exact Real.rpow_nonneg hbase_nn (P : ℝ)
    have hW_nn : 0 ≤ Wexp := hwfun_nn i
    have hUV : Uexp * Vexp = Wexp := by
      rw [hUexp_def, hVexp_def, hWexp_def]
      dsimp only [wfun]
      rw [← Real.rpow_add (lt_of_lt_of_le zero_lt_one (hw i))]
      congr 1
      rw [hA_def]
      ring_nf
    have hCφa_nn : 0 ≤ S * Uexp := mul_nonneg hS_nn hU_nn
    have hfst_bnd := norm_iteratedFDerivWithin_compFst_le N (phi i) (hphi i)
      hUD hT a hanN q hq (S * Uexp) (fun j hj => by
        rw [Real.norm_eq_abs]
        refine le_trans (htime_pt j (le_trans hj han) i q.1 hqt) ?_
        rw [hS_def, hUexp_def]
        refine mul_le_mul_of_nonneg_right ?_ hU_nn
        exact Finset.single_le_sum (f := fun j => Real.sqrt (Cmf j i))
          (fun j _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by omega)))
    have hsnd_bnd := norm_iteratedFDerivWithin_compSnd_le (psi i) hO (hpsi i)
      hBO hUD (n - a) q hq (Csp * Vexp) (fun j hj => by
        simpa [hVexp_def] using hCsp j (le_trans hj (Nat.sub_le n a)) i q.2 hq.2)
    have hgn_nn : 0 ≤ ‖iteratedFDerivWithin ℝ (n - a)
        (fun p : ℝ × X => psi i p.2) (Set.Icc (0 : ℝ) T ×ˢ B) q‖ := norm_nonneg _
    have hchoose_nn : 0 ≤ (n.choose a : ℝ) := by positivity
    have hprod :
        ‖iteratedFDerivWithin ℝ a (fun p : ℝ × X => phi i p.1)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖ *
        ‖iteratedFDerivWithin ℝ (n - a) (fun p : ℝ × X => psi i p.2)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖ ≤
        ((a.factorial : ℝ) * (S * Uexp) *
            (‖ContinuousLinearMap.fst ℝ ℝ X‖ + 1) ^ a) *
          (((n - a).factorial : ℝ) * (Csp * Vexp) *
            (‖ContinuousLinearMap.snd ℝ ℝ X‖ + 1) ^ (n - a)) :=
      mul_le_mul hfst_bnd hsnd_bnd hgn_nn (by positivity)
    calc (n.choose a : ℝ) *
          ‖iteratedFDerivWithin ℝ a (fun p : ℝ × X => phi i p.1)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖ *
          ‖iteratedFDerivWithin ℝ (n - a) (fun p : ℝ × X => psi i p.2)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖
        = (n.choose a : ℝ) *
          (‖iteratedFDerivWithin ℝ a (fun p : ℝ × X => phi i p.1)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖ *
          ‖iteratedFDerivWithin ℝ (n - a) (fun p : ℝ × X => psi i p.2)
            (Set.Icc (0 : ℝ) T ×ˢ B) q‖) := by ring_nf
      _ ≤ (n.choose a : ℝ) *
          (((a.factorial : ℝ) * (S * Uexp) *
            (‖ContinuousLinearMap.fst ℝ ℝ X‖ + 1) ^ a) *
          (((n - a).factorial : ℝ) * (Csp * Vexp) *
            (‖ContinuousLinearMap.snd ℝ ℝ X‖ + 1) ^ (n - a))) :=
        mul_le_mul_of_nonneg_left hprod hchoose_nn
      _ ≤ termf a i := by
        simp only [htermf_def, hKconst_def, hS_def, hUexp_def, hVexp_def]
        exact choose_mul_factorial_mul_pow_mul_factorial_mul_pow_le n a han
          (‖ContinuousLinearMap.fst ℝ ℝ X‖ + 1)
          (‖ContinuousLinearMap.snd ℝ ℝ X‖ + 1) Csp S Uexp Vexp Wexp
          (by linarith [norm_nonneg (ContinuousLinearMap.fst ℝ ℝ X)])
          (by linarith [norm_nonneg (ContinuousLinearMap.snd ℝ ℝ X)])
          hCsp_nn hS_nn hW_nn hUV

theorem contDiffOn_tsum_mul_of_weighted_deriv_bounds
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i)
    (hweyl : ∀ sigma : ℝ, 0 < sigma → Summable (fun i => w i ^ (-sigma)))
    (phi : ι → ℝ → ℝ) (psi : ι → X → ℝ) {T : ℝ} (hT : 0 < T)
    {U : Set X} (hU : IsOpen U)
    (hphi : ∀ i, ContDiff ℝ ∞ (phi i))
    (hpsi : ∀ i, ContDiffOn ℝ ∞ (psi i) U)
    (hmass : ∀ k : ℕ, ∀ sigma : ℝ, 0 ≤ sigma →
      ∃ C : ι → ℝ, Summable C ∧
        ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
          w i ^ sigma * (iteratedDeriv k (phi i) t) ^ 2 ≤ C i)
    (hjet : ∀ k : ℕ, ∃ C : ℝ, ∃ p : ℕ, 0 ≤ C ∧
      ∀ i, ∀ x ∈ U,
        ‖iteratedFDerivWithin ℝ k (psi i) U x‖ ≤ C * w i ^ p) :
    ContDiffOn ℝ ∞ (fun q : ℝ × X => ∑' i, phi i q.1 * psi i q.2)
      (Set.Icc (0 : ℝ) T ×ˢ U) := by
  classical
  refine contDiffOn_of_locally_contDiffOn ?_
  rintro ⟨t₀, y₀⟩ ⟨ht₀, hy₀⟩
  obtain ⟨ρ, hρ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  refine ⟨Set.univ ×ˢ Metric.ball y₀ (ρ / 2), isOpen_univ.prod Metric.isOpen_ball,
    ⟨Set.mem_univ t₀, Metric.mem_ball_self (by positivity)⟩, ?_⟩
  set Bc : Set X := Metric.closedBall y₀ (ρ / 2) with hBc_def
  have hball_le : Metric.ball y₀ (ρ / 2) ⊆ Bc := Metric.ball_subset_closedBall
  have hBc_sub : Bc ⊆ U := by
    intro x hx
    rw [hBc_def, Metric.mem_closedBall] at hx
    exact hball_sub (by rw [Metric.mem_ball]; linarith)
  have hBc_int_ne : (interior Bc).Nonempty := by
    rw [hBc_def, interior_closedBall y₀ (by positivity : (ρ / 2) ≠ 0)]
    exact ⟨y₀, Metric.mem_ball_self (by positivity)⟩
  have hBc_uniq : UniqueDiffOn ℝ Bc :=
    uniqueDiffOn_convex (convex_closedBall y₀ (ρ / 2)) hBc_int_ne
  have hmajor := exists_iteratedFDerivWithin_summable_majorant_of_weighted_deriv_bounds
    (w := w) hw ⟨1, one_pos, hweyl 1 one_pos⟩ phi psi hT hU hBc_uniq hBc_sub
    ∞ le_rfl hphi hpsi
    (fun k _ sigma hsigma => hmass k sigma hsigma)
    (fun k _ => by
      obtain ⟨C, p, hC, hb⟩ := hjet k
      exact ⟨C, p, hC, fun i x hx => hb i x (hBc_sub hx)⟩)
  let v : ℕ → ι → ℝ := fun k => Classical.choose (hmajor k (by simp))
  have hv_spec : ∀ k, Summable (v k) ∧
      ∀ i (q : ℝ × X), q ∈ Set.Icc (0 : ℝ) T ×ˢ Bc →
        ‖iteratedFDerivWithin ℝ k (fun q : ℝ × X => phi i q.1 * psi i q.2)
            (Set.Icc (0 : ℝ) T ×ˢ Bc) q‖ ≤ v k i :=
    fun k => Classical.choose_spec (hmajor k (by simp))
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) T ×ˢ Bc) :=
    (convex_Icc (0 : ℝ) T).prod (convex_closedBall y₀ (ρ / 2))
  have hUD : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T ×ˢ Bc) :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hT) hBc_uniq
  have hf : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × X => phi i q.1 * psi i q.2)
      (Set.Icc (0 : ℝ) T ×ˢ Bc) := by
    intro i
    exact (((hphi i).contDiffOn).comp contDiffOn_fst (Set.mapsTo_fst_prod)).mul
      ((hpsi i).comp contDiffOn_snd (fun p hp => hBc_sub hp.2))
  have htsum_Bc : ContDiffOn ℝ ∞
      (fun q : ℝ × X => ∑' i, phi i q.1 * psi i q.2)
      (Set.Icc (0 : ℝ) T ×ˢ Bc) := by
    refine DifferentialGeometry.Analysis.contDiffOn_tsum hUD hconv hf
      (fun k _ => (hv_spec k).1)
      (fun k i q hq _ => (hv_spec k).2 i q hq)
      (x₀ := ((0 : ℝ), y₀)) ⟨Set.left_mem_Icc.mpr hT.le, Metric.mem_closedBall_self (by positivity)⟩
  have hslab_inter :
      (Set.Icc (0 : ℝ) T ×ˢ U) ∩ (Set.univ ×ˢ Metric.ball y₀ (ρ / 2)) =
        Set.Icc (0 : ℝ) T ×ˢ Metric.ball y₀ (ρ / 2) := by
    rw [Set.prod_inter_prod, Set.inter_univ, Set.inter_eq_right.mpr (hball_le.trans hBc_sub)]
  rw [hslab_inter]
  exact htsum_Bc.mono (Set.prod_mono (le_refl _) hball_le)

end Spectral
end Analysis
end DifferentialGeometry

end

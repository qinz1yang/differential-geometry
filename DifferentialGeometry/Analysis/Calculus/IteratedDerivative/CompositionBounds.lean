module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section

section CompositionBody

set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff Topology BigOperators

namespace DifferentialGeometry.Analysis

variable {P E F G : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem continuousOn_iteratedFDeriv_comp
    {U : Set E} (hU : IsOpen U) {V : Set F} (hV : IsOpen V)
    (f : P → E → F) (hf : ∀ p, ContDiffOn ℝ ∞ (f p) U)
    (Φ : F → G) (hΦ : ContDiffOn ℝ ∞ Φ V)
    {K : Set (P × E)} (hKU : ∀ q ∈ K, q.2 ∈ U)
    (hmap : ∀ q ∈ K, f q.1 q.2 ∈ V) (a : ℕ)
    (hjets : ∀ j, j ≤ a → ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j (f q.1) q.2) K) :
    ContinuousOn (fun q : P × E => iteratedFDeriv ℝ a (fun x => Φ (f q.1 x)) q.2) K := by
  classical
  have hf0 : ContinuousOn (fun q : P × E => f q.1 q.2) K := by
    have h := (hjets 0 (Nat.zero_le a)).eval_const (fun i : Fin 0 => Fin.elim0 i)
    simpa only [iteratedFDeriv_zero_apply] using h
  have houter (j : ℕ) : ContinuousOn
      (fun q : P × E => iteratedFDeriv ℝ j Φ (f q.1 q.2)) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv hΦ hV
      (by exact_mod_cast le_top)).comp hf0 hmap
  have hseries : ContinuousOn (fun q : P × E =>
      (ftaylorSeries ℝ Φ (f q.1 q.2)).taylorComp (ftaylorSeries ℝ (f q.1) q.2) a) K := by
    unfold FormalMultilinearSeries.taylorComp
    apply continuousOn_finsetSum
    intro c _
    let B := c.compAlongOrderedFinpartitionL ℝ E F G
    change ContinuousOn
      (fun q : P × E => B (iteratedFDeriv ℝ c.length Φ (f q.1 q.2))
        (fun i => iteratedFDeriv ℝ (c.partSize i) (f q.1) q.2)) K
    exact B.continuous_uncurry_of_multilinear.comp_continuousOn
      ((houter c.length).prodMk (continuousOn_pi.mpr fun i => hjets _ (c.partSize_le i)))
  refine hseries.congr ?_
  intro q hq
  exact iteratedFDeriv_comp
    (hΦ.contDiffAt (hV.mem_nhds (hmap q hq)))
    ((hf q.1).contDiffAt (hU.mem_nhds (hKU q hq)))
    (by exact_mod_cast le_top : (a : WithTop ℕ∞) ≤ ∞)

end DifferentialGeometry.Analysis

end

end CompositionBody

noncomputable section

open Set Filter Topology
open scoped Nat ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

universe uE uF uG

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem norm_le_pow_of_le_of_one_le
    {a D : ℝ} (hD1 : 1 ≤ D) {i : ℕ} (hi : 1 ≤ i) (ha : a ≤ D) :
    a ≤ D ^ i := by
  refine ha.trans ?_
  calc D = D ^ 1 := (pow_one D).symm
    _ ≤ D ^ i := pow_le_pow_right₀ hD1 hi

theorem norm_iteratedFDeriv_comp_le_max_pow
    {g : E → F} {f : F → G} {n : ℕ} {N : WithTop ℕ∞}
    (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g) (hn : (n : WithTop ℕ∞) ≤ N) (x : E)
    {Cf Cg : ℝ}
    (hCf : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ Cf)
    (hCg : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ Cg) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ n ! * Cf * (max Cg 1) ^ n := by
  have hD1 : (1 : ℝ) ≤ max Cg 1 := le_max_right _ _
  have hCg' : ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i g x‖ ≤ (max Cg 1) ^ i := by
    intro i hi1 hin
    exact norm_le_pow_of_le_of_one_le hD1 hi1
      ((hCg i hi1 hin).trans (le_max_left _ _))
  exact norm_iteratedFDeriv_comp_le (𝕜 := ℝ) hf hg hn x hCf hCg'

theorem norm_iteratedFDeriv_comp_le_envelope
    {g : E → F} {f : F → G} {n : ℕ} {N : WithTop ℕ∞}
    (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g) (hn : (n : WithTop ℕ∞) ≤ N) (x : E)
    {Cf Cg : ℝ} (hCf0 : 0 ≤ Cf) (hCg0 : 0 ≤ Cg)
    (hCf : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ Cf)
    (hCg : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ Cg) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ n ! * Cf * (1 + Cg) ^ n := by
  refine (norm_iteratedFDeriv_comp_le_max_pow hf hg hn x hCf hCg).trans ?_
  have hmax_le : max Cg 1 ≤ 1 + Cg := by
    rcases le_total Cg 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hbase_nonneg : (0 : ℝ) ≤ max Cg 1 := le_trans zero_le_one (le_max_right _ _)
  have hpow : (max Cg 1) ^ n ≤ (1 + Cg) ^ n :=
    pow_le_pow_left₀ hbase_nonneg hmax_le n
  have hcoef_nonneg : 0 ≤ (n ! : ℝ) * Cf :=
    mul_nonneg (by positivity) hCf0
  exact mul_le_mul_of_nonneg_left hpow hcoef_nonneg

private theorem exists_uniform_iteratedFDeriv_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {h : E → H} {N : WithTop ℕ∞} (hh : ContDiff ℝ N h)
    {A : Set E} (hA : IsCompact A) (hAne : A.Nonempty) {n : ℕ} (hn : (n : WithTop ℕ∞) ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, i ≤ n → ∀ y ∈ A, ‖iteratedFDeriv ℝ i h y‖ ≤ C := by
  classical
  have hcont : ∀ i, i ≤ n → Continuous fun y => iteratedFDeriv ℝ i h y := by
    intro i hi
    have hin : (i : WithTop ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast (Nat.cast_le.mpr hi : (i : ℕ∞) ≤ (n : ℕ∞))) hn
    exact (hh.of_le hin).continuous_iteratedFDeriv (m := i) le_rfl
  have hmax : ∀ i, i ≤ n → ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y ∈ A, ‖iteratedFDeriv ℝ i h y‖ ≤ Mi := by
    intro i hi
    obtain ⟨z, hzA, hzmax⟩ :=
      hA.exists_isMaxOn hAne ((hcont i hi).norm.continuousOn)
    refine ⟨‖iteratedFDeriv ℝ i h z‖, norm_nonneg _, ?_⟩
    intro y hy
    exact hzmax hy
  choose Mi hMi0 hMib using hmax
  let C : ℝ := (Finset.range (n + 1)).sup' (by simp) fun i =>
    if hi : i ≤ n then Mi i hi else 0
  have hCnonneg : 0 ≤ C := by
    refine Finset.le_sup'_of_le _ (by simp : (0 : ℕ) ∈ Finset.range (n + 1)) ?_
    simp only [Nat.zero_le, dite_eq_left]
    exact hMi0 0 (Nat.zero_le n)
  refine ⟨C, hCnonneg, ?_⟩
  intro i hi y hy
  refine (hMib i hi y hy).trans ?_
  have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  refine Finset.le_sup'_of_le _ hmem ?_
  simp only [hi, dite_eq_left, le_refl]

theorem norm_iteratedFDeriv_comp_le_on_compact
    {g : E → F} {f : F → G} {n : ℕ} {N : WithTop ℕ∞}
    (hf : ContDiff ℝ N f) (hg : ContDiff ℝ N g) (hn : (n : WithTop ℕ∞) ≤ N)
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ C := by
  have hgK : IsCompact (g '' K) := hK.image hg.continuous
  have hgKne : (g '' K).Nonempty := hKne.image g
  obtain ⟨Cf, hCf0, hCfb⟩ :=
    exists_uniform_iteratedFDeriv_bound (E := F) hf hgK hgKne hn
  obtain ⟨Cg, hCg0, hCgb⟩ :=
    exists_uniform_iteratedFDeriv_bound (E := E) hg hK hKne hn
  refine ⟨n ! * Cf * (1 + Cg) ^ n, ?_, ?_⟩
  · have : (0 : ℝ) ≤ n ! * Cf := mul_nonneg (by positivity) hCf0
    have hpow : (0 : ℝ) ≤ (1 + Cg) ^ n := by positivity
    exact mul_nonneg this hpow
  · intro x hx
    have hCf : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i f (g x)‖ ≤ Cf := fun i hi =>
      hCfb i hi (g x) (mem_image_of_mem g hx)
    have hCg : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ Cg := fun i _ hi =>
      hCgb i hi x hx
    exact norm_iteratedFDeriv_comp_le_envelope hf hg hn x hCf0 hCg0 hCf hCg


section MulCompBound

private theorem norm_iteratedFDerivWithin_comp_le_sumDeriv
    {g : F → ℝ} {f : E → F} {n : ℕ} {N : WithTop ℕ∞}
    {s : Set E} {t : Set F} {x : E}
    (hg : ContDiffOn ℝ N g t) (hf : ContDiffOn ℝ N f s) (hn : (n : WithTop ℕ∞) ≤ N)
    (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hst : MapsTo f s t) (hx : x ∈ s) {D : ℝ}
    (hD : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ D ^ i) :
    ‖iteratedFDerivWithin ℝ n (g ∘ f) s x‖ ≤
      (n ! : ℝ) * (∑ i ∈ Finset.range (n + 1),
          ‖iteratedFDerivWithin ℝ i g t (f x)‖) * D ^ n := by
  classical
  set C : ℝ := ∑ i ∈ Finset.range (n + 1),
      ‖iteratedFDerivWithin ℝ i g t (f x)‖ with hC_def
  have hC_ge : ∀ i, i ≤ n → ‖iteratedFDerivWithin ℝ i g t (f x)‖ ≤ C := by
    intro i hi
    rw [hC_def]
    refine Finset.single_le_sum (f := fun j =>
        ‖iteratedFDerivWithin ℝ j g t (f x)‖) (fun j _ => norm_nonneg _) ?_
    exact Finset.mem_range_succ_iff.mpr hi
  exact norm_iteratedFDerivWithin_comp_le hg hf hn ht hs hst hx hC_ge hD

theorem exists_iteratedFDeriv_mul_comp_le {d k : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hV : IsOpen V)
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hT : ContDiffOn ℝ ∞ T U) (hTU : MapsTo T U V)
    {rho : EuclideanSpace ℝ (Fin d) → ℝ} (hrho : ContDiffOn ℝ ∞ rho U)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, ContDiffOn ℝ ∞ u V →
      ∀ j ≤ k, ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => rho y * u (T y)) y‖ ≤
          C * ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i u (T y)‖ := by
  classical
  have hU_unique : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hV_unique : UniqueDiffOn ℝ V := hV.uniqueDiffOn
  have hT_iter_contOn : ∀ i : ℕ,
      ContinuousOn (fun y => iteratedFDerivWithin ℝ i T U y) U :=
    fun i => hT.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU_unique
  have hrho_iter_contOn : ∀ i : ℕ,
      ContinuousOn (fun y => iteratedFDerivWithin ℝ i rho U y) U :=
    fun i => hrho.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hU_unique
  obtain ⟨D, hD_one, hD_bd⟩ : ∃ D : ℝ, 1 ≤ D ∧ ∀ i, i ≤ k → ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ i T U y‖ ≤ D := by
    by_cases hKne : K.Nonempty
    · have hmax : ∀ i, i ≤ k → ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y ∈ K,
          ‖iteratedFDerivWithin ℝ i T U y‖ ≤ Mi := by
        intro i _
        have hcontK : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ i T U y‖) K :=
          continuous_norm.comp_continuousOn ((hT_iter_contOn i).mono hKU)
        obtain ⟨z, _hz, hz_max⟩ := hK.exists_isMaxOn hKne hcontK
        exact ⟨_, norm_nonneg _, fun y hy => hz_max hy⟩
      choose Mi hMi0 hMib using hmax
      refine ⟨max 1 ((Finset.range (k + 1)).sup' (by simp)
        (fun i => if hi : i ≤ k then Mi i hi else 0)), le_max_left _ _, ?_⟩
      intro i hi y hy
      refine (hMib i hi y hy).trans ?_
      refine le_trans ?_ (le_max_right _ _)
      refine Finset.le_sup'_of_le _ (Finset.mem_range_succ_iff.mpr hi) ?_
      simp only [hi, dite_eq_left, le_refl]
    · exact ⟨1, le_refl _, fun i _ y hy => absurd ⟨y, hy⟩ hKne⟩
  obtain ⟨B, hB0, hB_bd⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i, i ≤ k → ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ i rho U y‖ ≤ B := by
    by_cases hKne : K.Nonempty
    · have hmax : ∀ i, i ≤ k → ∃ Mi : ℝ, 0 ≤ Mi ∧ ∀ y ∈ K,
          ‖iteratedFDerivWithin ℝ i rho U y‖ ≤ Mi := by
        intro i _
        have hcontK : ContinuousOn (fun y => ‖iteratedFDerivWithin ℝ i rho U y‖) K :=
          continuous_norm.comp_continuousOn ((hrho_iter_contOn i).mono hKU)
        obtain ⟨z, _hz, hz_max⟩ := hK.exists_isMaxOn hKne hcontK
        exact ⟨_, norm_nonneg _, fun y hy => hz_max hy⟩
      choose Mi hMi0 hMib using hmax
      refine ⟨(Finset.range (k + 1)).sup' (by simp)
        (fun i => if hi : i ≤ k then Mi i hi else 0), ?_, ?_⟩
      · refine Finset.le_sup'_of_le _ (Finset.mem_range_succ_iff.mpr (Nat.zero_le k)) ?_
        simp only [Nat.zero_le, dite_eq_left]
        exact hMi0 0 (Nat.zero_le k)
      · intro i hi y hy
        refine (hMib i hi y hy).trans ?_
        refine Finset.le_sup'_of_le _ (Finset.mem_range_succ_iff.mpr hi) ?_
        simp only [hi, dite_eq_left, le_refl]
    · exact ⟨0, le_refl _, fun i _ y hy => absurd ⟨y, hy⟩ hKne⟩
  refine ⟨(k + 1 : ℕ) * (2 ^ k : ℕ) * ((k ! : ℝ) * B * D ^ k + 1), ?_, ?_⟩
  · have hD_nonneg : (0 : ℝ) ≤ D := le_trans zero_le_one hD_one
    have h2 : (0 : ℝ) ≤ (k ! : ℝ) * B * D ^ k + 1 := by
      have h1 : (0 : ℝ) ≤ (k ! : ℝ) * B * D ^ k :=
        mul_nonneg (mul_nonneg (by positivity) hB0) (pow_nonneg hD_nonneg k)
      linarith
    exact mul_nonneg (by positivity) h2
  · intro u hu_smooth j hj y hy
    have hyU : y ∈ U := hKU hy
    set S : ℝ := ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i u (T y)‖ with hS_def
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hcomp_contDiffOn : ContDiffOn ℝ ∞ (fun z => u (T z)) U := hu_smooth.comp hT hTU
    have h_lhs_eq : iteratedFDeriv ℝ j (fun z => rho z * u (T z)) y =
        iteratedFDerivWithin ℝ j (fun z => rho z * u (T z)) U y :=
      (iteratedFDerivWithin_of_isOpen j hU hyU).symm
    rw [h_lhs_eq]
    have h_leibniz := norm_iteratedFDerivWithin_mul_le
      (f := rho) (g := fun z => u (T z))
      (hrho.of_le (by exact_mod_cast le_top))
      (hcomp_contDiffOn.of_le (by exact_mod_cast le_top))
      hU_unique hyU (n := j) le_rfl
    have hT_shape : ∀ m : ℕ, m ≤ k → ∀ i, 1 ≤ i → i ≤ m →
        ‖iteratedFDerivWithin ℝ i T U y‖ ≤ D ^ i := by
      intro m hm i hi1 him
      have hi_le_k : i ≤ k := le_trans him hm
      calc ‖iteratedFDerivWithin ℝ i T U y‖ ≤ D := hD_bd i hi_le_k y hy
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ D ^ i := pow_le_pow_right₀ hD_one hi1
    have h_faa : ∀ m : ℕ, m ≤ j →
        ‖iteratedFDerivWithin ℝ m (fun z => u (T z)) U y‖ ≤
          (m ! : ℝ) * (∑ i ∈ Finset.range (m + 1),
              ‖iteratedFDerivWithin ℝ i u V (T y)‖) * D ^ m := by
      intro m hm
      have hm_le_k : m ≤ k := le_trans hm hj
      exact norm_iteratedFDerivWithin_comp_le_sumDeriv
        (g := u) (f := T) hu_smooth hT (by exact_mod_cast le_top)
        hV_unique hU_unique hTU hyU
        (fun i hi1 him => hT_shape m hm_le_k i hi1 him)
    have h_raw_within_eq : ∀ i : ℕ,
        iteratedFDerivWithin ℝ i u V (T y) = iteratedFDeriv ℝ i u (T y) :=
      fun i => iteratedFDerivWithin_of_isOpen i hV (hTU hyU)
    have h_inner_sum_le : ∀ m : ℕ, m ≤ j →
        (∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i u (T y)‖) ≤ S := by
      intro m hm
      rw [hS_def]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => norm_nonneg _)
      intro i hi
      rw [Finset.mem_range] at hi ⊢
      omega
    have h_faa' : ∀ m : ℕ, m ≤ j →
        ‖iteratedFDerivWithin ℝ m (fun z => u (T z)) U y‖ ≤ (m ! : ℝ) * S * D ^ m := by
      intro m hm
      refine (h_faa m hm).trans ?_
      have h_rw : (∑ i ∈ Finset.range (m + 1),
          ‖iteratedFDerivWithin ℝ i u V (T y)‖) =
          ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i u (T y)‖ := by
        exact Finset.sum_congr rfl (fun i _ => by rw [h_raw_within_eq i])
      rw [h_rw]
      have hm_factorial_nonneg : (0 : ℝ) ≤ (m ! : ℝ) := by positivity
      have hDm_nonneg : (0 : ℝ) ≤ D ^ m := pow_nonneg (le_trans zero_le_one hD_one) m
      have h_sum_le := h_inner_sum_le m hm
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_sum_le hm_factorial_nonneg)
        hDm_nonneg
    have h_summand_bound : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i rho U y‖ *
          ‖iteratedFDerivWithin ℝ (j - i) (fun z => u (T z)) U y‖ ≤
        (j.choose i : ℝ) * B * (((j - i)! : ℝ) * S * D ^ (j - i)) := by
      intro i hi
      have hi_le_j : i ≤ j := Finset.mem_range_succ_iff.mp hi
      have hi_le_k : i ≤ k := le_trans hi_le_j hj
      have h_rho_i : ‖iteratedFDerivWithin ℝ i rho U y‖ ≤ B := hB_bd i hi_le_k y hy
      have h_comp_i : ‖iteratedFDerivWithin ℝ (j - i) (fun z => u (T z)) U y‖ ≤
          ((j - i)! : ℝ) * S * D ^ (j - i) := h_faa' (j - i) (Nat.sub_le j i)
      have hchoose_nonneg : (0 : ℝ) ≤ (j.choose i : ℝ) := by positivity
      have h_rho_nonneg : (0 : ℝ) ≤ ‖iteratedFDerivWithin ℝ i rho U y‖ := norm_nonneg _
      have h_comp_nonneg : (0 : ℝ) ≤
          ‖iteratedFDerivWithin ℝ (j - i) (fun z => u (T z)) U y‖ := norm_nonneg _
      calc (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i rho U y‖ *
            ‖iteratedFDerivWithin ℝ (j - i) (fun z => u (T z)) U y‖
          ≤ (j.choose i : ℝ) * B *
              ‖iteratedFDerivWithin ℝ (j - i) (fun z => u (T z)) U y‖ := by
            gcongr
        _ ≤ (j.choose i : ℝ) * B * (((j - i)! : ℝ) * S * D ^ (j - i)) := by
            gcongr
    have h_sum_bound :
        ‖iteratedFDerivWithin ℝ j (fun z => rho z * u (T z)) U y‖ ≤
          ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * B * (((j - i)! : ℝ) * S * D ^ (j - i)) :=
      h_leibniz.trans (Finset.sum_le_sum h_summand_bound)
    have h_RHS_le : ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * B * (((j - i)! : ℝ) * S * D ^ (j - i)) ≤
          ((k + 1 : ℕ) * (2 ^ k : ℕ) * ((k ! : ℝ) * B * D ^ k + 1)) * S := by
      have h_each : ∀ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * B * (((j - i)! : ℝ) * S * D ^ (j - i)) ≤
            (2 ^ k : ℕ) * B * ((k ! : ℝ) * S * D ^ k) := by
        intro i hi
        have hi_le_j : i ≤ j := Finset.mem_range_succ_iff.mp hi
        have h_choose : (j.choose i : ℝ) ≤ (2 ^ k : ℕ) := by
          have h1 : j.choose i ≤ 2 ^ j := by
            calc j.choose i ≤ ∑ m ∈ Finset.range (j + 1), j.choose m :=
                  Finset.single_le_sum (f := fun m => j.choose m)
                    (fun m _ => Nat.zero_le _) (Finset.mem_range_succ_iff.mpr hi_le_j)
              _ = 2 ^ j := by rw [Nat.sum_range_choose]
          have h2 : (2 : ℕ) ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hj
          exact_mod_cast le_trans h1 h2
        have h_fact : ((j - i)! : ℝ) ≤ (k ! : ℝ) := by
          have : (j - i)! ≤ k ! := Nat.factorial_le (le_trans (Nat.sub_le j i) hj)
          exact_mod_cast this
        have h_pow : D ^ (j - i) ≤ D ^ k :=
          pow_le_pow_right₀ hD_one (le_trans (Nat.sub_le j i) hj)
        have hB_nonneg : (0 : ℝ) ≤ B := hB0
        have hS_nn : (0 : ℝ) ≤ S := hS_nonneg
        have hD_nn : (0 : ℝ) ≤ D := le_trans zero_le_one hD_one
        gcongr
      refine (Finset.sum_le_sum h_each).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hj 1
      have hterm_nonneg : (0 : ℝ) ≤ (2 ^ k : ℕ) * B * ((k ! : ℝ) * S * D ^ k) := by
        have hS_nn : (0 : ℝ) ≤ S := hS_nonneg
        have hD_nn : (0 : ℝ) ≤ D := le_trans zero_le_one hD_one
        positivity
      calc ((j + 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) * B * ((k ! : ℝ) * S * D ^ k))
          ≤ ((k + 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) * B * ((k ! : ℝ) * S * D ^ k)) := by
            gcongr
        _ = ((k + 1 : ℕ) : ℝ) * (2 ^ k : ℕ) * ((k ! : ℝ) * B * D ^ k) * S := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * (2 ^ k : ℕ) * ((k ! : ℝ) * B * D ^ k + 1) * S := by
            have hkbd_le : (k ! : ℝ) * B * D ^ k ≤ (k ! : ℝ) * B * D ^ k + 1 := by linarith
            gcongr
    rw [hS_def]
    exact h_sum_bound.trans h_RHS_le

end MulCompBound

end Calculus
end Analysis
end DifferentialGeometry

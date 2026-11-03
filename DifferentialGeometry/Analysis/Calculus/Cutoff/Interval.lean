module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_eqOn_one_tsupport_subset_Ioo {a b a' b' : ℝ}
    (ha : a' < a) (hb : b < b') :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) χ ∧
      Set.EqOn χ 1 (Set.Icc a b) ∧
      tsupport χ ⊆ Set.Ioo a' b' ∧ ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  set p : ℝ := (a' + a) / 2 with hp_def
  set q : ℝ := (b + b') / 2 with hq_def
  have hpa' : a' < p := by rw [hp_def]; linarith
  have hpa : p < a := by rw [hp_def]; linarith
  have hqb : b < q := by rw [hq_def]; linarith
  have hqb' : q < b' := by rw [hq_def]; linarith
  have hclosed_t : IsClosed (Set.Icc a b) := isClosed_Icc
  have hclosed_s : IsClosed ((Set.Ioo p q)ᶜ) := isOpen_Ioo.isClosed_compl
  have hdisj : Disjoint ((Set.Ioo p q)ᶜ) (Set.Icc a b) := by
    rw [Set.disjoint_compl_left_iff_subset]
    intro x hx
    exact ⟨lt_of_lt_of_le hpa hx.1, lt_of_le_of_lt hx.2 hqb⟩
  obtain ⟨f, hf0, hf1, hfIcc⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℝ) (n := (⊤ : ℕ∞)) hclosed_s hclosed_t hdisj
  refine ⟨f, ?_, hf1, ?_, hfIcc⟩
  · rw [← contMDiff_iff_contDiff]
    exact f.contMDiff
  · have hsupp : Function.support (f : ℝ → ℝ) ⊆ Set.Ioo p q := by
      intro x hx
      by_contra hxc
      exact hx (hf0 hxc)
    have hclosure : tsupport (f : ℝ → ℝ) ⊆ Set.Icc p q := by
      rw [tsupport]
      exact closure_minimal (hsupp.trans Set.Ioo_subset_Icc_self) isClosed_Icc
    refine hclosure.trans ?_
    intro x hx
    exact ⟨lt_of_lt_of_le hpa' hx.1, lt_of_le_of_lt hx.2 hqb'⟩

theorem exists_contDiff_eq_on_id_abs_le {a b lam : ℝ}
    (hlam : 0 < lam) (ha : -lam < a) (hb : b < lam) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) τ ∧
      Set.EqOn τ id (Set.Icc a b) ∧ ∀ t, |τ t| ≤ lam := by
  obtain ⟨χ, hχ_cd, hχ_one, hχ_support, hχ_range⟩ :=
    exists_contDiff_eqOn_one_tsupport_subset_Ioo (a := a) (b := b) (a' := -lam) (b' := lam)
      (by linarith) hb
  refine ⟨fun t => χ t * t, hχ_cd.mul contDiff_id, ?_, ?_⟩
  · intro t ht
    change χ t * t = t
    rw [hχ_one ht]
    simp
  · intro t
    change |χ t * t| ≤ lam
    by_cases htΩ : t ∈ Set.Ioo (-lam : ℝ) lam
    · have hχ_abs : |χ t| ≤ 1 := by
        rw [abs_of_nonneg (hχ_range t).1]
        exact (hχ_range t).2
      have ht_abs : |t| ≤ lam := by
        rw [abs_le]
        exact ⟨le_of_lt htΩ.1, le_of_lt htΩ.2⟩
      calc
        |χ t * t| = |χ t| * |t| := abs_mul _ _
        _ ≤ 1 * lam := mul_le_mul hχ_abs ht_abs (abs_nonneg _) (by norm_num)
        _ = lam := one_mul _
    · have hnot_tsupport : t ∉ tsupport χ := fun h => htΩ (hχ_support h)
      have hχ_zero : χ t = 0 := by
        have hnot_support : t ∉ Function.support χ := fun h =>
          hnot_tsupport (subset_closure h)
        simpa [Function.support] using hnot_support
      simpa [hχ_zero] using hlam.le

end DifferentialGeometry.Analysis

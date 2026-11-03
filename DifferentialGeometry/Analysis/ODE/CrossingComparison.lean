module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.ODE

theorem le_pow_mul_of_finset_jumps {d : ℝ → ℝ≥0∞} {a t : ℝ} (hat : a ≤ t)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) {C : ℝ≥0∞} (hC : 1 ≤ C) (n : ℕ) (S J : Finset ℝ)
    (_hJS : J ⊆ S) (_hS : ∀ s ∈ S, a < s ∧ s ≤ t) (hcard : J.card ≤ n)
    (hslab : ∀ v w, a ≤ v → v ≤ w → w ≤ t →
      (∀ s ∈ S, ¬ (v < s ∧ s ≤ w)) →
      d v ≤ d w + ENNReal.ofReal (Λ * (w - v)))
    (hjumpC : ∀ s ∈ J, ∀ v, a ≤ v → v < s →
      (∀ r ∈ S, ¬ (v < r ∧ r < s)) →
      d v ≤ C * d s + ENNReal.ofReal (Λ * (s - v)))
    (hjump1 : ∀ s ∈ S, s ∉ J → ∀ v, a ≤ v → v < s →
      (∀ r ∈ S, ¬ (v < r ∧ r < s)) →
      d v ≤ d s + ENNReal.ofReal (Λ * (s - v))) :
    ∀ v, a ≤ v → v ≤ t →
      d v ≤ C ^ n * (d t + ENNReal.ofReal (Λ * (t - v))) := by
  classical
  have _ : a ≤ t := hat
  have key : ∀ (m : ℕ) (w : ℝ), a ≤ w → w ≤ t →
      (S.filter (fun s => w < s ∧ s ≤ t)).card = m →
      d w ≤ C ^ (J.filter (fun s => w < s ∧ s ≤ t)).card *
        (d t + ENNReal.ofReal (Λ * (t - w))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w haw hwt hm
      by_cases hEmpty : S.filter (fun s => w < s ∧ s ≤ t) = ∅
      · have hnone : ∀ s ∈ S, ¬ (w < s ∧ s ≤ t) := by
          intro s hs hmem
          have : s ∈ S.filter (fun s => w < s ∧ s ≤ t) :=
            Finset.mem_filter.mpr ⟨hs, hmem⟩
          rw [hEmpty] at this
          exact Finset.notMem_empty s this
        have h1 := hslab w t haw hwt le_rfl hnone
        have hCk : 1 ≤ C ^ (J.filter (fun s => w < s ∧ s ≤ t)).card :=
          one_le_pow₀ hC
        exact h1.trans (le_mul_of_one_le_left zero_le hCk)
      · let s := (S.filter (fun r => w < r ∧ r ≤ t)).min'
          (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        have hs : s ∈ S.filter (fun r => w < r ∧ r ≤ t) := Finset.min'_mem _ _
        have hsmin : ∀ r ∈ S.filter (fun r => w < r ∧ r ≤ t), s ≤ r :=
          fun r hr => Finset.min'_le _ _ hr
        obtain ⟨hsS, hws, hst⟩ := Finset.mem_filter.mp hs
        have has : a ≤ s := haw.trans hws.le
        have hnotbetween : ∀ r ∈ S, ¬ (w < r ∧ r < s) := by
          intro r hr hmem
          have hrT : r ∈ S.filter (fun r => w < r ∧ r ≤ t) :=
            Finset.mem_filter.mpr ⟨hr, hmem.1, hmem.2.le.trans hst⟩
          exact (not_lt_of_ge (hsmin r hrT)) hmem.2
        have hsub : S.filter (fun r => s < r ∧ r ≤ t) ⊆
            S.filter (fun r => w < r ∧ r ≤ t) := by
          intro r hr
          obtain ⟨hrS, hsr, hrt⟩ := Finset.mem_filter.mp hr
          exact Finset.mem_filter.mpr ⟨hrS, hws.trans hsr, hrt⟩
        have hssub : S.filter (fun r => s < r ∧ r ≤ t) ⊂
            S.filter (fun r => w < r ∧ r ≤ t) := by
          refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨s, hs, ?_⟩
          intro hmem
          obtain ⟨-, hss⟩ := Finset.mem_filter.mp hmem
          exact (lt_irrefl s) hss.1
        have hcard_lt : (S.filter (fun r => s < r ∧ r ≤ t)).card < m := by
          rw [← hm]
          exact Finset.card_lt_card hssub
        have hIH := ih _ hcard_lt s has hst rfl
        have hsplit : ENNReal.ofReal (Λ * (t - w)) =
            ENNReal.ofReal (Λ * (t - s)) + ENNReal.ofReal (Λ * (s - w)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hΛ (sub_nonneg.mpr hst))
            (mul_nonneg hΛ (sub_nonneg.mpr hws.le))]
          congr 1
          ring
        by_cases hsJ : s ∈ J
        · have hj := hjumpC s hsJ w haw hws hnotbetween
          have hins : J.filter (fun r => w < r ∧ r ≤ t) =
              insert s (J.filter (fun r => s < r ∧ r ≤ t)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hrJ, hwr, hrt⟩
              by_cases hrs : r = s
              · exact Or.inl hrs
              · right
                exact ⟨hrJ, lt_of_le_of_ne
                  (hsmin r (Finset.mem_filter.mpr ⟨(_hJS hrJ), hwr, hrt⟩))
                  (Ne.symm hrs), hrt⟩
            · rintro (rfl | ⟨hrJ, hsr, hrt⟩)
              · exact ⟨hsJ, hws, hst⟩
              · exact ⟨hrJ, hws.trans hsr, hrt⟩
          have hcardJ : (J.filter (fun r => w < r ∧ r ≤ t)).card =
              (J.filter (fun r => s < r ∧ r ≤ t)).card + 1 := by
            rw [hins, Finset.card_insert_of_notMem]
            intro hmem
            obtain ⟨-, hss⟩ := Finset.mem_filter.mp hmem
            exact (lt_irrefl s) hss.1
          have hpow : C * C ^ (J.filter (fun r => s < r ∧ r ≤ t)).card ≤
              C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card := by
            rw [← pow_succ', hcardJ]
          calc d w ≤ C * d s + ENNReal.ofReal (Λ * (s - w)) := hj
            _ ≤ C * (C ^ (J.filter (fun r => s < r ∧ r ≤ t)).card *
                  (d t + ENNReal.ofReal (Λ * (t - s)))) +
                  ENNReal.ofReal (Λ * (s - w)) :=
              add_le_add (mul_le_mul_right hIH C) le_rfl
            _ = (C * C ^ (J.filter (fun r => s < r ∧ r ≤ t)).card) *
                  (d t + ENNReal.ofReal (Λ * (t - s))) +
                  ENNReal.ofReal (Λ * (s - w)) := by rw [mul_assoc]
            _ ≤ C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card *
                  (d t + ENNReal.ofReal (Λ * (t - s))) +
                  C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card *
                    ENNReal.ofReal (Λ * (s - w)) :=
              add_le_add (mul_le_mul_left hpow _)
                (le_mul_of_one_le_left zero_le (one_le_pow₀ hC))
            _ = C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card *
                  (d t + ENNReal.ofReal (Λ * (t - w))) := by
              rw [← mul_add, add_assoc, ← hsplit]
        · have hj := hjump1 s hsS hsJ w haw hws hnotbetween
          have hfilt : J.filter (fun r => s < r ∧ r ≤ t) ⊆
              J.filter (fun r => w < r ∧ r ≤ t) := by
            intro r hr
            obtain ⟨hrJ, hsr, hrt⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨hrJ, hws.trans hsr, hrt⟩
          have hpow : C ^ (J.filter (fun r => s < r ∧ r ≤ t)).card ≤
              C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card :=
            pow_le_pow_right₀ hC (Finset.card_le_card hfilt)
          calc d w ≤ d s + ENNReal.ofReal (Λ * (s - w)) := hj
            _ ≤ C ^ (J.filter (fun r => s < r ∧ r ≤ t)).card *
                  (d t + ENNReal.ofReal (Λ * (t - s))) +
                  ENNReal.ofReal (Λ * (s - w)) := add_le_add hIH le_rfl
            _ ≤ C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card *
                  (d t + ENNReal.ofReal (Λ * (t - s))) +
                  C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card *
                    ENNReal.ofReal (Λ * (s - w)) :=
              add_le_add (mul_le_mul_left hpow _)
                (le_mul_of_one_le_left zero_le (one_le_pow₀ hC))
            _ = C ^ (J.filter (fun r => w < r ∧ r ≤ t)).card *
                  (d t + ENNReal.ofReal (Λ * (t - w))) := by
              rw [← mul_add, add_assoc, ← hsplit]
  intro v hav hvt
  have hk : (J.filter (fun s => v < s ∧ s ≤ t)).card ≤ n :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
  exact (key _ v hav hvt rfl).trans (mul_le_mul_left (pow_le_pow_right₀ hC hk) _)

end DifferentialGeometry.Analysis.ODE

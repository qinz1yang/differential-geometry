module

public import DifferentialGeometry.Analysis.Calculus.Manifold.AbsolutelyContinuous
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology
open scoped BigOperators Interval

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem exists_absolutelyContinuousOnInterval_piecewise_of_le
    {L : ℝ → (ℝ → M) → ℝ} {α β : ℝ → M} {a b c : ℝ}
    (hL : ∀ t, ∀ f g : ℝ → M, f =ᶠ[𝓝 t] g → L t f = L t g)
    (hab : a ≤ b) (hbc : b ≤ c)
    (hα : absolutelyContinuousOnInterval I α a b)
    (hβ : absolutelyContinuousOnInterval I β b c)
    (hintα : IntervalIntegrable (fun t => L t α) volume a b)
    (hintβ : IntervalIntegrable (fun t => L t β) volume b c)
    (hnode : α b = β b) :
    ∃ γ : ℝ → M,
      γ = piecewise (Iic b) α β ∧
      absolutelyContinuousOnInterval I γ a c ∧
      IntervalIntegrable (fun t => L t γ) volume a c ∧
      EqOn γ α (Icc a b) ∧ EqOn γ β (Icc b c) ∧
      (∫ t in a..c, L t γ) = (∫ t in a..b, L t α) + ∫ t in b..c, L t β := by
  classical
  let γ : ℝ → M := piecewise (Iic b) α β
  have hγAC : absolutelyContinuousOnInterval I γ a c :=
    absolutelyContinuousOnInterval_piecewise_Iic hα hβ hab hbc hnode
  have hleft (t : ℝ) (ht : t ∈ Icc a b) : γ t = α t :=
    piecewise_eq_of_mem (Iic b) α β ht.2
  have hright (t : ℝ) (ht : t ∈ Icc b c) : γ t = β t := by
    by_cases htb : t = b
    · subst t
      exact (piecewise_eq_of_mem (Iic b) α β (mem_Iic.mpr le_rfl)).trans hnode
    · exact piecewise_eq_of_notMem (Iic b) α β
        (not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm htb)))
  have hlagLeft : EqOn (fun t => L t γ) (fun t => L t α) (uIoo a b) := by
    intro t ht
    rw [uIoo_of_le hab] at ht
    exact hL t γ α (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hleft s (Ioo_subset_Icc_self hs))
  have hlagRight : EqOn (fun t => L t γ) (fun t => L t β) (uIoo b c) := by
    intro t ht
    rw [uIoo_of_le hbc] at ht
    exact hL t γ β (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hright s (Ioo_subset_Icc_self hs))
  have hintγab : IntervalIntegrable (fun t => L t γ) volume a b :=
    hintα.congr_uIoo hlagLeft.symm
  have hintγbc : IntervalIntegrable (fun t => L t γ) volume b c :=
    hintβ.congr_uIoo hlagRight.symm
  have hintγ : IntervalIntegrable (fun t => L t γ) volume a c := hintγab.trans hintγbc
  have habEq : (∫ t in a..b, L t γ) = ∫ t in a..b, L t α :=
    intervalIntegral.integral_congr_uIoo hlagLeft
  have hbcEq : (∫ t in b..c, L t γ) = ∫ t in b..c, L t β :=
    intervalIntegral.integral_congr_uIoo hlagRight
  refine ⟨γ, rfl, hγAC, hintγ, fun t ht => hleft t ht, fun t ht => hright t ht, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hintγab hintγbc, habEq, hbcEq]

omit [FiniteDimensional ℝ E] in
theorem exists_absolutelyContinuousOnInterval_piecewise_of_monotone
    {n : ℕ} {a : Fin (n + 1) → ℝ} (ha : Monotone a)
    (L : ℝ → (ℝ → M) → ℝ)
    (hL : ∀ t, ∀ f g : ℝ → M, f =ᶠ[𝓝 t] g → L t f = L t g)
    (c : M) (γs : Fin n → ℝ → M)
    (hγ : ∀ i : Fin n, absolutelyContinuousOnInterval I (γs i) (a i.castSucc) (a i.succ))
    (hjoin : ∀ i j : Fin n, j.val = i.val + 1 →
      γs i (a i.succ) = γs j (a j.castSucc))
    (hint : ∀ i : Fin n,
      IntervalIntegrable (fun t => L t (γs i)) volume (a i.castSucc) (a i.succ)) :
    ∃ γ : ℝ → M,
      absolutelyContinuousOnInterval I γ (a 0) (a (Fin.last n)) ∧
      IntervalIntegrable (fun t => L t γ) volume (a 0) (a (Fin.last n)) ∧
      (∀ i : Fin n, EqOn γ (γs i) (Icc (a i.castSucc) (a i.succ))) ∧
      (∫ t in a 0..a (Fin.last n), L t γ) =
        ∑ i : Fin n, ∫ t in a i.castSucc..a i.succ, L t (γs i) := by
  classical
  have aux : ∀ n : ℕ, ∀ (a : Fin (n + 1) → ℝ), Monotone a →
      ∀ (L : ℝ → (ℝ → M) → ℝ),
      (∀ t, ∀ f g : ℝ → M, f =ᶠ[𝓝 t] g → L t f = L t g) →
      ∀ (c : M) (γs : Fin n → ℝ → M),
      (∀ i : Fin n, absolutelyContinuousOnInterval I (γs i) (a i.castSucc) (a i.succ)) →
      (∀ i j : Fin n, j.val = i.val + 1 → γs i (a i.succ) = γs j (a j.castSucc)) →
      (∀ i : Fin n, IntervalIntegrable (fun t => L t (γs i)) volume (a i.castSucc) (a i.succ)) →
      ∃ γ : ℝ → M,
        absolutelyContinuousOnInterval I γ (a 0) (a (Fin.last n)) ∧
        IntervalIntegrable (fun t => L t γ) volume (a 0) (a (Fin.last n)) ∧
        (∀ i : Fin n, EqOn γ (γs i) (Icc (a i.castSucc) (a i.succ))) ∧
        (∫ t in a 0..a (Fin.last n), L t γ) =
          ∑ i : Fin n, ∫ t in a i.castSucc..a i.succ, L t (γs i) := by
    intro n
    induction n with
    | zero =>
        intro a ha L hL c γs hγ hjoin hint
        let γ : ℝ → M := fun _ => c
        refine ⟨γ, ?_, ?_, ?_, ?_⟩
        · exact absolutelyContinuousOnInterval_of_contMDiffOn contMDiffOn_const
        · have hlast : a (Fin.last 0) = a 0 := congrArg a Fin.last_zero
          rw [hlast]
        · intro i
          exact i.elim0
        · simp only [γ, Fin.last_zero, intervalIntegral.integral_same, Finset.univ_eq_empty,
            Finset.sum_empty]
    | succ m ih =>
        intro a ha L hL c γs hγ hjoin hint
        cases m with
        | zero =>
            refine ⟨γs 0, hγ 0, hint 0, ?_, ?_⟩
            · intro i
              fin_cases i
              exact fun t ht => rfl
            · rw [Fin.sum_univ_one]
              rfl
        | succ k =>
            let a' : Fin (k + 2) → ℝ := Fin.init a
            let γs' : Fin (k + 1) → ℝ → M := Fin.init γs
            have ha' : Monotone a' := fun i j hij => ha (Fin.castSucc_le_castSucc_iff.mpr hij)
            have hγ' : ∀ i : Fin (k + 1),
                absolutelyContinuousOnInterval I (γs' i) (a' i.castSucc) (a' i.succ) := by
              intro i
              simpa only [a', γs', Fin.init, Fin.castSucc_succ] using hγ i.castSucc
            have hjoin' : ∀ i j : Fin (k + 1), j.val = i.val + 1 →
                γs' i (a' i.succ) = γs' j (a' j.castSucc) := by
              intro i j hij
              simpa only [a', γs', Fin.init, Fin.castSucc_succ] using
                hjoin i.castSucc j.castSucc (by simpa using hij)
            have hint' : ∀ i : Fin (k + 1),
                IntervalIntegrable (fun t => L t (γs' i)) volume (a' i.castSucc) (a' i.succ) := by
              intro i
              simpa only [a', γs', Fin.init, Fin.castSucc_succ] using hint i.castSucc
            obtain ⟨γ₀, hAC₀, hInt₀, hEq₀, hSum₀⟩ :=
              ih a' ha' L hL c γs' hγ' hjoin' hint'
            have hlastLe : a' (Fin.last (k + 1)) ≤ a (Fin.last (k + 2)) :=
              ha (Fin.le_last _)
            have hlastNode : γ₀ (a' (Fin.last (k + 1))) =
                γs (Fin.last (k + 1)) (a' (Fin.last (k + 1))) := by
              have hleft := hEq₀ (Fin.last k) (by
                apply right_mem_Icc.mpr
                exact ha' (Fin.castSucc_le_succ (i := Fin.last k)))
              have hjoinLast := hjoin (i := ⟨k, by omega⟩) (j := Fin.last (k + 1)) (by
                simp)
              have hidx1 : (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc :=
                Fin.ext rfl
              rw [hidx1] at hjoinLast
              have hleft' : γ₀ (a' (Fin.last (k + 1))) =
                  γs ((Fin.last k).castSucc) (a ((Fin.last k).castSucc.succ)) := by
                simpa only [a', γs', Fin.init, Fin.castSucc_succ, Fin.succ_castSucc, Fin.succ_last]
                  using hleft
              exact hleft'.trans hjoinLast
            obtain ⟨γ, _, hAC, hInt, hEqLeft, hEqRight, hSum⟩ :=
              exists_absolutelyContinuousOnInterval_piecewise_of_le
                (L := L) (hL := hL) (α := γ₀) (β := γs (Fin.last (k + 1)))
                (a := a' 0) (b := a' (Fin.last (k + 1))) (c := a (Fin.last (k + 2)))
                (ha' (Fin.zero_le _)) hlastLe hAC₀ (hγ (Fin.last (k + 1))) hInt₀
                (hint (Fin.last (k + 1))) hlastNode
            refine ⟨γ, hAC, hInt, ?_, ?_⟩
            · intro i
              by_cases hi : i.val < k + 1
              · let i' : Fin (k + 1) := ⟨i.val, hi⟩
                have hpiece := hEq₀ i'
                intro t ht
                have hle0 : a' 0 ≤ a i.castSucc := by
                  simpa only [a', Fin.init, Fin.castSucc_zero] using ha (Fin.zero_le i.castSucc)
                have hleLast : a i.succ ≤ a (Fin.last (k + 1)).castSucc := by
                  apply ha
                  change i.val + 1 ≤ k + 1
                  omega
                have ht0 : t ∈ Icc (a' 0) (a' (Fin.last (k + 1))) := by
                  exact ⟨hle0.trans ht.1, ht.2.trans hleLast⟩
                have htPiece : t ∈ Icc (a' i'.castSucc) (a' i'.succ) := by
                  convert ht using 1
                  congr 1
                exact (hEqLeft (x := t) ht0).trans (hpiece (x := t) htPiece)
              · have hiLast : i = Fin.last (k + 1) := by
                  apply Fin.ext
                  simp only [Fin.val_last]
                  omega
                subst i
                exact hEqRight
            · have hstart : a' 0 = a 0 := congrArg a (Fin.ext rfl)
              calc
                (∫ t in a 0..a (Fin.last (k + 2)), L t γ)
                    = (∫ t in a' 0..a' (Fin.last (k + 1)), L t γ₀) +
                        ∫ t in a' (Fin.last (k + 1))..a (Fin.last (k + 2)),
                          L t (γs (Fin.last (k + 1))) := by
                      rw [← hstart]
                      exact hSum
                _ = (∑ i : Fin (k + 1),
                        ∫ t in a' i.castSucc..a' i.succ, L t (γs' i)) +
                      ∫ t in a' (Fin.last (k + 1))..a (Fin.last (k + 2)),
                        L t (γs (Fin.last (k + 1))) := by
                      rw [hSum₀]
                _ = ∑ i : Fin (k + 2),
                      ∫ t in a i.castSucc..a i.succ, L t (γs i) := by
                      symm
                      conv_lhs => rw [Fin.sum_univ_castSucc]
                      congr 1
  exact aux n a ha L hL c γs hγ hjoin hint
end Manifold

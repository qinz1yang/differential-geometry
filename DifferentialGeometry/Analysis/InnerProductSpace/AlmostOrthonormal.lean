module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis

private lemma norm_sq_sum_smul_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (u : Fin n → V) (β : Fin n → ℝ) :
    ‖∑ i, β i • u i‖ ^ 2 = ∑ i, ∑ j, β i * β j * ⟪u i, u j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma abs_sum_offdiag_mul_le {n : ℕ} (hn : 1 ≤ n) (β : Fin n → ℝ)
    (x : Fin n → Fin n → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (hx : ∀ i j, i ≠ j → |x i j| ≤ η) :
    |(∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * x i j)| ≤
      η * (((n - 1 : ℕ) : ℝ)) * ∑ i, β i ^ 2 := by
  have hpair : ∀ i j : Fin n, |β i| * |β j| ≤ (β i ^ 2 + β j ^ 2) / 2 := by
    intro i j
    have h := sq_nonneg (|β i| - |β j|)
    rw [sub_sq, sq_abs, sq_abs] at h
    nlinarith
  have hmain :
      |(∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * x i j)| ≤
        ∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j| * η := by
    calc
      |(∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * x i j)|
          ≤ ∑ i, |(∑ j ∈ (Finset.univ.erase i), β i * β j * x i j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j ∈ (Finset.univ.erase i), |β i * β j * x i j| := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j| * |x i j| := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            rw [abs_mul, abs_mul]
      _ ≤ ∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j| * η := by
            apply Finset.sum_le_sum
            intro i _
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (hx i j (Ne.symm (Finset.mem_erase.mp hj).1))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hpair_sum :
      (∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j| * η) =
        η * (∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j|) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hpair_le :
      η * (∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j|) ≤
        η * (∑ i, ∑ j ∈ (Finset.univ.erase i), (β i ^ 2 + β j ^ 2) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hη
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hpair i j
  have hsum :
      (∑ i, ∑ j ∈ (Finset.univ.erase i), (β i ^ 2 + β j ^ 2) / 2) =
        (((n - 1 : ℕ) : ℝ)) * ∑ i, β i ^ 2 := by
    set S : ℝ := ∑ i, β i ^ 2 with hS
    have hinner : ∀ i : Fin n,
        (∑ j ∈ (Finset.univ.erase i), (β i ^ 2 + β j ^ 2) / 2) =
          (((n - 1 : ℕ) : ℝ) * β i ^ 2 + (S - β i ^ 2)) / 2 := by
      intro i
      rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
        Finset.sum_erase_eq_sub (Finset.mem_univ i),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, hS]
    calc
      (∑ i, ∑ j ∈ (Finset.univ.erase i), (β i ^ 2 + β j ^ 2) / 2)
          = ∑ i, (((n - 1 : ℕ) : ℝ) * β i ^ 2 + (S - β i ^ 2)) / 2 := by
            apply Finset.sum_congr rfl
            intro i _
            exact hinner i
      _ = (((n - 1 : ℕ) : ℝ)) * S := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp only [nsmul_eq_mul]
            have hA : (∑ x, (((n - 1 : ℕ) : ℝ)) * β x ^ 2) =
                (((n - 1 : ℕ) : ℝ)) * S := by
              rw [hS, Finset.mul_sum]
            have hC : (∑ x, β x ^ 2) = S := by rw [hS]
            rw [hA, hC]
            have hAn : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
              rw [Nat.cast_sub hn]
              norm_num
            rw [hAn]
            ring
  calc
    |(∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * x i j)|
        ≤ ∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j| * η := hmain
    _ = η * (∑ i, ∑ j ∈ (Finset.univ.erase i), |β i| * |β j|) := hpair_sum
    _ ≤ η * (∑ i, ∑ j ∈ (Finset.univ.erase i), (β i ^ 2 + β j ^ 2) / 2) := hpair_le
    _ = η * (((n - 1 : ℕ) : ℝ)) * ∑ i, β i ^ 2 := by
          rw [hsum]
          ring


theorem norm_sq_sum_smul_bounds_of_abs_inner_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} (hn : 2 ≤ n) (u : Fin n → V)
    (hu : ∀ i, ‖u i‖ = 1) {η : ℝ}
    (hoff : ∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ η) :
    (∀ β : Fin n → ℝ,
      (1 - ((n : ℝ) - 1) * η) * ∑ i, β i ^ 2 ≤ ‖∑ i, β i • u i‖ ^ 2 ∧
      ‖∑ i, β i • u i‖ ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * ∑ i, β i ^ 2) ∧
    (∀ v : V, ∑ i, ⟪u i, v⟫_ℝ ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * ‖v‖ ^ 2) := by
  have hη0 : 0 ≤ η := by
    have h := hoff (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (by simp)
    exact le_trans (abs_nonneg _) h
  have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hself : ∀ i, ⟪u i, u i⟫_ℝ = 1 := by
    intro i
    rw [real_inner_self_eq_norm_sq, hu i]
    norm_num
  have hcomb : ∀ β : Fin n → ℝ,
      (1 - ((n : ℝ) - 1) * η) * ∑ i, β i ^ 2 ≤ ‖∑ i, β i • u i‖ ^ 2 ∧
      ‖∑ i, β i • u i‖ ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * ∑ i, β i ^ 2 := by
    intro β
    set s : ℝ := ∑ i, β i ^ 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hdiag : ∑ i, β i * β i * ⟪u i, u i⟫_ℝ = s := by
      rw [hs]
      apply Finset.sum_congr rfl
      intro i _
      rw [hself i]
      ring
    have hsplit :
        (∑ i, ∑ j, β i * β j * ⟪u i, u j⟫_ℝ) =
          s + (∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * ⟪u i, u j⟫_ℝ) := by
      calc
        (∑ i, ∑ j, β i * β j * ⟪u i, u j⟫_ℝ)
            = ∑ i, (β i * β i * ⟪u i, u i⟫_ℝ +
                (∑ j ∈ (Finset.univ.erase i), β i * β j * ⟪u i, u j⟫_ℝ)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        _ = (∑ i, β i * β i * ⟪u i, u i⟫_ℝ) +
              (∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * ⟪u i, u j⟫_ℝ) := by
              rw [Finset.sum_add_distrib]
        _ = s + (∑ i, ∑ j ∈ (Finset.univ.erase i), β i * β j * ⟪u i, u j⟫_ℝ) := by
              rw [hdiag]
    have hoff_bound := abs_sum_offdiag_mul_le (n := n) (by omega) β
      (fun i j => ⟪u i, u j⟫_ℝ) hη0 hoff
    rw [hcast] at hoff_bound
    have hoff_upper := (abs_le.mp hoff_bound).2
    have hoff_lower := (abs_le.mp hoff_bound).1
    rw [norm_sq_sum_smul_eq u β, hsplit]
    constructor <;> nlinarith
  have hcoef : 0 ≤ 1 + ((n : ℝ) - 1) * η := by
    have hn1 : 0 ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    nlinarith [mul_nonneg hn1 hη0]
  have hupper_sum : ∀ v : V,
      ∑ i, ⟪u i, v⟫_ℝ ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * ‖v‖ ^ 2 := by
    intro v
    set c : Fin n → ℝ := fun i => ⟪u i, v⟫_ℝ with hc
    set S : ℝ := ∑ i, c i ^ 2 with hS
    set w : V := ∑ i, c i • u i with hw
    have hwv : ⟪w, v⟫_ℝ = S := by
      simp only [hw, hS, sum_inner, real_inner_smul_left, hc, sq]
    have hwn := (hcomb c).2
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hcs : S ≤ ‖w‖ * ‖v‖ := hwv ▸ real_inner_le_norm w v
    have h2 : S ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * S * ‖v‖ ^ 2 := by
      have : S ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hS0 hcs 2
      calc
        S ^ 2 ≤ ‖w‖ ^ 2 * ‖v‖ ^ 2 := this
        _ ≤ (1 + ((n : ℝ) - 1) * η) * S * ‖v‖ ^ 2 := by
              apply mul_le_mul_of_nonneg_right hwn (sq_nonneg _)
    rcases eq_or_lt_of_le hS0 with h0 | hpos
    · rw [← h0]
      exact mul_nonneg hcoef (sq_nonneg _)
    · have h3 : S * S ≤ S * ((1 + ((n : ℝ) - 1) * η) * ‖v‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h3 hpos
  exact ⟨hcomb, hupper_sum⟩

theorem norm_sq_sum_smul_le_of_abs_inner_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (hn : 2 ≤ n)
    (hdim : Module.finrank ℝ V = n) (u : Fin n → V) (hu : ∀ i, ‖u i‖ = 1) {η : ℝ}
    (hη : ((n : ℝ) - 1) * η < 1) (hoff : ∀ i j, i ≠ j → |⟪u i, u j⟫_ℝ| ≤ η) :
    (∀ β : Fin n → ℝ,
      (1 - ((n : ℝ) - 1) * η) * ∑ i, β i ^ 2 ≤ ‖∑ i, β i • u i‖ ^ 2 ∧
      ‖∑ i, β i • u i‖ ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * ∑ i, β i ^ 2) ∧
    (∀ v : V, ∑ i, ⟪u i, v⟫_ℝ ^ 2 ≤ (1 + ((n : ℝ) - 1) * η) * ‖v‖ ^ 2) ∧
    (∀ v : V, (1 - ((n : ℝ) - 1) * η) * ‖v‖ ^ 2 ≤ ∑ i, ⟪u i, v⟫_ℝ ^ 2) ∧
    (∀ v : V, ∃ β : Fin n → ℝ, ∑ i, β i • u i = v) ∧
    (∀ R : Fin n → ℝ, ∃ v : V,
      (∀ i, ⟪u i, v⟫_ℝ = R i) ∧
      (1 - ((n : ℝ) - 1) * η) * ‖v‖ ^ 2 ≤ ∑ i, R i ^ 2) := by
  classical
  classical
  have hbase := norm_sq_sum_smul_bounds_of_abs_inner_le hn u hu hoff
  have hcomb := hbase.1
  have hupper_sum := hbase.2
  let T : (Fin n → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ u
  have hT : ∀ β, T β = ∑ i, β i • u i := by
    intro β
    simp [T, Fintype.linearCombination_apply]
  have hinjT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    have hlow := (hcomb β).1
    rw [← hT β, hβ, norm_zero] at hlow
    have hsum0 : ∑ i, β i ^ 2 = 0 := by
      have hpos : 0 < 1 - ((n : ℝ) - 1) * η := by linarith
      have hnonneg : 0 ≤ ∑ i, β i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      nlinarith
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (β j))).mp hsum0 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  have hfrT : Module.finrank ℝ (Fin n → ℝ) = Module.finrank ℝ V := by
    rw [hdim, Module.finrank_fin_fun]
  have hsurjT : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfrT).mp hinjT
  have hcombo : ∀ v : V, ∃ β : Fin n → ℝ, ∑ i, β i • u i = v := by
    intro v
    obtain ⟨β, hβ⟩ := hsurjT v
    exact ⟨β, (hT β).symm.trans hβ⟩
  have hlower_sum : ∀ v : V,
      (1 - ((n : ℝ) - 1) * η) * ‖v‖ ^ 2 ≤ ∑ i, ⟪u i, v⟫_ℝ ^ 2 := by
    intro v
    obtain ⟨β, hβ⟩ := hcombo v
    set C : ℝ := ∑ i, ⟪u i, v⟫_ℝ ^ 2 with hC
    set Bs : ℝ := ∑ i, β i ^ 2 with hBs
    set N : ℝ := ‖v‖ ^ 2 with hN
    have hlow : (1 - ((n : ℝ) - 1) * η) * Bs ≤ N := by
      have := (hcomb β).1
      rwa [hβ] at this
    have hNeq : N = ∑ i, β i * ⟪u i, v⟫_ℝ := by
      rw [hN, ← real_inner_self_eq_norm_sq]
      conv_lhs => rw [← hβ]
      rw [sum_inner]
      simp only [real_inner_smul_left]
      congr 1
      funext i
      rw [← hβ]
    have hcs : (∑ i, β i * ⟪u i, v⟫_ℝ) ^ 2 ≤ Bs * C := by
      simpa only [hBs, hC] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β (fun i => ⟪u i, v⟫_ℝ)
    have hpos : 0 < 1 - ((n : ℝ) - 1) * η := by linarith
    have hBs0 : 0 ≤ Bs := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hC0 : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hN0 : 0 ≤ N := sq_nonneg _
    rw [← hNeq] at hcs
    have h1 : (1 - ((n : ℝ) - 1) * η) * N ^ 2 ≤ N * C := by
      have : (1 - ((n : ℝ) - 1) * η) * (Bs * C) ≤ N * C :=
        mul_le_mul_of_nonneg_right hlow hC0 |>.trans_eq' (by ring)
      nlinarith
    rcases eq_or_lt_of_le hN0 with h0 | hNpos
    · rw [← h0]
      nlinarith
    · have : N * ((1 - ((n : ℝ) - 1) * η) * N) ≤ N * C := by nlinarith
      exact le_of_mul_le_mul_left this hNpos
  have hinner : ∀ R : Fin n → ℝ, ∃ v : V,
      (∀ i, ⟪u i, v⟫_ℝ = R i) ∧
      (1 - ((n : ℝ) - 1) * η) * ‖v‖ ^ 2 ≤ ∑ i, R i ^ 2 := by
    intro R
    let L : V →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun v i => ⟪u i, v⟫_ℝ
        map_add' := fun v w => by
          funext i
          simp [inner_add_right]
        map_smul' := fun c v => by
          funext i
          simp [real_inner_smul_right] }
    have hinjL : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have h := hlower_sum v
      have h0 : ∀ i, ⟪u i, v⟫_ℝ = 0 := fun i => congrFun hv i
      simp only [h0, sq, mul_zero, Finset.sum_const_zero] at h
      have hpos : 0 < 1 - ((n : ℝ) - 1) * η := by linarith
      have hsq : ‖v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hfrL : Module.finrank ℝ V = Module.finrank ℝ (Fin n → ℝ) := by
      rw [hdim, Module.finrank_fin_fun]
    obtain ⟨v, hv⟩ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfrL).mp hinjL R
    have hvj : ∀ i, ⟪u i, v⟫_ℝ = R i := fun i => congrFun hv i
    refine ⟨v, hvj, ?_⟩
    have h := hlower_sum v
    simpa only [hvj] using h
  exact ⟨hcomb, hupper_sum, hlower_sum, hcombo, hinner⟩

end DifferentialGeometry.Analysis

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import DifferentialGeometry.Analysis.Calculus.Inverse.RingBounds
import DifferentialGeometry.Analysis.Calculus.Inverse.FiniteFamilyBounds
import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.ProductDifferenceBounds

noncomputable section

open Set
open scoped Matrix Matrix.Norms.Operator BigOperators ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

private lemma exists_uniform_iteratedFDerivWithin_bound
    {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {f : P → R} {O : Set P} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {K : Set P} (hK : IsCompact K) (hKsub : K ⊆ O)
    (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ m ≤ N,
      ‖iteratedFDerivWithin ℝ m f O x‖ ≤ B := by
  classical
  have hper : ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m f O x‖ ≤ B := by
    intro m
    have hcont : ContinuousOn (fun x => iteratedFDerivWithin ℝ m f O x) O :=
      hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) hO.uniqueDiffOn
    have hcontK : ContinuousOn (fun x => ‖iteratedFDerivWithin ℝ m f O x‖) K :=
      (hcont.mono hKsub).norm
    by_cases hKe : K = ∅
    · exact ⟨0, le_refl 0, fun x hx => absurd (hKe ▸ hx) (Set.notMem_empty _)⟩
    obtain ⟨C, hC⟩ := hK.bddAbove_image hcontK
    exact ⟨max C 0, le_max_right _ _, fun x hx =>
      (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB_nn hB using hper
  refine ⟨∑ m ∈ Finset.range (N + 1), B m,
    Finset.sum_nonneg fun m _ => hB_nn m, ?_⟩
  intro x hx m hm
  exact (hB m x hx).trans (Finset.single_le_sum (f := B)
    (fun i _ => hB_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

private theorem exists_ring_inverse_sub_jets_bound
    {P R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    {O K : Set P} {A B : P → R}
    (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hK : IsCompact K) (hKsub : K ⊆ O)
    (hunit : ∀ x ∈ K, IsUnit (A x) ∧ IsUnit (B x)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ N
        (fun y => Ring.inverse (A y) - Ring.inverse (B y)) O x‖ ≤
      C * (∑ m ∈ Finset.range (N + 1),
        ‖iteratedFDerivWithin ℝ m (A - B) O x‖) := by
  classical
  by_cases hKne : K.Nonempty
  · have hcontA : ContinuousOn (fun x => ‖Ring.inverse (A x)‖) K := by
      intro x hx
      have hxO : x ∈ O := hKsub hx
      have hAcont : ContinuousWithinAt A K x :=
        (hA.continuousOn.mono hKsub) x hx
      have hu : IsUnit (A x) := (hunit x hx).1
      have hcomp : ContinuousWithinAt
          (fun y => Ring.inverse (A y)) K x :=
        (NormedRing.inverse_continuousAt hu.unit).comp_continuousWithinAt_of_eq
          hAcont hu.unit_spec
      exact continuous_norm.continuousAt.comp_continuousWithinAt hcomp
    have hcontB : ContinuousOn (fun x => ‖Ring.inverse (B x)‖) K := by
      intro x hx
      have hxO : x ∈ O := hKsub hx
      have hBcont : ContinuousWithinAt B K x :=
        (hB.continuousOn.mono hKsub) x hx
      have hu : IsUnit (B x) := (hunit x hx).2
      have hcomp : ContinuousWithinAt
          (fun y => Ring.inverse (B y)) K x :=
        (NormedRing.inverse_continuousAt hu.unit).comp_continuousWithinAt_of_eq
          hBcont hu.unit_spec
      exact continuous_norm.continuousAt.comp_continuousWithinAt hcomp
    obtain ⟨CA, hCA⟩ := hK.bddAbove_image hcontA
    obtain ⟨CB, hCB⟩ := hK.bddAbove_image hcontB
    let Λ : ℝ := max (max CA CB) 0 + 1
    have hΛ_pos : 0 < Λ := by
      dsimp only [Λ]
      positivity
    have hΛA : ∀ x ∈ K, ‖Ring.inverse (A x)‖ ≤ Λ := by
      intro x hx
      have hle : ‖Ring.inverse (A x)‖ ≤ CA := hCA ⟨x, hx, rfl⟩
      have hCAle : CA ≤ Λ := by
        dsimp only [Λ]
        linarith [le_max_left (max CA CB) 0, le_max_left CA CB]
      exact hle.trans hCAle
    have hΛB : ∀ x ∈ K, ‖Ring.inverse (B x)‖ ≤ Λ := by
      intro x hx
      have hle : ‖Ring.inverse (B x)‖ ≤ CB := hCB ⟨x, hx, rfl⟩
      have hCBle : CB ≤ Λ := by
        dsimp only [Λ]
        linarith [le_max_left (max CA CB) 0, le_max_right CA CB]
      exact hle.trans hCBle
    obtain ⟨BA, hBA_nn, hBA⟩ :=
      exists_uniform_iteratedFDerivWithin_bound hO hA hK hKsub N
    obtain ⟨BB, hBB_nn, hBB⟩ :=
      exists_uniform_iteratedFDerivWithin_bound hO hB hK hKsub N
    let MA : ℝ := (N + 1 : ℝ) * BA + Λ + 1
    let MB : ℝ := (N + 1 : ℝ) * BB + Λ + 1
    have hMA_pos : 0 < MA := by
      dsimp only [MA]
      positivity
    have hMB_pos : 0 < MB := by
      dsimp only [MB]
      positivity
    let UA : Set P := O ∩ A ⁻¹' {y | IsUnit y}
    let UB : Set P := O ∩ B ⁻¹' {y | IsUnit y}
    have hUA_open : IsOpen UA :=
      hA.continuousOn.isOpen_inter_preimage hO Units.isOpen
    have hUB_open : IsOpen UB :=
      hB.continuousOn.isOpen_inter_preimage hO Units.isOpen
    have hFA_cont : ContinuousOn
        (fun x => ∑ i ∈ Finset.range (N + 1),
          ‖iteratedFDerivWithin ℝ i A O x‖) UA := by
      refine continuousOn_finsetSum (Finset.range (N + 1)) (fun i _ => ?_)
      exact ((hA.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast le_top) hO.uniqueDiffOn).mono inter_subset_left).norm
    have hFB_cont : ContinuousOn
        (fun x => ∑ i ∈ Finset.range (N + 1),
          ‖iteratedFDerivWithin ℝ i B O x‖) UB := by
      refine continuousOn_finsetSum (Finset.range (N + 1)) (fun i _ => ?_)
      exact ((hB.continuousOn_iteratedFDerivWithin
        (by exact_mod_cast le_top) hO.uniqueDiffOn).mono inter_subset_left).norm
    have hInvA_cont : ContinuousOn (fun x => ‖Ring.inverse (A x)‖) UA := by
      refine (continuous_norm.comp_continuousOn ?_)
      intro x hx
      have hAcontUA : ContinuousWithinAt A UA x :=
        (hA.continuousOn.mono inter_subset_left) x hx
      exact (NormedRing.inverse_continuousAt hx.2.unit).comp_continuousWithinAt_of_eq
        hAcontUA hx.2.unit_spec
    have hInvB_cont : ContinuousOn (fun x => ‖Ring.inverse (B x)‖) UB := by
      refine (continuous_norm.comp_continuousOn ?_)
      intro x hx
      have hBcontUB : ContinuousWithinAt B UB x :=
        (hB.continuousOn.mono inter_subset_left) x hx
      exact (NormedRing.inverse_continuousAt hx.2.unit).comp_continuousWithinAt_of_eq
        hBcontUB hx.2.unit_spec
    let GA : P → ℝ := fun x =>
      (∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i A O x‖) +
        ‖Ring.inverse (A x)‖
    let GB : P → ℝ := fun x =>
      (∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i B O x‖) +
        ‖Ring.inverse (B x)‖
    have hGA_cont : ContinuousOn GA UA := hFA_cont.add hInvA_cont
    have hGB_cont : ContinuousOn GB UB := hFB_cont.add hInvB_cont
    let VA : Set P := UA ∩ GA ⁻¹' Set.Iio MA
    let VB : Set P := UB ∩ GB ⁻¹' Set.Iio MB
    have hVA_open : IsOpen VA :=
      hGA_cont.isOpen_inter_preimage hUA_open isOpen_Iio
    have hVB_open : IsOpen VB :=
      hGB_cont.isOpen_inter_preimage hUB_open isOpen_Iio
    let U : Set P := VA ∩ VB
    have hU_open : IsOpen U := hVA_open.inter hVB_open
    have hKsubU : K ⊆ U := by
      intro x hx
      have hxO : x ∈ O := hKsub hx
      have hxA : IsUnit (A x) := (hunit x hx).1
      have hxB : IsUnit (B x) := (hunit x hx).2
      have hGA_le : GA x ≤ (N + 1 : ℝ) * BA + Λ := by
        dsimp only [GA]
        refine add_le_add ?_ (hΛA x hx)
        calc
          (∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i A O x‖) ≤
              ∑ _i ∈ Finset.range (N + 1), BA := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact hBA x hx i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          _ = (N + 1 : ℝ) * BA := by
            simp
      have hGB_le : GB x ≤ (N + 1 : ℝ) * BB + Λ := by
        dsimp only [GB]
        refine add_le_add ?_ (hΛB x hx)
        calc
          (∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i B O x‖) ≤
              ∑ _i ∈ Finset.range (N + 1), BB := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact hBB x hx i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          _ = (N + 1 : ℝ) * BB := by
            simp
      have hltA : GA x < MA := by
        dsimp only [MA]
        linarith
      have hltB : GB x < MB := by
        dsimp only [MB]
        linarith
      exact ⟨⟨⟨hxO, hxA⟩, hltA⟩, ⟨⟨hxO, hxB⟩, hltB⟩⟩
    let M : ℝ := max MA MB
    have hM_pos : 0 < M := lt_of_lt_of_le hMA_pos (le_max_left _ _)
    have hInvAU : ∀ x ∈ U, ‖Ring.inverse (A x)‖ ≤ M := by
      intro x hx
      have hGA_nonneg : 0 ≤
          ∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i A O x‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hle : ‖Ring.inverse (A x)‖ ≤ GA x := by
        dsimp only [GA]
        exact le_add_of_nonneg_left hGA_nonneg
      exact hle.trans ((le_of_lt hx.1.2).trans (le_max_left _ _))
    have hInvBU : ∀ x ∈ U, ‖Ring.inverse (B x)‖ ≤ M := by
      intro x hx
      have hGB_nonneg : 0 ≤
          ∑ i ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ i B O x‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hle : ‖Ring.inverse (B x)‖ ≤ GB x := by
        dsimp only [GB]
        exact le_add_of_nonneg_left hGB_nonneg
      exact hle.trans ((le_of_lt hx.2.2).trans (le_max_right _ _))
    have hDerivAU : ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ U,
        ‖iteratedFDeriv ℝ i A x‖ ≤ M := by
      intro i hi hiN x hx
      have hxO : x ∈ O := hx.1.1.1
      rw [← iteratedFDerivWithin_of_isOpen i hO hxO]
      have hmem : i ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hiN)
      have hsingle : ‖iteratedFDerivWithin ℝ i A O x‖ ≤
          ∑ j ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ j A O x‖ :=
        Finset.single_le_sum
          (f := fun j => ‖iteratedFDerivWithin ℝ j A O x‖)
          (fun j _ => norm_nonneg _) hmem
      have hGA_nonneg_inv : 0 ≤ ‖Ring.inverse (A x)‖ := norm_nonneg _
      refine hsingle.trans ?_
      have hleGA : (∑ j ∈ Finset.range (N + 1),
          ‖iteratedFDerivWithin ℝ j A O x‖) ≤ GA x := by
        dsimp only [GA]
        exact le_add_of_nonneg_right hGA_nonneg_inv
      exact hleGA.trans ((le_of_lt hx.1.2).trans (le_max_left _ _))
    have hDerivBU : ∀ i, 1 ≤ i → i ≤ N → ∀ x ∈ U,
        ‖iteratedFDeriv ℝ i B x‖ ≤ M := by
      intro i hi hiN x hx
      have hxO : x ∈ O := hx.2.1.1
      rw [← iteratedFDerivWithin_of_isOpen i hO hxO]
      have hmem : i ∈ Finset.range (N + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hiN)
      have hsingle : ‖iteratedFDerivWithin ℝ i B O x‖ ≤
          ∑ j ∈ Finset.range (N + 1), ‖iteratedFDerivWithin ℝ j B O x‖ :=
        Finset.single_le_sum
          (f := fun j => ‖iteratedFDerivWithin ℝ j B O x‖)
          (fun j _ => norm_nonneg _) hmem
      have hGB_nonneg_inv : 0 ≤ ‖Ring.inverse (B x)‖ := norm_nonneg _
      refine hsingle.trans ?_
      have hleGB : (∑ j ∈ Finset.range (N + 1),
          ‖iteratedFDerivWithin ℝ j B O x‖) ≤ GB x := by
        dsimp only [GB]
        exact le_add_of_nonneg_right hGB_nonneg_inv
      exact hleGB.trans ((le_of_lt hx.2.2).trans (le_max_right _ _))
    obtain ⟨CAinv, hCAinv_pos, hCAinv_reg, hCAinv⟩ :=
      exists_uniform_iteratedFDeriv_ringInverse_bound
        (𝕜 := ℝ) (R := R) N M (fun _ : Unit => A) U hU_open
        (fun _ => (hA.mono (fun x hx => hx.1.1.1)).of_le (by exact_mod_cast le_top))
        (fun _ x hx => hx.1.1.2) (fun _ x hx => hInvAU x hx)
        (fun n _ _ => ⟨M, fun _ x hx => hDerivAU n ‹_› ‹_› x hx⟩)
    obtain ⟨CBinv, hCBinv_pos, hCBinv_reg, hCBinv⟩ :=
      exists_uniform_iteratedFDeriv_ringInverse_bound
        (𝕜 := ℝ) (R := R) N M (fun _ : Unit => B) U hU_open
        (fun _ => (hB.mono (fun x hx => hx.2.1.1)).of_le (by exact_mod_cast le_top))
        (fun _ x hx => hx.2.1.2) (fun _ x hx => hInvBU x hx)
        (fun n _ _ => ⟨M, fun _ x hx => hDerivBU n ‹_› ‹_› x hx⟩)
    let Cinv : ℝ := max CAinv CBinv
    have hCinv_pos : 0 < Cinv := lt_of_lt_of_le hCAinv_pos (le_max_left _ _)
    have hInvJetA : ∀ n ≤ N, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ n (fun y => Ring.inverse (A y)) U x‖ ≤ Cinv := by
      intro n hn x hx
      rw [iteratedFDerivWithin_of_isOpen n hU_open (hKsubU hx)]
      exact (hCAinv () n hn x (hKsubU hx)).trans (le_max_left _ _)
    have hInvJetB : ∀ n ≤ N, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ n (fun y => Ring.inverse (B y)) U x‖ ≤ Cinv := by
      intro n hn x hx
      rw [iteratedFDerivWithin_of_isOpen n hU_open (hKsubU hx)]
      exact (hCBinv () n hn x (hKsubU hx)).trans (le_max_right _ _)
    have hAinv_cd : ContDiffOn ℝ ∞ (fun y => Ring.inverse (A y)) U :=
      (DifferentialGeometry.Analysis.contDiffOn_ringInverse (𝕜 := ℝ) (R := R) ∞).comp
        (hA.mono (fun x hx => hx.1.1.1)) (fun x hx => hx.1.1.2)
    have hBinv_cd : ContDiffOn ℝ ∞ (fun y => Ring.inverse (B y)) U :=
      (DifferentialGeometry.Analysis.contDiffOn_ringInverse (𝕜 := ℝ) (R := R) ∞).comp
        (hB.mono (fun x hx => hx.2.1.1)) (fun x hx => hx.2.1.2)
    have hD_cd : ContDiffOn ℝ ∞ (fun y => B y - A y) U :=
      (hB.mono (fun x hx => hx.2.1.1)).sub (hA.mono (fun x hx => hx.1.1.1))
    let S : P → ℝ := fun x => ∑ m ∈ Finset.range (N + 1),
      ‖iteratedFDerivWithin ℝ m (fun y => A y - B y) O x‖
    have hS_nonneg : ∀ x, 0 ≤ S x := by
      intro x
      dsimp only [S]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hD_bound : ∀ x ∈ K, ∀ m ≤ N,
        ‖iteratedFDerivWithin ℝ m (fun y => B y - A y) U x‖ ≤ S x := by
      intro x hx m hm
      have hxO : x ∈ O := hKsub hx
      have hneg : (fun y => B y - A y) = -(fun y => A y - B y) := by
        funext y
        change B y - A y = -(A y - B y)
        abel
      rw [iteratedFDerivWithin_of_isOpen m hU_open (hKsubU hx),
        ← iteratedFDerivWithin_of_isOpen m hO hxO, hneg,
        iteratedFDerivWithin_neg_apply hO.uniqueDiffOn hxO, norm_neg]
      dsimp only [S]
      exact Finset.single_le_sum
        (f := fun j => ‖iteratedFDerivWithin ℝ j (fun y => A y - B y) O x‖)
        (fun j _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    let Pfun : P → R := fun y => Ring.inverse (A y) * (B y - A y)
    have hP_cd : ContDiffOn ℝ ∞ Pfun U := hAinv_cd.mul hD_cd
    have hP_bound : ∀ k ≤ N, ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ k Pfun U x‖ ≤ 2 ^ N * Cinv * S x := by
      intro k hk x hx
      have hbil := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
        (𝕜 := ℝ) (B := ContinuousLinearMap.mul ℝ R) hAinv_cd hD_cd
        hU_open.uniqueDiffOn (hKsubU hx) (N := ∞) (n := k) (by exact_mod_cast le_top)
      have hmul : ‖ContinuousLinearMap.mul ℝ R‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_mul_le ℝ R
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => Ring.inverse (A y)) U x‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fun y => B y - A y) U x‖ :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hbil' : ‖iteratedFDerivWithin ℝ k Pfun U x‖ ≤
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => Ring.inverse (A y)) U x‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun y => B y - A y) U x‖ := by
        refine (hbil.trans ?_)
        calc
          ‖ContinuousLinearMap.mul ℝ R‖ * _ ≤ 1 * _ :=
            mul_le_mul_of_nonneg_right hmul hsum_nn
          _ = _ := one_mul _
      have hterm : ∀ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => Ring.inverse (A y)) U x‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun y => B y - A y) U x‖ ≤
            (k.choose i : ℝ) * (Cinv * S x) := by
        intro i hi
        have hik : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk
        have hnik : k - i ≤ N := (Nat.sub_le k i).trans hk
        have hAbound : ‖iteratedFDerivWithin ℝ i (fun y => Ring.inverse (A y)) U x‖ ≤ Cinv :=
          hInvJetA i hik x hx
        have hDbd : ‖iteratedFDerivWithin ℝ (k - i) (fun y => B y - A y) U x‖ ≤ S x :=
          hD_bound x hx (k - i) hnik
        have hchoose : 0 ≤ (k.choose i : ℝ) := by positivity
        calc
          (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => Ring.inverse (A y)) U x‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fun y => B y - A y) U x‖
              ≤ ((k.choose i : ℝ) * Cinv) * S x :=
            mul_le_mul (mul_le_mul_of_nonneg_left hAbound hchoose) hDbd
              (norm_nonneg _) (by positivity)
          _ = (k.choose i : ℝ) * (Cinv * S x) := by ring
      refine (hbil'.trans (Finset.sum_le_sum hterm)).trans ?_
      rw [← Finset.sum_mul]
      have hsum_choose : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        simp
      rw [hsum_choose]
      have hSx : 0 ≤ S x := hS_nonneg x
      have hpow : (2 : ℝ) ^ k ≤ 2 ^ N :=
        pow_le_pow_right₀ (by norm_num) hk
      have hCnonneg : 0 ≤ Cinv := hCinv_pos.le
      calc
        (2 : ℝ) ^ k * (Cinv * S x) ≤ 2 ^ N * (Cinv * S x) :=
          mul_le_mul_of_nonneg_right hpow (mul_nonneg hCnonneg hSx)
        _ = 2 ^ N * Cinv * S x := by ring
    have hQ_cd : ContDiffOn ℝ ∞ (fun y => Pfun y * Ring.inverse (B y)) U :=
      hP_cd.mul hBinv_cd
    have hQ_bound : ∀ x ∈ K,
        ‖iteratedFDerivWithin ℝ N (fun y => Pfun y * Ring.inverse (B y)) U x‖ ≤
          4 ^ N * Cinv ^ 2 * S x := by
      intro x hx
      have hbil := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear
        (𝕜 := ℝ) (B := ContinuousLinearMap.mul ℝ R) hP_cd hBinv_cd
        hU_open.uniqueDiffOn (hKsubU hx) (N := ∞) (n := N) (by exact_mod_cast le_top)
      have hmul : ‖ContinuousLinearMap.mul ℝ R‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_mul_le ℝ R
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i Pfun U x‖ *
            ‖iteratedFDerivWithin ℝ (N - i) (fun y => Ring.inverse (B y)) U x‖ :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hbil' : ‖iteratedFDerivWithin ℝ N
          (fun y => Pfun y * Ring.inverse (B y)) U x‖ ≤
          ∑ i ∈ Finset.range (N + 1),
            (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i Pfun U x‖ *
              ‖iteratedFDerivWithin ℝ (N - i) (fun y => Ring.inverse (B y)) U x‖ := by
        refine (hbil.trans ?_)
        calc
          ‖ContinuousLinearMap.mul ℝ R‖ * _ ≤ 1 * _ :=
            mul_le_mul_of_nonneg_right hmul hsum_nn
          _ = _ := one_mul _
      have hterm : ∀ i ∈ Finset.range (N + 1),
          (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i Pfun U x‖ *
              ‖iteratedFDerivWithin ℝ (N - i) (fun y => Ring.inverse (B y)) U x‖ ≤
            (N.choose i : ℝ) * ((2 ^ N * Cinv * S x) * Cinv) := by
        intro i hi
        have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hNi : N - i ≤ N := Nat.sub_le N i
        have hPbd := hP_bound i hiN x hx
        have hBbd := hInvJetB (N - i) hNi x hx
        have hchoose : 0 ≤ (N.choose i : ℝ) := by positivity
        calc
          (N.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i Pfun U x‖ *
              ‖iteratedFDerivWithin ℝ (N - i) (fun y => Ring.inverse (B y)) U x‖
              ≤ ((N.choose i : ℝ) * (2 ^ N * Cinv * S x)) * Cinv :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPbd hchoose) hBbd
              (norm_nonneg _) (by positivity)
          _ = (N.choose i : ℝ) * ((2 ^ N * Cinv * S x) * Cinv) := by ring
      refine (hbil'.trans (Finset.sum_le_sum hterm)).trans ?_
      rw [← Finset.sum_mul]
      have hsum_choose : (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)) = 2 ^ N := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        simp
      rw [hsum_choose]
      have hpow4 : (2 : ℝ) ^ (N * 2) = 4 ^ N := by
        rw [mul_comm N 2, pow_mul]
        norm_num
      rw [show (2 : ℝ) ^ N * ((2 ^ N * Cinv * S x) * Cinv) =
          Cinv ^ 2 * S x * 2 ^ (N * 2) by ring, hpow4]
      have hcomm : Cinv ^ 2 * S x * 4 ^ N = 4 ^ N * Cinv ^ 2 * S x := by ring
      rw [hcomm]
    refine ⟨4 ^ N * Cinv ^ 2 + 1, by positivity, ?_⟩
    intro x hx
    have hEq : EqOn
        (fun y => Ring.inverse (A y) - Ring.inverse (B y))
        (fun y => Pfun y * Ring.inverse (B y)) U := by
      intro y hy
      have hAB : IsUnit (A y) ↔ IsUnit (B y) :=
        ⟨fun _ => hy.2.1.2, fun _ => hy.1.1.2⟩
      dsimp only [Pfun]
      rw [Ring.inverse_sub_inverse hAB]
    have hxO : x ∈ O := hKsub hx
    rw [iteratedFDerivWithin_of_isOpen N hO hxO,
      ← iteratedFDerivWithin_of_isOpen N hU_open (hKsubU hx),
      iteratedFDerivWithin_congr hEq (hKsubU hx) N]
    refine (hQ_bound x hx).trans ?_
    have hSx : 0 ≤ S x := hS_nonneg x
    exact mul_le_mul_of_nonneg_right (by linarith) hSx
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact absurd ⟨x, hx⟩ hKne

theorem exists_iteratedFDeriv_inv_lipschitz_on_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {O K : Set E} {A B : E → Matrix (Fin n) (Fin n) ℝ}
    (hO : IsOpen O) (hA : ContDiffOn ℝ ∞ A O) (hB : ContDiffOn ℝ ∞ B O)
    (hK : IsCompact K) (hKsub : K ⊆ O)
    (hunit : ∀ x ∈ K, IsUnit (A x) ∧ IsUnit (B x)) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ N
        (fun y => (A y)⁻¹ - (B y)⁻¹) O x‖ ≤
      C * (∑ m ∈ Finset.range (N + 1),
        ‖iteratedFDerivWithin ℝ m (fun y => A y - B y) O x‖) := by
  classical
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_ring_inverse_sub_jets_bound (R := Matrix (Fin n) (Fin n) ℝ)
      hO hA hB hK hKsub hunit N
  refine ⟨C, hC_pos, fun x hx => ?_⟩
  have hEq : (fun y => (A y)⁻¹ - (B y)⁻¹) =
      fun y => Ring.inverse (A y) - Ring.inverse (B y) := by
    funext y
    rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
  rw [hEq]
  exact hC x hx

end Calculus
end Analysis
end DifferentialGeometry

end

module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.ProductDifferenceBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

noncomputable section

open Set
open scoped Topology BigOperators ContDiff

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_iteratedFDerivWithin_sum_le
    {ι : Type*} {F : ι → E → ℝ} {s : Set E} (hs : IsOpen s)
    (u : Finset ι) (hF : ∀ j ∈ u, ContDiffOn ℝ ∞ (F j) s)
    (N : ℕ) {y : E} (hy : y ∈ s) :
    ‖iteratedFDerivWithin ℝ N (fun z => ∑ j ∈ u, F j z) s y‖ ≤
      ∑ j ∈ u, ‖iteratedFDerivWithin ℝ N (F j) s y‖ := by
  classical
  have hsum :
      iteratedFDerivWithin ℝ N (fun z => ∑ j ∈ u, F j z) s y =
        ∑ j ∈ u, iteratedFDerivWithin ℝ N (F j) s y := by
    have hpi : (fun z => ∑ j ∈ u, F j z) = (∑ j ∈ u, F j) := by
      funext z; simp
    rw [hpi]
    exact iteratedFDerivWithin_sum_apply (𝕜 := ℝ) (f := F) (u := u) (i := N)
      (s := s) (x := y) hs.uniqueDiffOn hy
      (fun j hj => ((hF j hj).contDiffWithinAt hy).of_le (by exact_mod_cast le_top))
  rw [hsum]
  exact norm_sum_le _ _

theorem norm_iteratedFDerivWithin_two_prod_sub_le
    {f₁ f₂ g₁ g₂ : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf₁ : ContDiffOn ℝ ∞ f₁ s) (hf₂ : ContDiffOn ℝ ∞ f₂ s)
    (hg₁ : ContDiffOn ℝ ∞ g₁ s) (hg₂ : ContDiffOn ℝ ∞ g₂ s)
    {K : Set E} (hKsub : K ⊆ s) {B : ℝ} (N : ℕ)
    (hf₂bound : ∀ y ∈ K, ∀ m : ℕ, m ≤ N → ‖iteratedFDerivWithin ℝ m f₂ s y‖ ≤ B)
    (hg₁bound : ∀ y ∈ K, ∀ m : ℕ, m ≤ N → ‖iteratedFDerivWithin ℝ m g₁ s y‖ ≤ B)
    {y : E} (hy : y ∈ K) :
    ‖iteratedFDerivWithin ℝ N (fun z => f₁ z * f₂ z - g₁ z * g₂ z) s y‖ ≤
      2 ^ N * B *
        (iteratedFDerivSeminorm N (fun z => f₁ z - g₁ z) s y +
          iteratedFDerivSeminorm N (fun z => f₂ z - g₂ z) s y) := by
  classical
  have hyS : y ∈ s := hKsub hy
  have htel : (fun z => f₁ z * f₂ z - g₁ z * g₂ z) =
      (fun z => (f₁ z - g₁ z) * f₂ z + g₁ z * (f₂ z - g₂ z)) := by
    funext z; ring
  rw [htel]
  have hcd1 : ContDiffOn ℝ ∞ (fun z => (f₁ z - g₁ z) * f₂ z) s :=
    ContDiffOn.mul (hf₁.sub hg₁) hf₂
  have hcd2 : ContDiffOn ℝ ∞ (fun z => g₁ z * (f₂ z - g₂ z)) s :=
    ContDiffOn.mul hg₁ (hf₂.sub hg₂)
  have hadd :
      iteratedFDerivWithin ℝ N
        (fun z => (f₁ z - g₁ z) * f₂ z + g₁ z * (f₂ z - g₂ z)) s y =
        iteratedFDerivWithin ℝ N (fun z => (f₁ z - g₁ z) * f₂ z) s y +
          iteratedFDerivWithin ℝ N (fun z => g₁ z * (f₂ z - g₂ z)) s y :=
    iteratedFDerivWithin_add_apply
      ((hcd1.contDiffWithinAt hyS).of_le (by exact_mod_cast le_top))
      ((hcd2.contDiffWithinAt hyS).of_le (by exact_mod_cast le_top))
      hs.uniqueDiffOn hyS
  rw [hadd]
  refine (norm_add_le _ _).trans ?_
  have hbound1 :
      ‖iteratedFDerivWithin ℝ N (fun z => (f₁ z - g₁ z) * f₂ z) s y‖ ≤
        2 ^ N * B * iteratedFDerivSeminorm N (fun z => f₁ z - g₁ z) s y :=
    norm_iteratedFDerivWithin_mul_le_uniformBound hs (hf₁.sub hg₁) hf₂ hKsub N
      hf₂bound hy
  have hbound2 :
      ‖iteratedFDerivWithin ℝ N (fun z => g₁ z * (f₂ z - g₂ z)) s y‖ ≤
        2 ^ N * B * iteratedFDerivSeminorm N (fun z => f₂ z - g₂ z) s y := by
    have hcomm : (fun z => g₁ z * (f₂ z - g₂ z)) =
        (fun z => (f₂ z - g₂ z) * g₁ z) := by funext z; ring
    rw [hcomm]
    exact norm_iteratedFDerivWithin_mul_le_uniformBound hs (hf₂.sub hg₂) hg₁ hKsub N
      hg₁bound hy
  refine (add_le_add hbound1 hbound2).trans ?_
  rw [mul_add]

end Calculus
end Analysis
end DifferentialGeometry

end

section BinomialBounds

set_option autoImplicit false

namespace DifferentialGeometry
namespace Analysis

open Finset
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem abs_sum_choose_bilin_le
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ v w, |B v w| ≤ ‖v‖ * ‖w‖)
    (v : ℕ → E) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ k, k ≤ n → ‖v k‖ ≤ C) :
    |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B (v i) (v (n - i))| ≤
      2 ^ n * C ^ 2 := by
  calc
    |∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B (v i) (v (n - i))| ≤
        ∑ i ∈ Finset.range (n + 1),
          |(n.choose i : ℝ) * B (v i) (v (n - i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C * C) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hin : i ≤ n := by
        simpa only [Nat.lt_succ_iff] using Finset.mem_range.mp hi
      have hni : n - i ≤ n := Nat.sub_le n i
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (n.choose i))]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (n.choose i))
      exact (hB (v i) (v (n - i))).trans
        (mul_le_mul (hv i hin) (hv (n - i) hni) (norm_nonneg _) hC)
    _ = 2 ^ n * C ^ 2 := by
      rw [← Finset.sum_mul]
      have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
        rw [← Nat.cast_sum, Nat.sum_range_choose]
        push_cast
        ring
      rw [hsum]
      ring

end Analysis
end DifferentialGeometry
end BinomialBounds

section JetCongruence

set_option autoImplicit false

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

theorem iteratedFDeriv_comp_eq_of_eq_jets
    {n : ℕ} {f₁ f₂ : E → F} {g₁ g₂ : F → G} {x : E}
    (hf₁ : ContDiffAt 𝕜 n f₁ x) (hf₂ : ContDiffAt 𝕜 n f₂ x)
    (hg₁ : ContDiffAt 𝕜 n g₁ (f₁ x)) (hg₂ : ContDiffAt 𝕜 n g₂ (f₂ x))
    (hinner : ∀ j, 0 < j → j ≤ n →
      iteratedFDeriv 𝕜 j f₁ x = iteratedFDeriv 𝕜 j f₂ x)
    (houter : ∀ j ≤ n,
      iteratedFDeriv 𝕜 j g₁ (f₁ x) = iteratedFDeriv 𝕜 j g₂ (f₂ x))
    (k : ℕ) (hk : k ≤ n) :
    iteratedFDeriv 𝕜 k (g₁ ∘ f₁) x = iteratedFDeriv 𝕜 k (g₂ ∘ f₂) x := by
  rw [iteratedFDeriv_comp hg₁ hf₁ (i := k) (by exact_mod_cast hk),
    iteratedFDeriv_comp hg₂ hf₂ (i := k) (by exact_mod_cast hk)]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  change c.compAlongOrderedFinpartition (iteratedFDeriv 𝕜 c.length g₁ (f₁ x))
      (fun i => iteratedFDeriv 𝕜 (c.partSize i) f₁ x) =
    c.compAlongOrderedFinpartition (iteratedFDeriv 𝕜 c.length g₂ (f₂ x))
      (fun i => iteratedFDeriv 𝕜 (c.partSize i) f₂ x)
  rw [houter c.length (c.length_le.trans hk)]
  apply congrArg (c.compAlongOrderedFinpartition (iteratedFDeriv 𝕜 c.length g₂ (f₂ x)))
  funext i
  exact hinner (c.partSize i) (c.partSize_pos i) ((c.partSize_le i).trans hk)

theorem iteratedFDeriv_comp_right_eq_of_eq_jets
    {n : ℕ} {f h : E → F} {B : F → G} {x : E}
    (hf : ContDiffAt 𝕜 n f x) (hh : ContDiffAt 𝕜 n h x)
    (hB : ContDiffAt 𝕜 n B (f x))
    (hjets : ∀ j ≤ n, iteratedFDeriv 𝕜 j f x = iteratedFDeriv 𝕜 j h x)
    (k : ℕ) (hk : k ≤ n) :
    iteratedFDeriv 𝕜 k (B ∘ f) x = iteratedFDeriv 𝕜 k (B ∘ h) x := by
  have hx : f x = h x := by
    simpa only [iteratedFDeriv_zero_apply] using
      congrArg (fun A => A (fun i : Fin 0 => Fin.elim0 i)) (hjets 0 (Nat.zero_le n))
  exact iteratedFDeriv_comp_eq_of_eq_jets hf hh hB (hx ▸ hB)
    (fun j _ hj => hjets j hj) (fun _ _ => congrArg _ hx) k hk

theorem iteratedFDeriv_comp_value_fderiv_eq_of_eq_jets
    {n : ℕ} {f h : E → F} {x : E} {Φ : E × F × (E →L[𝕜] F) → G}
    (hf : ContDiffAt 𝕜 (n + 1) f x) (hh : ContDiffAt 𝕜 (n + 1) h x)
    (hΦ : ContDiffAt 𝕜 n Φ (x, f x, fderiv 𝕜 f x))
    (hjets : ∀ j ≤ n + 1, iteratedFDeriv 𝕜 j f x = iteratedFDeriv 𝕜 j h x)
    (k : ℕ) (hk : k ≤ n) :
    iteratedFDeriv 𝕜 k (fun y => Φ (y, f y, fderiv 𝕜 f y)) x =
      iteratedFDeriv 𝕜 k (fun y => Φ (y, h y, fderiv 𝕜 h y)) x := by
  have hfn : ContDiffAt 𝕜 n f x :=
    hf.of_le (by exact_mod_cast Nat.le_succ n)
  have hhn : ContDiffAt 𝕜 n h x :=
    hh.of_le (by exact_mod_cast Nat.le_succ n)
  have hDf : ContDiffAt 𝕜 n (fderiv 𝕜 f) x := hf.fderiv_right (by simp)
  have hDh : ContDiffAt 𝕜 n (fderiv 𝕜 h) x := hh.fderiv_right (by simp)
  have hDjets : ∀ j ≤ n,
      iteratedFDeriv 𝕜 j (fderiv 𝕜 f) x = iteratedFDeriv 𝕜 j (fderiv 𝕜 h) x := by
    intro j hj
    apply (continuousMultilinearCurryRightEquiv' 𝕜 j E F).symm.injective
    simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply] using
      hjets (j + 1) (Nat.add_le_add_right hj 1)
  have hpjets : ∀ j ≤ n,
      iteratedFDeriv 𝕜 j (fun y => (f y, fderiv 𝕜 f y)) x =
        iteratedFDeriv 𝕜 j (fun y => (h y, fderiv 𝕜 h y)) x := by
    intro j hj
    rw [iteratedFDeriv_prodMk hfn hDf (i := j) (by exact_mod_cast hj),
      iteratedFDeriv_prodMk hhn hDh (i := j) (by exact_mod_cast hj),
      hjets j (hj.trans (Nat.le_succ n)), hDjets j hj]
  have hfulljets : ∀ j ≤ n,
      iteratedFDeriv 𝕜 j (fun y => (y, f y, fderiv 𝕜 f y)) x =
        iteratedFDeriv 𝕜 j (fun y => (y, h y, fderiv 𝕜 h y)) x := by
    intro j hj
    change iteratedFDeriv 𝕜 j (fun y => (id y, f y, fderiv 𝕜 f y)) x =
      iteratedFDeriv 𝕜 j (fun y => (id y, h y, fderiv 𝕜 h y)) x
    rw [iteratedFDeriv_prodMk contDiffAt_id (hfn.prodMk hDf)
        (i := j) (by exact_mod_cast hj),
      iteratedFDeriv_prodMk contDiffAt_id (hhn.prodMk hDh)
        (i := j) (by exact_mod_cast hj), hpjets j hj]
  exact iteratedFDeriv_comp_right_eq_of_eq_jets
    (contDiffAt_id.prodMk (hfn.prodMk hDf)) (contDiffAt_id.prodMk (hhn.prodMk hDh))
    hΦ hfulljets k hk

end DifferentialGeometry.Analysis
end
end JetCongruence

module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import DifferentialGeometry.Analysis.Calculus.SparseOrthogonalBlockApplicationsSol

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology

namespace DifferentialGeometry.Analysis

section Count

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

open Classical in
theorem card_first_or_second_ne_zero_le {f : ∀ i, E → F i} (hf : ∀ i, ContDiff ℝ 2 (f i))
    {D : Set E} (hD : IsOpen D) {N : ℕ}
    (hN : ∀ y ∈ D, (Finset.univ.filter (fun i => fderiv ℝ (f i) y ≠ 0)).card ≤ N)
    {x : E} (hx : x ∈ D) :
    (Finset.univ.filter (fun i => fderiv ℝ (f i) x ≠ 0 ∨
      fderiv ℝ (fderiv ℝ (f i)) x ≠ 0)).card ≤ N := by
  let D1 : ∀ i, E →L[ℝ] F i := fun i => fderiv ℝ (f i) x
  let D2 : ∀ i, E →L[ℝ] (E →L[ℝ] F i) := fun i => fderiv ℝ (fderiv ℝ (f i)) x
  change (Finset.univ.filter (fun i => D1 i ≠ 0 ∨ D2 i ≠ 0)).card ≤ N
  set s := Finset.univ.filter (fun i => D1 i ≠ 0 ∨ D2 i ≠ 0)
  let J := {i : ι // D2 i ≠ 0}
  let p : J → Submodule ℝ E := fun i => LinearMap.ker (D2 i.1 : E →ₗ[ℝ] (E →L[ℝ] F i.1))
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i htop
    apply i.2
    ext v : 1
    have hv : v ∈ p i := htop ▸ Submodule.mem_top
    simpa only [p, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, zero_apply] using hv
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  have hne : ∀ i : ι, D2 i ≠ 0 → D2 i v ≠ 0 := fun i hi h =>
    hv ⟨i, hi⟩ (by simpa only [p, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] using h)
  have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => x + t • v) v t := fun t => by
    simpa only [id_eq, zero_add, one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
  have hcont : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa only [zero_smul, add_zero] using (hline 0).continuousAt.tendsto
  have hdiff : ∀ i, Differentiable ℝ (fderiv ℝ (f i)) := fun i =>
    ((hf i).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ D :=
    nhdsWithin_le_nhds (hcont.eventually (hD.mem_nhds hx))
  have hall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), x + t • v ∈ D ∧
      ∀ i ∈ s, fderiv ℝ (f i) (x + t • v) ≠ 0 :=
    hmem.and ((Filter.eventually_all_finset s).2 fun i hi => by
      have hd : HasDerivAt (fun t : ℝ => fderiv ℝ (f i) (x + t • v)) (D2 i v) 0 :=
        ((hdiff i) x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
      rcases (Finset.mem_filter.mp hi).2 with h1 | h2
      · exact nhdsWithin_le_nhds (hd.continuousAt.eventually_ne (by
          simpa only [zero_smul, add_zero] using h1))
      · exact hd.eventually_ne (hne i h2))
  obtain ⟨t, htD, hts⟩ := hall.exists
  refine (Finset.card_le_card ?_).trans (hN _ htD)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hts i hi⟩

end Count

section Kernel

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

open Classical in
theorem orthogonalBlocks_derivative_bound_of_active {f : ∀ i, E → F i} (hf : ∀ i, ContDiff ℝ 2 (f i)) {D : Set E}
    (hDo : IsOpen D) (hDc : Convex ℝ D) {N : ℕ}
    (hN : ∀ y ∈ D, (Finset.univ.filter (fun i => fderiv ℝ (f i) y ≠ 0)).card ≤ N)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfirst : ∀ i y, ‖fderiv ℝ (f i) y‖ ≤ A) (hsecond : ∀ i y, ‖fderiv ℝ (fderiv ℝ (f i)) y‖ ≤ B) :
    (∀ x ∈ D, ‖fderiv ℝ (orthogonalBlocks f) x‖ ≤ Real.sqrt (N : ℝ) * A ∧
      ‖fderiv ℝ (fderiv ℝ (orthogonalBlocks f)) x‖ ≤ Real.sqrt (N : ℝ) * B) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        ‖fderiv ℝ (orthogonalBlocks f) y - fderiv ℝ (orthogonalBlocks f) x‖ ≤
          Real.sqrt (N : ℝ) * B * ‖y - x‖ := by
  refine Analysis.orthogonalBlocks_active_derivative_modulus hf D hDc
    (fun x => Finset.univ.filter (fun i => fderiv ℝ (f i) x ≠ 0 ∨
      fderiv ℝ (fderiv ℝ (f i)) x ≠ 0))
    (fun x hx => card_first_or_second_ne_zero_le hf hDo hN hx) hA hB
    (fun x _ i _ => hfirst i x) (fun x _ i _ => hsecond i x) (fun x _ i hi => ?_)
    (fun x _ i hi => ?_)
  · by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl h⟩)
  · by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr h⟩)

end Kernel

section Affine

variable {E W G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem affine_comp_derivative_bounds (b : W → G) (hb : ContDiff ℝ 2 b) (M : E →L[ℝ] W)
    (c : W) {Ab Bb L : ℝ} (hA : ∀ z, ‖fderiv ℝ b z‖ ≤ Ab)
    (hB : ∀ z, ‖fderiv ℝ (fderiv ℝ b) z‖ ≤ Bb) (hM : ‖M‖ ≤ L) (y : E) :
    ‖fderiv ℝ (fun z => b (M z + c)) y‖ ≤ Ab * L ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => b (M z + c))) y‖ ≤ Bb * L ^ 2 := by
  have hL : 0 ≤ L := (norm_nonneg M).trans hM
  have hAb : 0 ≤ Ab := (norm_nonneg _).trans (hA 0)
  have hBb : 0 ≤ Bb := (norm_nonneg _).trans (hB 0)
  have hℓ : ∀ z, HasFDerivAt (fun z => M z + c) M z := fun z => M.hasFDerivAt.add_const c
  have hbd := hb.differentiable (by norm_num)
  have hbdd : Differentiable ℝ (fderiv ℝ b) :=
    (hb.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)
  let R : (W →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) := (ContinuousLinearMap.compL ℝ E W G).flip M
  have hD : fderiv ℝ (fun z => b (M z + c)) = fun z => R (fderiv ℝ b (M z + c)) := by
    funext z
    exact ((hbd _).hasFDerivAt.comp z (hℓ z)).fderiv
  have hR : ‖R‖ ≤ L := by
    refine ContinuousLinearMap.opNorm_le_bound R hL fun x => ?_
    change ‖x.comp M‖ ≤ L * ‖x‖
    calc ‖x.comp M‖ ≤ ‖x‖ * ‖M‖ := x.opNorm_comp_le M
      _ ≤ ‖x‖ * L := mul_le_mul_of_nonneg_left hM (norm_nonneg x)
      _ = L * ‖x‖ := mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hD]
    change ‖(fderiv ℝ b (M y + c)).comp M‖ ≤ Ab * L
    exact ((fderiv ℝ b (M y + c)).opNorm_comp_le M).trans
      (mul_le_mul (hA _) hM (norm_nonneg M) hAb)
  · have hDD : HasFDerivAt (fun z => R (fderiv ℝ b (M z + c)))
        (R.comp ((fderiv ℝ (fderiv ℝ b) (M y + c)).comp M)) y :=
      R.hasFDerivAt.comp y ((hbdd _).hasFDerivAt.comp y (hℓ y))
    rw [hD, hDD.fderiv]
    calc ‖R.comp ((fderiv ℝ (fderiv ℝ b) (M y + c)).comp M)‖
        ≤ ‖R‖ * (‖fderiv ℝ (fderiv ℝ b) (M y + c)‖ * ‖M‖) :=
          (R.opNorm_comp_le _).trans
            (mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ b) (M y + c)).opNorm_comp_le M)
              (norm_nonneg R))
      _ ≤ L * (Bb * L) :=
          mul_le_mul hR (mul_le_mul (hB _) hM (norm_nonneg M) hBb)
            (mul_nonneg (norm_nonneg _) (norm_nonneg M)) hL
      _ = Bb * L ^ 2 := by ring

end Affine

section Row

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {W F : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]

open Classical in
theorem orthogonalBlocks_affine_comp_derivative_bound (b : ∀ i, W i → F i) (M : ∀ i, E →L[ℝ] W i) (c : ∀ i, W i)
    {Ab Bb L : ι → ℝ} {A B : ℝ} {N : ℕ} {D : Set E}
    (hb : ∀ i, ContDiff ℝ 2 (b i)) (hAb : ∀ i z, ‖fderiv ℝ (b i) z‖ ≤ Ab i)
    (hBb : ∀ i z, ‖fderiv ℝ (fderiv ℝ (b i)) z‖ ≤ Bb i) (hM : ∀ i, ‖M i‖ ≤ L i)
    (hAL : ∀ i, Ab i * L i ≤ A) (hBL : ∀ i, Bb i * L i ^ 2 ≤ B) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hN : ∀ x ∈ D, (Finset.univ.filter
      (fun i => fderiv ℝ (fun y => b i (M i y + c i)) x ≠ 0)).card ≤ N) :
    (∀ x ∈ D, ‖fderiv ℝ (orthogonalBlocks (fun i y => b i (M i y + c i))) x‖ ≤
        Real.sqrt (N : ℝ) * A ∧
      ‖fderiv ℝ (fderiv ℝ (orthogonalBlocks (fun i y => b i (M i y + c i)))) x‖ ≤
        Real.sqrt (N : ℝ) * B) ∧
      ∀ x ∈ D, ∀ y ∈ D,
        ‖fderiv ℝ (orthogonalBlocks (fun i y => b i (M i y + c i))) y -
            fderiv ℝ (orthogonalBlocks (fun i y => b i (M i y + c i))) x‖ ≤
          Real.sqrt (N : ℝ) * B * ‖y - x‖ := by
  have hsm : ∀ i, ContDiff ℝ 2 (fun y => b i (M i y + c i)) := fun i =>
    (hb i).comp ((M i).contDiff.add contDiff_const)
  exact orthogonalBlocks_derivative_bound_of_active hsm hDo hDc hN hA hB
    (fun i y => ((affine_comp_derivative_bounds (b i) (hb i) (M i) (c i) (hAb i) (hBb i)
      (hM i) y).1).trans (hAL i))
    (fun i y => ((affine_comp_derivative_bounds (b i) (hb i) (M i) (c i) (hAb i) (hBb i)
      (hM i) y).2).trans (hBL i))

open Classical in
theorem row_unit (b : ∀ i, W i → F i) (M : ∀ i, E →L[ℝ] W i) (c : ∀ i, W i)
    {Ab Bb : ℝ} {N : ℕ} {D : Set E} (hb : ∀ i, ContDiff ℝ 2 (b i))
    (hAb : ∀ i z, ‖fderiv ℝ (b i) z‖ ≤ Ab) (hBb : ∀ i z, ‖fderiv ℝ (fderiv ℝ (b i)) z‖ ≤ Bb)
    (hM : ∀ i, ‖M i‖ ≤ 1) (hA : 0 ≤ Ab) (hB : 0 ≤ Bb) (hDo : IsOpen D) (hDc : Convex ℝ D)
    (hN : ∀ x ∈ D, (Finset.univ.filter
      (fun i => fderiv ℝ (fun y => b i (M i y + c i)) x ≠ 0)).card ≤ N) (x : E) (hx : x ∈ D) :
    ‖fderiv ℝ (orthogonalBlocks (fun i y => b i (M i y + c i))) x‖ ≤ Real.sqrt (N : ℝ) * Ab ∧
      ‖fderiv ℝ (fderiv ℝ (orthogonalBlocks (fun i y => b i (M i y + c i)))) x‖ ≤
        Real.sqrt (N : ℝ) * Bb :=
  (orthogonalBlocks_affine_comp_derivative_bound b M c (Ab := fun _ => Ab) (Bb := fun _ => Bb) (L := fun _ => 1) hb hAb hBb hM
    (fun _ => (mul_one Ab).le) (fun _ => by simp) hA hB hDo hDc hN).1 x hx

end Row

end DifferentialGeometry.Analysis

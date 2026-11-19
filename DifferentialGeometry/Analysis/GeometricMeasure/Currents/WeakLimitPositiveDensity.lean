/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FiniteMassBoundary
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.ProductHomotopy
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.TangentialDifferential
@[expose] public section
namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents
open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal _root_.Topology
open CurrentOn
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
private theorem sum_sq_all_tuples_eq_factorial_mul :
    ∀ (P k : ℕ) (u : Fin P → EuclideanSpace ℝ (Fin P)) (φ : Covector (EuclideanSpace ℝ (Fin P)) k),
      ∑ I : Fin k → Fin P, (φ (fun i => u (I i))) ^ 2 =
        (k.factorial : ℝ) * ∑ I : Fin k → Fin P,
          if StrictMono I then (φ (fun i => u (I i))) ^ 2 else 0 := by
  intro P k u φ
  classical
  set g : (Fin k → Fin P) → ℝ := fun I => (φ (fun i => u (I i))) ^ 2
  have h0 : ∀ I : Fin k → Fin P, ¬Function.Injective I → g I = 0 := by
    intro I hI
    have hv : ¬Function.Injective (fun i => u (I i)) :=
      fun h => hI fun a b hab => h (by simp only [hab])
    simp only [g, φ.map_eq_zero_of_not_injective _ hv, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
  have hperm : ∀ (I : Fin k → Fin P) (σ : Equiv.Perm (Fin k)), g (I ∘ σ) = g I := by
    intro I σ
    have h : φ (fun i => u ((I ∘ σ) i)) = Equiv.Perm.sign σ • φ (fun i => u (I i)) :=
      φ.toAlternatingMap.map_perm (fun i => u (I i)) σ
    simp only [g, h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> simp [h']
  have hL : ∑ I, g I = ∑ I ∈ Finset.univ.filter Function.Injective, g I := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs with h
    · rfl
    · exact h0 I h
  have hR : (∑ I : Fin k → Fin P, if StrictMono I then g I else 0) =
      ∑ I ∈ Finset.univ.filter StrictMono, g I := (Finset.sum_filter _ _).symm
  have hbij : ∑ I ∈ Finset.univ.filter Function.Injective, g I =
      ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))) ×ˢ Finset.univ.filter StrictMono,
        g (p.2 ∘ p.1) := by
    refine Finset.sum_nbij' (fun I => ((Tuple.sort I)⁻¹, I ∘ Tuple.sort I))
      (fun p => p.2 ∘ p.1) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      exact (Tuple.monotone_sort I).strictMono_of_injective (hI.comp (Tuple.sort I).injective)
    · rintro ⟨σ, β⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp.injective.comp σ.injective
    · intro I _
      funext i
      simp
    · rintro ⟨σ, β⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hp
      have hsorted : (β ∘ σ) ∘ Tuple.sort (β ∘ σ) = β := by
        rw [Tuple.comp_perm_comp_sort_eq_comp_sort,
          (Tuple.sort_eq_refl_iff_monotone).2 hp.monotone]
        rfl
      have hσ : σ * Tuple.sort (β ∘ σ) = 1 := by
        ext i
        have := congrFun hsorted i
        simp only [Function.comp_apply] at this
        simpa using congrArg Fin.val (hp.injective this)
      have hinv : (Tuple.sort (β ∘ σ))⁻¹ = σ := by
        rw [inv_eq_iff_eq_inv]
        exact eq_inv_of_mul_eq_one_right hσ
      simp only [hinv, hsorted]
    · intro I _
      congr 1
      funext i
      simp
  rw [hL, hbij, hR, Finset.sum_product]
  simp_rw [hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

private theorem sum_sq_comp_basis_le : ∀ (P Q : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (f : EuclideanSpace ℝ (Fin Q) →ₗ[ℝ] ℝ), ∑ a : Fin P, (f (L (EuclideanSpace.basisFun (Fin P) ℝ a))) ^ 2 ≤ ‖L‖ ^ 2 * ∑ b : Fin Q, (f (EuclideanSpace.basisFun (Fin Q) ℝ b)) ^ 2 := by
  intro P Q L f
  set g : EuclideanSpace ℝ (Fin Q) := WithLp.toLp 2 (fun b => f (EuclideanSpace.basisFun (Fin Q) ℝ b)) with hg_def
  have hf : ∀ y : EuclideanSpace ℝ (Fin Q), f y = inner ℝ g y := by
    intro y
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin Q) ℝ).sum_repr y]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hg_def]
  have hg : ‖g‖ ^ 2 = ∑ b : Fin Q, (f (EuclideanSpace.basisFun (Fin Q) ℝ b)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  set u : EuclideanSpace ℝ (Fin P) := WithLp.toLp 2 (fun a => f (L (EuclideanSpace.basisFun (Fin P) ℝ a)))
    with hu_def
  have hu : ‖u‖ ^ 2 = ∑ a : Fin P, (f (L (EuclideanSpace.basisFun (Fin P) ℝ a))) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hfLu : f (L u) = ‖u‖ ^ 2 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin P) ℝ).sum_repr u]
    rw [map_sum, map_sum, hu]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hu_def, sq]
  have key : ‖u‖ ^ 2 ≤ ‖g‖ * (‖L‖ * ‖u‖) := by
    rw [← hfLu, hf]
    calc inner ℝ g (L u) ≤ ‖g‖ * ‖L u‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * (‖L‖ * ‖u‖) := mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg _)
  have hle : ‖u‖ ≤ ‖L‖ * ‖g‖ := by
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · have : ‖u‖ * ‖u‖ ≤ (‖L‖ * ‖g‖) * ‖u‖ := by nlinarith [key]
      exact le_of_mul_le_mul_right this hpos
  rw [← hu, ← hg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private theorem sum_sq_tuples_eq_factorial_mul_norm :
    ∀ (m j : ℕ) (γ : Covector (EuclideanSpace ℝ (Fin m)) j),
      ∑ i : Fin j → Fin m, (γ (fun k => EuclideanSpace.basisFun (Fin m) ℝ (i k))) ^ 2 =
        (j.factorial : ℝ) * euclideanCovectorNorm γ ^ 2 := by
  intro m j γ
  rw [euclideanCovectorNorm_sq_eq_sum_orthonormalBasis m j (EuclideanSpace.basisFun (Fin m) ℝ) γ]
  exact sum_sq_all_tuples_eq_factorial_mul m j (EuclideanSpace.basisFun (Fin m) ℝ) γ

private theorem multilinear_sum_sq_le :
    ∀ (P Q j : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (β : MultilinearMap ℝ (fun _ : Fin j => EuclideanSpace ℝ (Fin Q)) ℝ),
      ∑ i : Fin j → Fin P, (β (fun k => L (EuclideanSpace.basisFun (Fin P) ℝ (i k)))) ^ 2 ≤
        (‖L‖ ^ 2) ^ j *
          ∑ i : Fin j → Fin Q, (β (fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i k))) ^ 2 := by
  intro P Q j L
  induction j with
  | zero =>
    intro β
    rw [Fintype.sum_unique, Fintype.sum_unique, pow_zero, one_mul]
    exact (congrArg (fun v => β v ^ 2) (Subsingleton.elim _ _)).le
  | succ j ih =>
    intro β
    have split : ∀ (n : ℕ) (G : (Fin (j + 1) → Fin n) → ℝ),
        ∑ i, G i = ∑ a : Fin n, ∑ i' : Fin j → Fin n, G (Fin.cons a i') := by
      intro n G
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ fun _ => rfl).symm
    let slot : (Fin j → EuclideanSpace ℝ (Fin Q)) → EuclideanSpace ℝ (Fin Q) →ₗ[ℝ] ℝ := fun w =>
      { toFun := fun y => β (Fin.cons y w)
        map_add' := fun x y => β.cons_add w x y
        map_smul' := fun c x => β.cons_smul w c x }
    calc ∑ i : Fin (j + 1) → Fin P, (β fun k => L (EuclideanSpace.basisFun (Fin P) ℝ (i k))) ^ 2
        = ∑ a : Fin P, ∑ i' : Fin j → Fin P,
            (β.curryLeft (L (EuclideanSpace.basisFun (Fin P) ℝ a))
              fun k => L (EuclideanSpace.basisFun (Fin P) ℝ (i' k))) ^ 2 := by
          rw [split P]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i' _ =>
            congrArg (fun v => β v ^ 2)
              (Fin.comp_cons (fun p => L (EuclideanSpace.basisFun (Fin P) ℝ p)) a i')
      _ ≤ ∑ a : Fin P, (‖L‖ ^ 2) ^ j * ∑ i'' : Fin j → Fin Q,
            (β.curryLeft (L (EuclideanSpace.basisFun (Fin P) ℝ a))
              fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i'' k)) ^ 2 :=
          Finset.sum_le_sum fun a _ => ih _
      _ = (‖L‖ ^ 2) ^ j * ∑ i'' : Fin j → Fin Q, ∑ a : Fin P,
            (slot (fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i'' k))
              (L (EuclideanSpace.basisFun (Fin P) ℝ a))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          rfl
      _ ≤ (‖L‖ ^ 2) ^ j * ∑ i'' : Fin j → Fin Q, ‖L‖ ^ 2 * ∑ b : Fin Q,
            (slot (fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i'' k))
              (EuclideanSpace.basisFun (Fin Q) ℝ b)) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i'' _ => sum_sq_comp_basis_le P Q L _)
            (by positivity)
      _ = (‖L‖ ^ 2) ^ (j + 1) * ∑ b : Fin Q, ∑ i'' : Fin j → Fin Q,
            (β (Fin.cons (EuclideanSpace.basisFun (Fin Q) ℝ b)
              fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i'' k))) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm, pow_succ (‖L‖ ^ 2) j, mul_assoc]
          rfl
      _ = (‖L‖ ^ 2) ^ (j + 1) * ∑ i : Fin (j + 1) → Fin Q,
            (β fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i k)) ^ 2 := by
          rw [split Q]
          exact congrArg _ (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i'' _ =>
            congrArg (fun v => β v ^ 2)
              (Fin.comp_cons (fun p => EuclideanSpace.basisFun (Fin Q) ℝ p) b i'').symm)

private theorem euclideanCovectorNorm_pullback_le : ∀ (P Q j : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (α : Covector (EuclideanSpace ℝ (Fin Q)) j), euclideanCovectorNorm (α.compContinuousLinearMap L) ≤ ‖L‖ ^ j * euclideanCovectorNorm α := by
  intro P Q j L α
  have hP := sum_sq_tuples_eq_factorial_mul_norm P j (α.compContinuousLinearMap L)
  have hQ := sum_sq_tuples_eq_factorial_mul_norm Q j α
  have hβ := multilinear_sum_sq_le P Q j L α.toMultilinearMap
  have key : (j.factorial : ℝ) * euclideanCovectorNorm (α.compContinuousLinearMap L) ^ 2 ≤
      (j.factorial : ℝ) * (‖L‖ ^ j * euclideanCovectorNorm α) ^ 2 :=
    calc (j.factorial : ℝ) * euclideanCovectorNorm (α.compContinuousLinearMap L) ^ 2
        = ∑ i : Fin j → Fin P,
            (α.compContinuousLinearMap L fun k => EuclideanSpace.basisFun (Fin P) ℝ (i k)) ^ 2 :=
          hP.symm
      _ ≤ (‖L‖ ^ 2) ^ j * ∑ i : Fin j → Fin Q,
            (α fun k => EuclideanSpace.basisFun (Fin Q) ℝ (i k)) ^ 2 := hβ
      _ = (j.factorial : ℝ) * (‖L‖ ^ j * euclideanCovectorNorm α) ^ 2 := by
          rw [hQ]
          ring
  have hsq : euclideanCovectorNorm (α.compContinuousLinearMap L) ^ 2 ≤
      (‖L‖ ^ j * euclideanCovectorNorm α) ^ 2 :=
    le_of_mul_le_mul_left key (by exact_mod_cast j.factorial_pos)
  exact le_of_sq_le_sq hsq
    (mul_nonneg (pow_nonneg (norm_nonneg L) j) (euclideanCovectorNorm_nonneg α))

private theorem exists_compatible_testForm :
    ∀ (P Q j : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (A : Set (EuclideanSpace ℝ (Fin P))) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)),
      IsOpen U → A ⊆ U → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ A)) →
      ∀ ω : TestFormOn V j, ∃ (η : TestFormOn U j) (ζ : EuclideanSpace ℝ (Fin P) → ℝ) (N : Set (EuclideanSpace ℝ (Fin P))),
        IsOpen N ∧ A ⊆ N ∧ (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
        (∀ x, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x =
          ζ x • ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap
            (fderiv ℝ f x)) ∧
        (∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x)) ∧
        tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) ⊆
          f ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) := by
  intro P Q j U V A f hU hAU hf hprop ω
  obtain ⟨⟨hωs, hωc⟩, hωV⟩ := ω.property
  have hωs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) := hωs
  have hK : IsCompact (f ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) ∩ A) :=
    hprop _ hωc.isCompact hωV
  set K := f ⁻¹' tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) ∩ A
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU fun x hx => hAU hx.2
  obtain ⟨ζ, hζs, hζr, hζsupp, hζone⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hζt : tsupport ζ ⊆ cthickening δ K := by
    rw [tsupport, hζsupp]
    exact closure_thickening_subset_cthickening δ K
  set p : EuclideanForm (EuclideanSpace ℝ (Fin P)) j := fun x =>
    ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x)
  have hp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) p := by
    have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ)
          (fderiv ℝ f x) : (Covector (EuclideanSpace ℝ (Fin Q)) j) →L[ℝ]
            Covector (EuclideanSpace ℝ (Fin P)) j)) :=
      (ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_of_space_real
        (F₁ := EuclideanSpace ℝ (Fin P)) (F₁' := EuclideanSpace ℝ (Fin Q))
        (F₂ := ℝ) (ι := Fin j)).of_le (by simp) |>.comp hD
    have h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x => (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)) :=
      hωs'.comp hf
    exact h₁.clm_apply h₂
  have hp0 : ∀ x, f x ∉ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) → p x = 0 := by
    intro x hx
    change ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx,
      ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_zero]
  have hηs : IsSmoothForm (fun x => ζ x • p x) := hζs.smul hp
  have hηt : tsupport (fun x => ζ x • p x) ⊆ U :=
    (tsupport_smul_subset_left ζ p).trans (hζt.trans hδU)
  have hηc : HasCompactSupport (fun x => ζ x • p x) :=
    hK.cthickening.of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_smul_subset_left ζ p).trans hζt)
  let η : TestFormOn U j := ⟨fun x => ζ x • p x, ⟨hηs, hηc⟩, hηt⟩
  refine ⟨η, ζ, thickening (δ / 2) K ∪ f ⁻¹' (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j))ᶜ,
    isOpen_thickening.union ((isClosed_tsupport _).isOpen_compl.preimage hf.continuous), ?_,
    fun x => hζr (mem_range_self x), fun x => rfl, ?_, ?_⟩
  · intro x hx
    by_cases hfx : f x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j)
    · exact Or.inl (self_subset_thickening (half_pos hδ) K ⟨hfx, hx⟩)
    · exact Or.inr hfx
  · rintro x (hx | hx)
    · have h1 : ζ x = 1 := (hζone x).1 (thickening_subset_cthickening _ _ hx)
      change ζ x • p x = p x
      rw [h1, one_smul]
    · change ζ x • p x = p x
      rw [hp0 x hx, smul_zero]
  · refine closure_minimal ?_ ((isClosed_tsupport _).preimage hf.continuous)
    intro x hx
    by_contra hfx
    exact hx (show ζ x • p x = 0 by rw [hp0 x hfx, smul_zero])

theorem monotone_helly_selection : ∀ (F : ℕ → ℝ → ℝ) (C : ℝ), (∀ j, Monotone (F j)) → (∀ j t, |F j t| ≤ C) → ∃ (ψ : ℕ → ℕ) (E : Set ℝ), StrictMono ψ ∧ E.Countable ∧ ∀ s ∉ E, ∀ ε : ℝ, 0 < ε → ∃ a b : ℝ, a < s ∧ s < b ∧ ∀ᶠ j in atTop, F (ψ j) b - F (ψ j) a < ε := by
  intro F C hmono hbound
  have hK : IsCompact (univ.pi fun _ : ℚ => Icc (-C) C) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨g, hgK, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := fun j (q : ℚ) => F j q)
    fun j => mem_univ_pi.mpr fun q => abs_le.mp (hbound j q)
  have hconv : ∀ q : ℚ, Tendsto (fun j => F (ψ j) q) atTop (𝓝 (g q)) :=
    fun q => tendsto_pi_nhds.mp hlim q
  have hgC : ∀ q, g q ≤ C := fun q => (mem_univ_pi.mp hgK q).2
  have hgmono : Monotone g := fun q q' h =>
    le_of_tendsto_of_tendsto' (hconv q) (hconv q') fun j => hmono (ψ j) (Rat.cast_le.mpr h)
  obtain ⟨Fm, hFa, hFb⟩ : ∃ Fm : ℝ → ℝ, (∀ (q : ℚ) (t : ℝ), (q : ℝ) < t → g q ≤ Fm t) ∧
      ∀ (q : ℚ) (t : ℝ), t ≤ q → Fm t ≤ g q := by
    refine ⟨fun t => ⨆ q : {q : ℚ // (q : ℝ) < t}, g q, fun q t h => ?_, fun q t h => ?_⟩
    · exact le_ciSup (f := fun q : {q : ℚ // (q : ℝ) < t} => g q)
        ⟨C, by rintro _ ⟨q', rfl⟩; exact hgC q'⟩ ⟨q, h⟩
    · obtain ⟨q₀, hq₀⟩ := exists_rat_lt t
      have : Nonempty {q : ℚ // (q : ℝ) < t} := ⟨⟨q₀, hq₀⟩⟩
      exact ciSup_le fun q' => hgmono (Rat.cast_le.mp (q'.2.le.trans h))
  have hFm : Monotone Fm := by
    intro t t' h
    rcases h.lt_or_eq with h | rfl
    · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact (hFb q t hq.le).trans (hFa q t' hq')
    · exact le_rfl
  refine ⟨ψ, {s | ¬ContinuousAt Fm s}, hψ, hFm.countable_not_continuousAt, fun s hs ε hε => ?_⟩
  have hcont : ContinuousAt Fm s := not_not.mp hs
  obtain ⟨δ, hδ, hδs⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by linarith)
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show s - δ < s by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show s < s + δ / 2 by linarith)
  refine ⟨a, b, ha', hb, ?_⟩
  have h1 : g b ≤ Fm (s + δ / 2) := hFa b _ hb'
  have h2 : Fm a ≤ g a := hFb a a le_rfl
  have h3 := @hδs (s + δ / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h4 := @hδs a (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at h3 h4
  have hgab : g b - g a < ε := by linarith [h3.2, h4.1]
  exact ((hconv b).sub (hconv a)).eventually (gt_mem_nhds hgab)
theorem testForm_smooth_cutoff : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (ω : TestFormOn U k) (C₀ C₁ : Set (EuclideanSpace ℝ (Fin P))), IsClosed C₀ → IsClosed C₁ → Disjoint C₀ C₁ → ∃ ω' : TestFormOn U k, (∃ N₀ : Set (EuclideanSpace ℝ (Fin P)), IsOpen N₀ ∧ C₀ ⊆ N₀ ∧ ∀ x ∈ N₀, (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0) ∧ (∃ N₁ : Set (EuclideanSpace ℝ (Fin P)), IsOpen N₁ ∧ C₁ ⊆ N₁ ∧ ∀ x ∈ N₁, (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∧ tsupport (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∧ ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) := by
  intro P k U ω C₀ C₁ hC₀ hC₁ hd
  obtain ⟨N₁, hN₁, hCN₁, hN₁C₀⟩ :=
    normal_exists_closure_subset hC₁ hC₀.isOpen_compl hd.subset_compl_left
  obtain ⟨N₀, hN₀, hCN₀, hN₀N₁⟩ :=
    normal_exists_closure_subset hC₀ isClosed_closure.isOpen_compl (subset_compl_comm.mp hN₁C₀)
  obtain ⟨χ, hχ, hχr, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    isClosed_closure isClosed_closure (subset_compl_iff_disjoint_right.mp hN₀N₁)
  have hsmul : ∀ (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  let f : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x
  have hfω : tsupport f ⊆ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) :=
    tsupport_smul_subset_right χ _
  have hf : f ∈ TestFormOn U k :=
    ⟨⟨hχ.smul ω.2.1.1, ω.2.1.2.of_isClosed_subset (isClosed_tsupport f) hfω⟩, hfω.trans ω.2.2⟩
  refine ⟨⟨f, hf⟩, ⟨N₀, hN₀, hCN₀, fun x hx => ?_⟩, ⟨N₁, hN₁, hCN₁, fun x hx => ?_⟩, hfω,
    fun x => ?_⟩
  · change χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0
    rw [(hχ0 x).mp (subset_closure hx), zero_smul]
  · change χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x
    rw [(hχ1 x).mp (subset_closure hx), one_smul]
  · obtain ⟨h0, h1⟩ := hχr (mem_range_self x)
    change euclideanCovectorNorm
      ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ _
    have hsub : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - χ x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
        (1 - χ x) • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x :=
      ((sub_smul (1 : ℝ) (χ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)).trans (by rw [one_smul])).symm
    rw [hsub, hsmul, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (by linarith)
theorem massOn_iUnion_monotone : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U k) (O : ℕ → Set (EuclideanSpace ℝ (Fin P))), (∀ i, IsOpen (O i)) → Monotone O → T.massOn (⋃ i, O i) = ⨆ i, T.massOn (O i) := by
  intro P k U T O hO hmono
  refine le_antisymm ?_ (iSup_le fun i => T.massOn_mono (subset_iUnion O i))
  refine sSup_le ?_
  rintro r ⟨ω, hω, rfl⟩
  obtain ⟨i, hi⟩ := IsCompact.elim_directed_cover ω.property.1.2 O hO hω.1 hmono.directed_le
  exact le_iSup_of_le i (T.le_massOn ⟨hi, hω.2⟩)
private theorem restriction_cutoff_estimate :
    ∀ (P k : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))) (φ : EuclideanSpace ℝ (Fin P) → ℝ) (a s c : ℝ) (Y S : CurrentOn U k)
      (μ : Measure (EuclideanSpace ℝ (Fin P))) (ω ω' : TestFormOn U k), IsOpen W → W ⊆ U → ContinuousOn φ U →
      a < s → IsRestriction Y {x | x ∈ U ∧ φ x < s} S →
      (∀ (A : Set (EuclideanSpace ℝ (Fin P))) (S' : CurrentOn U k), IsRestriction Y A S' →
        ∀ W' : Set (EuclideanSpace ℝ (Fin P)), IsOpen W' → W' ⊆ U → S'.massOn W' = μ (W' ∩ A)) →
      Y.massOn W < ∞ → (∀ x ∈ U, s ≤ φ x → (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0) →
      tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) ⊆
        {x | x ∈ W ∧ a < φ x} →
      (∀ x, euclideanCovectorNorm
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ c) →
      |S ω - Y ω'| ≤ c * ((Y.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (Y.massOn {x | x ∈ W ∧ φ x < a}).toReal) := by
  intro P k U W φ a s c Y S μ ω ω' hWo hWU hφ has hS hμ hYW hω' hsupp hnorm
  obtain ⟨-, μ₀, v₀, hrep, hSint⟩ := id hS
  have hYmass : ∀ W' : Set (EuclideanSpace ℝ (Fin P)), IsOpen W' → W' ⊆ U → Y.massOn W' = μ W' := by
    intro W' hW'o hW'U
    have hY : IsRestriction Y univ Y :=
      ⟨MeasurableSet.univ, μ₀, v₀, hrep, fun η => by rw [Measure.restrict_univ]; exact (hrep η).2⟩
    rw [hμ univ Y hY W' hW'o hW'U, inter_univ]
  have hφW : ContinuousOn φ W := hφ.mono hWU
  have hWt : ∀ t : ℝ, IsOpen {x | x ∈ W ∧ φ x < t} := fun t =>
    hφW.isOpen_inter_preimage hWo isOpen_Iio
  have hWtU : ∀ t : ℝ, {x | x ∈ W ∧ φ x < t} ⊆ U := fun t x hx => hWU hx.1
  have hW'' : IsOpen {x | x ∈ W ∧ a < φ x} := hφW.isOpen_inter_preimage hWo isOpen_Ioi
  have hW''U : {x | x ∈ W ∧ a < φ x} ⊆ U := fun x hx => hWU hx.1
  rw [hYmass _ (hWt s) (hWtU s), hYmass _ (hWt a) (hWtU a)]
  have hSY : S ω' = Y ω' := by
    rw [hSint ω', (hrep ω').2]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx0 : (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := by
      by_cases hxU : x ∈ U
      · exact hω' x hxU (not_lt.mp fun hxs => hx ⟨hxU, hxs⟩)
      · exact image_eq_zero_of_notMem_tsupport fun hx' => hxU (ω'.2.2 hx')
    rw [hx0, map_zero]
  have hdisj : Disjoint ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})
      {x | x ∈ W ∧ φ x < a} := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨-, hax⟩, -⟩ ⟨-, hxa⟩
    exact lt_asymm hax hxa
  have hadd : μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s}) + μ {x | x ∈ W ∧ φ x < a} ≤
      μ {x | x ∈ W ∧ φ x < s} := by
    rw [← measure_union hdisj (hWt a).measurableSet]
    refine measure_mono ?_
    rintro x (⟨⟨hxW, -⟩, -, hxs⟩ | ⟨hxW, hxa⟩)
    · exact ⟨hxW, hxs⟩
    · exact ⟨hxW, hxa.trans has⟩
  have hfin : ∀ t : ℝ, μ {x | x ∈ W ∧ φ x < t} < ∞ := fun t => by
    rw [← hYmass _ (hWt t) (hWtU t)]
    exact (Y.massOn_mono fun x hx => hx.1).trans_lt hYW
  have hfinD : μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s}) < ∞ :=
    (le_self_add.trans hadd).trans_lt (hfin s)
  have hreal : (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal ≤
      (μ {x | x ∈ W ∧ φ x < s}).toReal - (μ {x | x ∈ W ∧ φ x < a}).toReal := by
    have h := ENNReal.toReal_mono (hfin s).ne hadd
    rw [ENNReal.toReal_add hfinD.ne (hfin a).ne] at h
    linarith
  have hSmass : S.massOn {x | x ∈ W ∧ a < φ x} ≤
      ENNReal.ofReal (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal := by
    rw [hμ _ S hS _ hW'' hW''U, ENNReal.ofReal_toReal hfinD.ne]
  have hc : 0 ≤ c := (euclideanCovectorNorm_nonneg _).trans (hnorm 0)
  have hbound := DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le P k U {x | x ∈ W ∧ a < φ x} S
    (ω - ω') _ c ENNReal.toReal_nonneg hSmass (by simpa using hsupp) (by simpa using hnorm)
  have hlin : S ω - Y ω' = S (ω - ω') := by
    rw [← hSY]
    exact (S.toAlgebraicCurrent.map_sub ω ω').symm
  rw [hlin]
  calc |S (ω - ω')|
      ≤ (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal * c := hbound
    _ = c * (μ ({x | x ∈ W ∧ a < φ x} ∩ {x | x ∈ U ∧ φ x < s})).toReal := mul_comm _ _
    _ ≤ c * ((μ {x | x ∈ W ∧ φ x < s}).toReal - (μ {x | x ∈ W ∧ φ x < a}).toReal) :=
      mul_le_mul_of_nonneg_left hreal hc
theorem restriction_weak_limit : ∀ (P k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (Xj : ℕ → CurrentOn U k) (X : CurrentOn U k) (W : Set (EuclideanSpace ℝ (Fin P))) (φ : EuclideanSpace ℝ (Fin P) → ℝ), WeaklyConvergesOn Xj X → IsOpen W → W ⊆ U → (⨆ j, (Xj j).massOn W) < ∞ → ContinuousOn φ U → ∃ (ψ : ℕ → ℕ) (E : Set ℝ), StrictMono ψ ∧ E.Countable ∧ ∀ s ∉ E, ∀ (Rj : ℕ → CurrentOn U k) (R : CurrentOn U k), (∀ j, IsRestriction (Xj (ψ j)) {x | x ∈ U ∧ φ x < s} (Rj j)) → IsRestriction X {x | x ∈ U ∧ φ x < s} R → (∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W → Tendsto (fun j => Rj j ω) atTop (𝓝 (R ω))) ∧ (∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ W → {x | x ∈ U ∧ φ x ≤ s} ⊆ K → WeaklyConvergesOn Rj R) := by
  intro P k U hU Xj X W φ hconv hWo hWU hsup hφ
  have hWt : ∀ t : ℝ, IsOpen {x | x ∈ W ∧ φ x < t} := fun t =>
    (hφ.mono hWU).isOpen_inter_preimage hWo isOpen_Iio
  have hWtW : ∀ t : ℝ, {x | x ∈ W ∧ φ x < t} ⊆ W := fun t x hx => hx.1
  have hXjW : ∀ j, (Xj j).massOn W ≤ ⨆ j, (Xj j).massOn W := fun j =>
    le_iSup (fun j => (Xj j).massOn W) j
  have hXW : X.massOn W < ∞ :=
    calc X.massOn W ≤ liminf (fun j => (Xj j).massOn W) atTop := hconv.massOn_le_liminf W
      _ ≤ limsup (fun j => (Xj j).massOn W) atTop := liminf_le_limsup
      _ ≤ ⨆ j, (Xj j).massOn W := limsup_le_iSup
      _ < ∞ := hsup
  have hXfin : ∀ t, X.massOn {x | x ∈ W ∧ φ x < t} ≠ ∞ := fun t =>
    ((X.massOn_mono (hWtW t)).trans_lt hXW).ne
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ → ℝ, ∀ j t, F j t = ((Xj j).massOn {x | x ∈ W ∧ φ x < t}).toReal :=
    ⟨_, fun _ _ => rfl⟩
  have hFmono : ∀ j, Monotone (F j) := fun j t t' htt' => by
    rw [hF, hF]
    exact ENNReal.toReal_mono (((Xj j).massOn_mono (hWtW t')).trans (hXjW j) |>.trans_lt hsup).ne
      ((Xj j).massOn_mono fun x hx => ⟨hx.1, hx.2.trans_le htt'⟩)
  have hFbound : ∀ j t, |F j t| ≤ (⨆ j, (Xj j).massOn W).toReal := fun j t => by
    rw [hF, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hsup.ne (((Xj j).massOn_mono (hWtW t)).trans (hXjW j))
  obtain ⟨ψ, E, hψ, hE, hHelly⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.monotone_helly_selection F _ hFmono hFbound
  refine ⟨ψ, E, hψ, hE, fun s hs Rj R hRj hR => ?_⟩
  have hmeas : ∀ (Y S : CurrentOn U k) (A : Set (EuclideanSpace ℝ (Fin P))), IsRestriction Y A S →
      ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), ∀ (A' : Set (EuclideanSpace ℝ (Fin P))) (S' : CurrentOn U k),
        IsRestriction Y A' S' → ∀ W' : Set (EuclideanSpace ℝ (Fin P)), IsOpen W' → W' ⊆ U →
          S'.massOn W' = μ (W' ∩ A') := by
    intro Y S A hYS
    obtain ⟨-, μ, v, hrep, -⟩ := hYS
    obtain ⟨μ', -, -, hmass⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isMassMeasure_and_isRestriction P k U hU Y
      (DifferentialGeometry.Analysis.GeometricMeasure.Currents.massOn_lt_top_of_isMeasureRepresentation P k U hU Y μ v hrep)
    exact ⟨μ', hmass⟩
  have hA : ∀ ω : TestFormOn U k, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W →
      Tendsto (fun j => Rj j ω) atTop (𝓝 (R ω)) := by
    intro ω hωW
    obtain ⟨c, hc, hωc⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.TestFormOn.exists_covectorEuclideanNorm_le P k U ω
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2c : 0 < 2 * c + 1 := by linarith
    obtain ⟨δ, hδ, hεδ⟩ : ∃ δ : ℝ, 0 < δ ∧ (2 * c + 1) * δ = ε :=
      ⟨ε / (2 * c + 1), div_pos hε h2c, mul_div_cancel₀ ε h2c.ne'⟩
    obtain ⟨a₀, b₀, ha₀, hb₀, hev⟩ := hHelly s hs δ hδ
    obtain ⟨a₁, ha₁, hXa₁⟩ : ∃ a₁ < s, (X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a₁}).toReal < δ := by
      have hOmono : Monotone fun i : ℕ => {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)} := by
        intro i i' hii' x hx
        refine ⟨hx.1, hx.2.trans_le ?_⟩
        have h0 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
        have h1 : (i : ℝ) ≤ (i' : ℝ) := Nat.cast_le.mpr hii'
        have := one_div_le_one_div_of_le h0 (by linarith : (i : ℝ) + 1 ≤ (i' : ℝ) + 1)
        linarith
      have hUnion : (⋃ i : ℕ, {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}) =
          {x | x ∈ W ∧ φ x < s} := by
        ext x
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨i, hxW, hxi⟩
          have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
          exact ⟨hxW, by linarith⟩
        · rintro ⟨hxW, hxs⟩
          obtain ⟨i, hi⟩ := exists_nat_one_div_lt (sub_pos.mpr hxs)
          exact ⟨i, hxW, by linarith⟩
      have hiU : X.massOn (⋃ i : ℕ, {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}) =
          ⨆ i : ℕ, X.massOn {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)} :=
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.massOn_iUnion_monotone P k U X
          (fun i : ℕ => {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}) (fun i => hWt _) hOmono
      have hreal : (X.massOn {x | x ∈ W ∧ φ x < s}).toReal =
          ⨆ i : ℕ, (X.massOn {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}).toReal := by
        rw [← hUnion, hiU, ENNReal.toReal_iSup fun i => hXfin _]
      obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup (show (X.massOn {x | x ∈ W ∧ φ x < s}).toReal - δ <
          ⨆ i : ℕ, (X.massOn {x | x ∈ W ∧ φ x < s - 1 / ((i : ℝ) + 1)}).toReal by
        rw [← hreal]; linarith)
      have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      exact ⟨s - 1 / ((i : ℝ) + 1), by linarith, by linarith⟩
    obtain ⟨a, ha₀a, ha₁a, has⟩ : ∃ a, a₀ ≤ a ∧ a₁ ≤ a ∧ a < s :=
      ⟨max a₀ a₁, le_max_left _ _, le_max_right _ _, max_lt ha₀ ha₁⟩
    have hφK : ContinuousOn φ (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) :=
      hφ.mono (hωW.trans hWU)
    obtain ⟨ω', ⟨N₀, -, hCN₀, hω'0⟩, ⟨N₁, hN₁, hCN₁, hω'1⟩, hω'supp, hω'norm⟩ :=
      DifferentialGeometry.Analysis.GeometricMeasure.Currents.testForm_smooth_cutoff P k U ω
        (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ φ ⁻¹' Ici s)
        (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ φ ⁻¹' Iic a)
        (hφK.preimage_isClosed_of_isClosed (isClosed_tsupport _) isClosed_Ici)
        (hφK.preimage_isClosed_of_isClosed (isClosed_tsupport _) isClosed_Iic)
        (Set.disjoint_left.mpr fun x hx₀ hx₁ => by
          have h₀ : s ≤ φ x := hx₀.2
          have h₁ : φ x ≤ a := hx₁.2
          linarith)
    have hω'zero : ∀ x ∈ U, s ≤ φ x → (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := by
      intro x _ hx
      by_cases hxK : x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)
      · exact hω'0 x (hCN₀ ⟨hxK, hx⟩)
      · exact image_eq_zero_of_notMem_tsupport fun h => hxK (hω'supp h)
    have hdiff : tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) ⊆
        {x | x ∈ W ∧ a < φ x} := by
      have h1 : tsupport ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) - (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) ⊆
          tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ∩ N₁ᶜ := by
        refine closure_minimal (fun x hx => ⟨?_, fun hxN => hx ?_⟩)
          ((isClosed_tsupport _).inter hN₁.isClosed_compl)
        · by_contra hxK
          apply hx
          rw [Pi.sub_apply, image_eq_zero_of_notMem_tsupport hxK,
            image_eq_zero_of_notMem_tsupport fun h => hxK (hω'supp h), sub_zero]
        · rw [Pi.sub_apply, hω'1 x hxN, sub_self]
      intro x hx
      obtain ⟨hxK, hxN⟩ := h1 hx
      exact ⟨hωW hxK, not_le.mp fun hxa => hxN (hCN₁ ⟨hxK, hxa⟩)⟩
    have hnorm : ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x -
        (ω' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ≤ c := fun x => (hω'norm x).trans (hωc x)
    have hestj : ∀ j, |Rj j ω - Xj (ψ j) ω'| ≤ c * (F (ψ j) s - F (ψ j) a) := by
      intro j
      obtain ⟨μ, hμ⟩ := hmeas _ _ _ (hRj j)
      rw [hF, hF]
      exact restriction_cutoff_estimate P k U W φ a s c (Xj (ψ j)) (Rj j) μ ω ω'
        hWo hWU hφ has (hRj j) hμ ((hXjW (ψ j)).trans_lt hsup) hω'zero hdiff hnorm
    have hest : |R ω - X ω'| ≤ c * ((X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a}).toReal) := by
      obtain ⟨μ, hμ⟩ := hmeas _ _ _ hR
      exact restriction_cutoff_estimate P k U W φ a s c X R μ ω ω'
        hWo hWU hφ has hR hμ hXW hω'zero hdiff hnorm
    have hXa : (X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a}).toReal < δ := by
      have : (X.massOn {x | x ∈ W ∧ φ x < a₁}).toReal ≤
          (X.massOn {x | x ∈ W ∧ φ x < a}).toReal :=
        ENNReal.toReal_mono (hXfin a) (X.massOn_mono fun x hx => ⟨hx.1, hx.2.trans_le ha₁a⟩)
      linarith
    have hconvω' : Tendsto (fun j => Xj (ψ j) ω') atTop (𝓝 (X ω')) :=
      (hconv ω').comp hψ.tendsto_atTop
    have hev' : ∀ᶠ j in atTop, |Xj (ψ j) ω' - X ω'| < δ := by
      filter_upwards [Metric.tendsto_nhds.mp hconvω' δ hδ] with j hj
      rwa [Real.dist_eq] at hj
    filter_upwards [hev, hev'] with j hj₁ hj₂
    have hFa : F (ψ j) a₀ ≤ F (ψ j) a := hFmono _ ha₀a
    have hFs : F (ψ j) s ≤ F (ψ j) b₀ := hFmono _ hb₀.le
    have e₁ : c * (F (ψ j) s - F (ψ j) a) ≤ c * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have e₃ : c * ((X.massOn {x | x ∈ W ∧ φ x < s}).toReal -
        (X.massOn {x | x ∈ W ∧ φ x < a}).toReal) ≤ c * δ :=
      mul_le_mul_of_nonneg_left hXa.le hc.le
    have t₁ := abs_sub_le (Rj j ω) (Xj (ψ j) ω') (R ω)
    have t₂ := abs_sub_le (Xj (ψ j) ω') (X ω') (R ω)
    have t₃ : |X ω' - R ω| = |R ω - X ω'| := abs_sub_comm _ _
    rw [Real.dist_eq]
    linarith [hestj j, hest]
  refine ⟨hA, fun K hK hKW hsK => ?_⟩
  intro ω
  obtain ⟨ω'', ⟨N₀, hN₀, hCN₀, hω''0⟩, ⟨N₁, -, hCN₁, hω''1⟩, -, -⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.testForm_smooth_cutoff P k U ω Wᶜ K hWo.isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.mpr hKW)
  have hω''W : tsupport (ω'' : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ W := by
    refine (closure_minimal ?_ hN₀.isClosed_compl).trans (compl_subset_comm.mp hCN₀)
    intro x hx hxN
    exact hx (hω''0 x hxN)
  have hsame : ∀ (Y S : CurrentOn U k), IsRestriction Y {x | x ∈ U ∧ φ x < s} S →
      S ω'' = S ω := by
    rintro Y S ⟨hAm, μ, v, -, hS⟩
    rw [hS ω, hS ω'']
    exact setIntegral_congr_fun hAm fun x hx =>
      congrArg (v x) (hω''1 x (hCN₁ (hsK ⟨hx.1, hx.2.le⟩)))
  have h := (hA ω'' hω''W).congr fun j => hsame _ _ (hRj j)
  rwa [hsame X R hR] at h
private theorem lipschitzPushforward_apply_eq : ∀ (P Q n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (X : CurrentOn U n) (S : CurrentOn V n) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), Differentiable ℝ f → IsLipschitzPushforward X f S → ∀ (ω : TestFormOn V n) (η : TestFormOn U n), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) n) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S ω = X η := by
  intro P Q n U V X S f hf hpush ω η hN
  obtain ⟨M, θ, ξ, L, hT, hX, hL, hS⟩ := hpush
  obtain ⟨N, -, hXN, hη⟩ := hN
  rw [hS, hX η, rectifiableCurrentIntegral]
  refine integral_congr_ae ?_
  have hspt : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), x ∈ X.support := by
    rw [ae_restrict_iff'₀ hT.nullMeasurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.rectifiable_support_null P n U X M θ ξ hT hX)] with x hx hxM
    by_contra hxX
    exact hx ⟨hxM, hxX⟩
  filter_upwards [hspt, hL, hT.orients] with x hxX hLx hor
  obtain ⟨τ, -, htan, hξ⟩ := hor
  have hτ : L x ∘ τ = fderiv ℝ f x ∘ τ := by
    funext i
    have hline : HasDerivAt (fun t : ℝ => x + t • τ i) (τ i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (τ i)).const_add x
    have hDf : HasDerivAt (fun t : ℝ => f (x + t • τ i)) (fderiv ℝ f x (τ i)) 0 :=
      (hf x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact (hLx _ htan (τ i) (Submodule.subset_span ⟨i, rfl⟩)).unique hDf
  rw [hη x (hXN hxX)]
  rcases hξ with hξ | hξ <;> simp [hξ, nVectorPushforward, hτ]
private theorem massOn_le_of_compatible : ∀ (P Q j : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (A : Set (EuclideanSpace ℝ (Fin P))) (Y : CurrentOn V j) (Z : CurrentOn U j) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (c : ℝ), IsOpen U → A ⊆ U → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ A)) → (∀ (ω : TestFormOn V j) (η : TestFormOn U j), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ A ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → Y ω = Z η) → 0 ≤ c → (∀ x, ‖fderiv ℝ f x‖ ≤ c) → ∀ W : Set (EuclideanSpace ℝ (Fin Q)), Y.massOn W ≤ ENNReal.ofReal (c ^ j) * Z.massOn (f ⁻¹' W ∩ U) := by
  intro P Q j U V A Y Z f c hU hAU hf hprop hcompat hc hDf W
  have hsmul : ∀ (t : ℝ) (β : Covector (EuclideanSpace ℝ (Fin P)) j),
      euclideanCovectorNorm (t • β) = |t| * euclideanCovectorNorm β := by
    intro t β
    simp only [euclideanCovectorNorm, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun I _ => by rw [mul_ite, mul_zero]
  apply sSup_le
  rintro _ ⟨ω, hω, rfl⟩
  change ENNReal.ofReal (Y ω) ≤ _
  obtain ⟨η, ζ, N, hN, hAN, hζ, hηζ, hηN, hηsupp⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm P Q j U V A f hU hAU hf hprop ω
  rw [hcompat ω η ⟨N, hN, hAN, hηN⟩]
  have hsupp : tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) ⊆ f ⁻¹' W ∩ U :=
    subset_inter (hηsupp.trans (preimage_mono hω.1)) η.property.2
  have hbound : ∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) ≤ c ^ j := by
    intro x
    rw [hηζ x, hsmul, abs_of_nonneg (hζ x).1]
    calc ζ x * euclideanCovectorNorm
          (((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x))
        ≤ euclideanCovectorNorm
          (((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap (fderiv ℝ f x)) :=
          mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (hζ x).2
      _ ≤ ‖fderiv ℝ f x‖ ^ j * euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)) :=
          DifferentialGeometry.Analysis.GeometricMeasure.Currents.euclideanCovectorNorm_pullback_le P Q j _ _
      _ ≤ c ^ j * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDf x) j) (hω.2 (f x))
            (euclideanCovectorNorm_nonneg _) (pow_nonneg hc j)
      _ = c ^ j := mul_one _
  rcases (pow_nonneg hc j).eq_or_lt with h0 | hpos
  · have hj : j ≠ 0 := by
      rintro rfl
      simp at h0
    have hc0 : c = 0 := (pow_eq_zero_iff hj).mp h0.symm
    have hη0 : η = 0 := by
      apply Subtype.ext
      funext x
      change (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x = 0
      have hpb0 : ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).compContinuousLinearMap
          (fderiv ℝ f x) = 0 := by
        ext v
        rw [norm_le_zero_iff.mp ((hDf x).trans hc0.le),
          ContinuousAlternatingMap.compContinuousLinearMap_apply,
          ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
        exact ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (f x)).map_coord_zero
          ⟨0, Nat.pos_of_ne_zero hj⟩ rfl
      rw [hηζ x, hpb0, smul_zero]
    rw [hη0, map_zero, ENNReal.ofReal_zero]
    exact zero_le
  · have hη₁ : ((c ^ j)⁻¹ • η : TestFormOn U j) ∈ massAdmissibleOn U j (f ⁻¹' W ∩ U) := by
      refine ⟨(tsupport_smul_subset_right (fun _ => (c ^ j)⁻¹)
        (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j)).trans hsupp, fun x => ?_⟩
      change euclideanCovectorNorm ((c ^ j)⁻¹ • (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x) ≤ 1
      rw [hsmul, abs_of_pos (inv_pos.mpr hpos)]
      calc (c ^ j)⁻¹ * euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) x)
          ≤ (c ^ j)⁻¹ * c ^ j := mul_le_mul_of_nonneg_left (hbound x) (inv_nonneg.mpr hpos.le)
        _ = 1 := inv_mul_cancel₀ hpos.ne'
    rw [← smul_inv_smul₀ hpos.ne' η, map_smul, smul_eq_mul,
      ENNReal.ofReal_mul (pow_nonneg hc j)]
    gcongr
    exact Z.le_massOn hη₁
private theorem boundary_apply_eq_of_compatible : ∀ (P Q k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))) (X : CurrentOn U (k + 1)) (S : CurrentOn V (k + 1)) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ (ω : TestFormOn V (k + 1)) (η : TestFormOn U (k + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (k + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) (k + 1)) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S ω = X η) → ∀ (ω : TestFormOn V k) (η : TestFormOn U k), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S.boundary ω = X.boundary η := by
  intro P Q k U V X S f hf hS ω η ⟨N, hN, hXN, hηN⟩
  rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply]
  refine hS _ _ ⟨N, hN, hXN, fun x hx => ?_⟩
  change extDeriv (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x =
    (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)
  have hloc : (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) =ᶠ[𝓝 x] fun y =>
      ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f y)).compContinuousLinearMap (fderiv ℝ f y) :=
    Filter.eventually_of_mem (hN.mem_nhds hx) hηN
  rw [hloc.extDeriv_eq]
  exact extDeriv_pullback (ω.property.1.1.differentiable (by simp)).differentiableAt
    hf.contDiffAt (by simp)
theorem smooth_pushforward : ∀ (P Q k : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (V : Set (EuclideanSpace ℝ (Fin Q))), IsOpen U → IsOpen V → ∀ (X : CurrentOn U (k + 1)) (f : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)), IsIntegerMultiplicity X → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → MapsTo f U V → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → K ⊆ V → IsCompact (f ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn V (k + 1), IsIntegerMultiplicity S ∧ (∀ (ω : TestFormOn V (k + 1)) (η : TestFormOn U (k + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) (k + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) (k + 1)) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S ω = X η) ∧ (∀ (ω : TestFormOn V k) (η : TestFormOn U k), (∃ N : Set (EuclideanSpace ℝ (Fin P)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)) → S.boundary ω = X.boundary η) ∧ ∀ c : ℝ, 0 ≤ c → (∀ x, ‖fderiv ℝ f x‖ ≤ c) → ∀ W : Set (EuclideanSpace ℝ (Fin Q)), S.massOn W ≤ ENNReal.ofReal (c ^ (k + 1)) * X.massOn (f ⁻¹' W ∩ U) ∧ S.boundary.massOn W ≤ ENNReal.ofReal (c ^ k) * X.boundary.massOn (f ⁻¹' W ∩ U) := by
  intro P Q k U V hU hV X f hX hf hfUV hprop
  obtain ⟨S, hSX, hS⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.lipschitz_pushforward_isIntegerMultiplicity P Q (k + 1) U V hU hV X f hX
    (hf.of_le (m := 1) (by exact_mod_cast le_top)).locallyLipschitz.locallyLipschitzOn hfUV hprop
  have h₁ := lipschitzPushforward_apply_eq P Q (k + 1) U V X S f
    (hf.differentiable (by simp)) hSX
  have h₂ := boundary_apply_eq_of_compatible P Q k U V X S f hf h₁
  exact ⟨S, hS, h₁, h₂, fun c hc hDf W =>
    ⟨massOn_le_of_compatible P Q (k + 1) U V X.support S X f c hU
        X.support_subset_domain hf hprop h₁ hc hDf W,
      massOn_le_of_compatible P Q k U V X.support S.boundary X.boundary f c hU
        X.support_subset_domain hf hprop h₂ hc hDf W⟩⟩

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

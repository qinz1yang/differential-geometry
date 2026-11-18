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

private theorem apply_eq_zero_of_disjoint_support :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (ω : TestFormOn U n),
      Disjoint (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) T.support → T ω = 0 := by
  intro P n U T ω hdisj
  have hKc : IsCompact (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) := ω.property.1.2
  have hKU : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ U := ω.property.2
  have hKZ : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆
      ⋃ W : {W : Set (EuclideanSpace ℝ (Fin P)) // IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
        T.VanishesOn W}, (W : Set (EuclideanSpace ℝ (Fin P))) := by
    intro x hx
    have hxZ : x ∈ T.zeroRegion := by
      by_contra h
      exact Set.disjoint_left.1 hdisj hx ⟨hKU hx, h⟩
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.1 hxZ
    have hW' : IsOpen W ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧ T.VanishesOn W :=
      ⟨hW.1.1, hW.1.2.1, hW.1.2.2, hW.2⟩
    exact Set.mem_iUnion.2 ⟨⟨W, hW'⟩, hxW⟩
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover _ (fun W => W.2.1) hKZ
  have hcov : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆
      ⋃ i : t, ((i : {W : Set (EuclideanSpace ℝ (Fin P)) // IsOpen W ∧ IsCompact (closure W) ∧
        closure W ⊆ U ∧ T.VanishesOn W}) : Set (EuclideanSpace ℝ (Fin P))) := by
    intro x hx
    obtain ⟨W, hWt, hxW⟩ := Set.mem_iUnion₂.1 (ht hx)
    exact Set.mem_iUnion.2 ⟨⟨W, hWt⟩, hxW⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin P))) hKc.isClosed _ (fun i => i.1.2.1) hcov
  have hfs : ∀ i, ContDiff ℝ _ (f i : EuclideanSpace ℝ (Fin P) → ℝ) :=
    fun i => contMDiff_iff_contDiff.1 (f i).contMDiff
  have hsm : ∀ i, ContDiff ℝ _ (fun x => f i x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) :=
    fun i => (hfs i).smul ω.property.1.1
  have hcs : ∀ i, HasCompactSupport (fun x => f i x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) :=
    fun i => hKc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right (fun x => f i x) _)
  have hsU : ∀ i, tsupport (fun x => f i x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ⊆ U :=
    fun i => (tsupport_smul_subset_right (fun x => f i x) _).trans hKU
  let η : t → TestFormOn U n := fun i =>
    ⟨fun x => f i x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x, ⟨⟨hsm i, hcs i⟩, hsU i⟩⟩
  have hη : ∀ i, T (η i) = 0 := fun i =>
    i.1.2.2.2.2 (η i) ((tsupport_smul_subset_left (fun x => f i x) _).trans (hf i))
  have hsum : ω = ∑ i, η i := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    change (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x =
      ∑ i, f i x • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x
    rw [← Finset.sum_smul]
    by_cases hx : x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)
    · rw [← finsum_eq_sum_of_fintype, f.sum_eq_one hx, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  change T.toAlgebraicCurrent ω = 0
  rw [hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ => hη i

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
private def slicingHypothesis : Prop := (∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∃ S : ℝ → CurrentOn U m, (∀ t, IsSlice T f t (S t)) ∧ (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧ (IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerMultiplicity (S t)) ∧ ∀ W, IsOpen W → W ⊆ U → ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) → ∀ a b : ℝ, a < b → ∀ R : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W)

private def isoperimetricHypothesis : Prop := (∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c : ℝ≥0, ∀ T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 2 + ℓ)))) (m + 1), IsIntegerMultiplicity T → IsCompact T.support → T.boundary = 0 → ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 2 + ℓ)))) (m + 2), IsIntegerMultiplicity R ∧ IsCompact R.support ∧ R.boundary = T ∧ R.mass ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ c * T.mass)

private theorem positive_density_filling
    (P m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P)))
    (S : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
    (AB : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1))
    (F : EuclideanSpace ℝ (Fin P) → ℝ → ℝ)
    (hFdef : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), F x r = (μ (ball x r)).toReal ^ (((m + 1 : ℕ) : ℝ)⁻¹))
    (hSsupp : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), (S x r).support ⊆ sphere x r)
    (hSeq : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), S x r = (AB x r).boundary)
    (hIsoP : ∀ m' : ℕ, m = m' + 1 → ∃ c₁ : ℝ≥0,
      ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 1),
      IsIntegerMultiplicity Z → IsCompact Z.support → Z.boundary = 0 →
      ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 2), IsIntegerMultiplicity R ∧
        IsCompact R.support ∧ R.boundary = Z ∧
        R.mass ^ (((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) ≤ c₁ * Z.mass)
    (hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r →
      ∃ Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
        (∀ y ∈ ball x (2 * r), Φ =ᶠ[𝓝 y] id) ∧ (∀ y, Φ y ∈ ball x (3 * r)) ∧
        (∀ y, ‖fderiv ℝ Φ y‖ ≤ C) ∧ (∀ y, 3 * r < dist y x → Φ =ᶠ[𝓝 y] fun _ => x))
    (hF2 : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ₁ θ₂ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (N : Set (EuclideanSpace ℝ (Fin P))), IsOpen N →
      X.support ⊆ N → (∀ y ∈ N, (θ₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y =
        (θ₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) → X θ₁ = X θ₂)
    (hZD : ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0, IsIntegerMultiplicity Z → Z.mass < 1 → Z = 0)
    (hmass_zero : ∀ {k : ℕ} (W : Set (EuclideanSpace ℝ (Fin P))),
      (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k).massOn W = 0)
    [IsFiniteMeasure μ] :
∃ κ : ℝ, 0 < κ ∧ ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r → IsIntegerMultiplicity (S x r) →
      (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m) →
      ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ θ, Sr.boundary θ = (AB x r).boundary θ) ∧
        (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
          Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x (3 * r)) →
            Sr θ = 0) ∧
        Sr.mass ≤ 2⁻¹ * μ (ball x r) := by
  have pullSmooth : ∀ {k : ℕ} (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) := by
    intro k Φ ω hΦ hω
    have hexp : (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) = fun y =>
        ∑ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate
          ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I •
            wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) := by
      funext y
      exact DifferentialGeometry.Analysis.GeometricMeasure.Currents.covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k _
    rw [hexp]
    refine ContDiff.sum fun I _ => ?_
    suffices hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => euclideanCovectorCoordinate
        ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I) from hc.smul contDiff_const
    have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ Φ y) :=
      hΦ.fderiv_right (by simp)
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y =>
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ (fun _ => fderiv ℝ Φ y)) :=
      (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => hD)
    let L : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => L (ω (Φ y))) :=
      L.contDiff.comp (hω.comp hΦ)
    have h3 := h1.clm_apply h2
    have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ
      (fun j => EuclideanSpace.single (I j) (1 : ℝ))).contDiff.comp h3
    convert h4 using 1
    funext y
    rfl
  have hSsph := hSsupp
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    refine ⟨1 / 2, by norm_num, fun x r hr him hmass => ⟨0, fun θ => ?_, fun θ _ => rfl, ?_⟩⟩
    · have hlt : (S x r).mass < 1 := by
        refine hmass.trans_lt ?_
        rw [pow_zero, mul_one, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by norm_num)
      have hS0 : S x r = 0 := hZD (S x r) him hlt
      rw [← hSeq, hS0]
      rfl
    · rw [show (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (0 + 1)).mass = 0 from
        hmass_zero (k := 0 + 1) univ]
      exact bot_le
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c₁, hc₁⟩ := hIsoP m' rfl
    obtain ⟨CΦ, hCΦ0, hΦ⟩ := hcomp
    set κ : ℝ := 1 / (4 * (CΦ + 1) ^ (m' + 2) * ((c₁ : ℝ) + 1)) with hκdef
    have hκpos : 0 < κ := by positivity
    refine ⟨κ, hκpos, fun x r hr him hmass => ?_⟩
    set Z := S x r with hZdef
    have hZb : Z.boundary = 0 := by
      rw [hZdef, hSeq]; exact CurrentOn.boundary_boundary _
    have hZsupp : Z.support ⊆ sphere x r := hSsph x r
    have hZcl : IsClosed Z.support := by
      have h : Z.support = Z.zeroRegionᶜ := by
        ext y; simp [CurrentOn.support]
      rw [h]; exact Z.isOpen_zeroRegion.isClosed_compl
    have hZcpt : IsCompact Z.support := (isCompact_sphere x r).of_isClosed_subset hZcl hZsupp
    obtain ⟨S', hS'im, hS'cpt, hS'b, hS'mass⟩ := hc₁ Z him hZcpt hZb
    obtain ⟨Φ, hΦs, hΦid, hΦball, hΦd, hΦfar⟩ := hΦ x r hr
    obtain ⟨Sr, -, hSrval, hSrbval, hSrmass⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.smooth_pushforward P P (m' + 1) univ univ
      isOpen_univ isOpen_univ S' Φ hS'im hΦs (mapsTo_univ _ _)
      (fun K hK _ => hS'cpt.inter_left (hK.isClosed.preimage hΦs.continuous))
    refine ⟨Sr, fun θ => ?_, fun θ hθ => ?_, ?_⟩
    · have hpbs := pullSmooth (k := m' + 1) Φ (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1)) hΦs θ.property.1.1
      have hpbc : HasCompactSupport (fun y => ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1))
          (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) := by
        refine HasCompactSupport.intro (isCompact_closedBall x (3 * r)) fun y hy => ?_
        have hfar : 3 * r < dist y x := by
          rw [mem_closedBall, not_le] at hy; exact hy
        have hd0 : fderiv ℝ Φ y = 0 := by
          rw [(hΦfar y hfar).fderiv_eq]; exact fderiv_const_apply x
        rw [hd0]
        ext v
        simp
      let η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 1) := ⟨_, ⟨hpbs, hpbc⟩, subset_univ _⟩
      have h1 := hSrbval θ η ⟨univ, isOpen_univ, subset_univ _, fun y _ => rfl⟩
      have h2 : S'.boundary η = Z η := congrArg (fun T => T η) hS'b
      have h3 : Z η = Z θ := by
        apply hF2 Z η θ (ball x (2 * r)) isOpen_ball
        · refine hZsupp.trans fun y hy => ?_
          rw [mem_sphere] at hy
          rw [mem_ball, hy]
          linarith
        · intro y hy
          have hev := hΦid y hy
          have hΦy : Φ y = y := hev.eq_of_nhds
          have hdy : fderiv ℝ Φ y = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P)) := by
            rw [hev.fderiv_eq]; exact fderiv_id
          change ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1)) (Φ y)).compContinuousLinearMap
            (fderiv ℝ Φ y) = (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1)) y
          rw [hΦy, hdy]
          ext v
          simp
      rw [h1, h2, h3, hZdef, hSeq]
    · have h := hSrval θ 0 ⟨univ, isOpen_univ, subset_univ _, fun y _ => by
        have hy : (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1 + 1)) (Φ y) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h =>
            Set.disjoint_left.1 hθ h (ball_subset_closedBall (hΦball y)))
        change (0 : Covector (EuclideanSpace ℝ (Fin P)) (m' + 1 + 1)) =
          ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m' + 1 + 1)) (Φ y)).compContinuousLinearMap
            (fderiv ℝ Φ y)
        rw [hy]
        ext v
        simp⟩
      rw [h]
      exact map_zero S'.toAlgebraicCurrent
    · have hm1 : Sr.mass ≤ ENNReal.ofReal (CΦ ^ (m' + 2)) * S'.mass := by
        have h := (hSrmass CΦ hCΦ0 hΦd univ).1
        rw [preimage_univ, inter_univ] at h
        exact h
      set f : ℝ := (μ (ball x r)).toReal with hfdef
      have hf0 : 0 ≤ f := ENNReal.toReal_nonneg
      set y₁ : ℝ := (c₁ : ℝ) * κ with hy₁def
      have hc₁0 : (0 : ℝ) ≤ c₁ := c₁.coe_nonneg
      have hy₁0 : 0 ≤ y₁ := by positivity
      have hApos : 0 < (CΦ + 1) ^ (m' + 2) := by positivity
      have hA1 : 1 ≤ (CΦ + 1) ^ (m' + 2) := one_le_pow₀ (by linarith)
      have hkap : ((c₁ : ℝ) + 1) * κ = 1 / (4 * (CΦ + 1) ^ (m' + 2)) := by
        rw [hκdef]; field_simp
      have hy₁le : y₁ ≤ ((c₁ : ℝ) + 1) * κ := by
        rw [hy₁def]; exact mul_le_mul_of_nonneg_right (by linarith) hκpos.le
      have hy₁1 : y₁ ≤ 1 := by
        refine hy₁le.trans ?_
        rw [hkap, div_le_one (by positivity)]
        linarith
      have hprod : CΦ ^ (m' + 2) * y₁ ≤ 1 / 4 := by
        calc CΦ ^ (m' + 2) * y₁ ≤ (CΦ + 1) ^ (m' + 2) * (((c₁ : ℝ) + 1) * κ) :=
              mul_le_mul (pow_le_pow_left₀ hCΦ0 (by linarith) _) hy₁le hy₁0 hApos.le
          _ = 1 / 4 := by rw [hkap]; field_simp
      have hFpow' : F x r ^ (m' + 1) = f ^ (((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
        rw [hFdef x r]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hf0, inv_mul_eq_div]
      have hS'le : S'.mass ≤ ENNReal.ofReal (y₁ * f) := by
        by_contra hgt
        push Not at hgt
        set q : ℝ := ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) with hqdef
        have hq0 : 0 < q := by positivity
        have hq1 : q ≤ 1 := by
          rw [hqdef, div_le_one (by positivity)]; push_cast; linarith
        have h1 : ENNReal.ofReal (y₁ * f) ^ q < S'.mass ^ q := ENNReal.rpow_lt_rpow hgt hq0
        have h2 : S'.mass ^ q ≤ ENNReal.ofReal (y₁ * F x r ^ (m' + 1)) := by
          refine hS'mass.trans ?_
          calc (c₁ : ℝ≥0∞) * Z.mass ≤ (c₁ : ℝ≥0∞) * ENNReal.ofReal (κ * F x r ^ (m' + 1)) :=
                by gcongr
            _ = ENNReal.ofReal (y₁ * F x r ^ (m' + 1)) := by
                rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul hc₁0, hy₁def, mul_assoc]
        have h3 : ENNReal.ofReal (y₁ * F x r ^ (m' + 1)) ≤ ENNReal.ofReal (y₁ * f) ^ q := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.mul_rpow hy₁0 hf0, hFpow']
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hf0 _)
          rcases hy₁0.eq_or_lt with h0 | hpos
          · rw [← h0, Real.zero_rpow hq0.ne']
          · calc y₁ = y₁ ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ y₁ ^ q := Real.rpow_le_rpow_of_exponent_ge hpos hy₁1 hq1
        exact absurd (h3.trans_lt (h1.trans_le h2)) (lt_irrefl _)
      calc Sr.mass ≤ ENNReal.ofReal (CΦ ^ (m' + 2)) * S'.mass := hm1
        _ ≤ ENNReal.ofReal (CΦ ^ (m' + 2)) * ENNReal.ofReal (y₁ * f) := by gcongr
        _ = ENNReal.ofReal (CΦ ^ (m' + 2) * (y₁ * f)) := (ENNReal.ofReal_mul (by positivity)).symm
        _ ≤ ENNReal.ofReal (2⁻¹ * f) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hf0
            linarith
        _ = 2⁻¹ * μ (ball x r) := by
            rw [ENNReal.ofReal_mul (by norm_num), hfdef, ENNReal.ofReal_toReal (measure_ne_top μ _),
              ENNReal.ofReal_inv_of_pos (by norm_num)]
            norm_num

private theorem positive_density_final
    (P m : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P)))
    (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1))
    (S : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
    (AB : EuclideanSpace ℝ (Fin P) → ℝ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1))
    (F : EuclideanSpace ℝ (Fin P) → ℝ → ℝ)
    (κ : ℝ) (hκ : 0 < κ)
    (hDκ : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r → IsIntegerMultiplicity (S x r) →
      (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m) →
      ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ θ, Sr.boundary θ = (AB x r).boundary θ) ∧
        (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
          Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x (3 * r)) →
            Sr θ = 0) ∧
        Sr.mass ≤ 2⁻¹ * μ (ball x r))
    (euclNormLe : ∀ {k : ℕ} (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm α ≤ Real.sqrt (Fintype.card (Fin k → Fin P)) * ‖α‖)
    (hμuniv : μ univ = T.mass)
    (hμres : ∀ (A : Set (EuclideanSpace ℝ (Fin P))), MeasurableSet A →
      ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), IsRestriction T A S)
    (hAB : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      IsRestriction T {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} (AB x r))
    (μ' : Measure (EuclideanSpace ℝ (Fin P)))
    (v' : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) (m + 1))
    (hresval : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → ∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        R θ = ∫ y in A, v' y ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ')
    (hresmass : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → R.mass = μ A)
    (hsmul : ∀ {k : ℕ} (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α)
    (habs : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (C : ℝ), X.mass ≠ ∞ →
      (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ≤ C) →
      |X θ| ≤ X.mass.toReal * C)
    (hC : ∀ (x : EuclideanSpace ℝ (Fin P)) (κ δ : ℝ), 0 < κ → 0 < δ →
      (μ (ball x δ)).toReal < (κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1) →
      ∃ r ∈ Ioo 0 δ, IsIntegerMultiplicity (S x r) ∧ μ (sphere x r) = 0 ∧
        (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m))
    (hrep : IsMeasureRepresentation T μ' v')
    (hballSet : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} = ball x r)
    [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := by
  have hcone : ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), ∃ L : ℝ, 0 ≤ L ∧
      ∀ (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (x : EuclideanSpace ℝ (Fin P)) (R K : ℝ),
      0 < R → 0 ≤ K → Z.boundary = 0 →
      (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x R) → Z θ = 0) →
      (∀ (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (C : ℝ),
        (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ C) →
          |Z θ| ≤ K * C) →
      |Z ω| ≤ K * L * R := by
    intro ω
    set ωf : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1) := (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) with hωf
    have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ωf := ω.property.1.1
    have hωc : HasCompactSupport ωf := ω.property.1.2
    obtain ⟨C₁, hC₁⟩ := (hωs.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.fderiv (𝕜 := ℝ) hωc)
    have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
    have hlip : ∀ y y', ‖ωf y - ωf y'‖ ≤ C₁ * ‖y - y'‖ := by
      intro y y'
      exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => (hωs.differentiable (by simp)).differentiableAt) (fun z _ => hC₁ z)
        (mem_univ y') (mem_univ y)
    set N : ℝ := Real.sqrt (Fintype.card (Fin (m + 1) → Fin P)) with hN
    have hN0 : 0 ≤ N := Real.sqrt_nonneg _
    refine ⟨2 * (N * C₁), by positivity, ?_⟩
    intro Z x R K hR hK hZb hZv hZm
    set α : Covector (EuclideanSpace ℝ (Fin P)) (m + 1) := ωf x with hα
    let L0 : EuclideanSpace ℝ (Fin P) →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) m := (((m : ℝ) + 1)⁻¹ • α).curryLeft
    let η₀ : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := fun y => L0 y - L0 x
    have hη₀d : ∀ y, HasFDerivAt η₀ L0 y := fun y => L0.hasFDerivAt.sub_const (L0 x)
    have hη₀s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η₀ := L0.contDiff.sub contDiff_const
    have hη₀ext : ∀ y, extDeriv η₀ y = α := by
      intro y
      rw [extDeriv, (hη₀d y).fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 1)⁻¹ = 1 := by
        push_cast
        exact mul_inv_cancel₀ (by positivity)
      rw [this, one_smul]
    let χ : ContDiffBump x := ⟨2 * R, 3 * R, by positivity, by linarith⟩
    let β : EuclideanForm (EuclideanSpace ℝ (Fin P)) m := fun y => χ y • η₀ y
    have hβs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β := χ.contDiff.smul hη₀s
    have hβc : HasCompactSupport β := χ.hasCompactSupport.smul_right
    let βT : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m := ⟨β, ⟨hβs, hβc⟩, subset_univ _⟩
    have hdβ : ∀ y ∈ ball x (2 * R), extDeriv β y = α := by
      intro y hy
      have h : β =ᶠ[𝓝 y] η₀ := by
        filter_upwards [isOpen_ball.mem_nhds hy] with z hz
        have : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
        simp [β, this]
      rw [h.extDeriv_eq, hη₀ext]
    have hZd : Z (extDerivTestOn univ m βT) = 0 := by
      have h := congrArg (fun S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m => S βT) hZb
      simpa using h
    let θT : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) := ω - extDerivTestOn univ m βT
    have hθval : ∀ y ∈ ball x (2 * R), (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y = ωf y - α := by
      intro y hy
      change ωf y - extDeriv β y = ωf y - α
      rw [hdβ y hy]
    have hZθ : Z ω = Z θT := by
      have h := map_sub Z.toAlgebraicCurrent ω (extDerivTestOn univ m βT)
      change Z ω = Z.toAlgebraicCurrent (ω - extDerivTestOn univ m βT)
      rw [h]
      change Z ω = Z ω - Z (extDerivTestOn univ m βT)
      rw [hZd, sub_zero]
    let ψ : ContDiffBump x := ⟨3 / 2 * R, 2 * R, by positivity, by linarith⟩
    let θ'f : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1) :=
      fun y => ψ y • (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y
    have hθ's : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ'f := ψ.contDiff.smul θT.property.1.1
    have hθ'c : HasCompactSupport θ'f := ψ.hasCompactSupport.smul_right
    let θ'T : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) := ⟨θ'f, ⟨hθ's, hθ'c⟩, subset_univ _⟩
    have hZθ' : Z θT = Z θ'T := by
      have hdiff : Z (θT - θ'T) = 0 := by
        apply hZv
        have hsub : tsupport ((θT - θ'T : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) ⊆ (ball x (3 / 2 * R))ᶜ := by
          apply closure_minimal _ isOpen_ball.isClosed_compl
          intro y hy hyb
          apply hy
          have h1 : ψ y = 1 := ψ.one_of_mem_closedBall (ball_subset_closedBall hyb)
          change (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y - ψ y • (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y = 0
          rw [h1, one_smul, sub_self]
        refine Disjoint.mono_left hsub ?_
        rw [disjoint_compl_left_iff_subset]
        exact closedBall_subset_ball (by linarith)
      have h := map_sub Z.toAlgebraicCurrent θT θ'T
      change Z.toAlgebraicCurrent (θT - θ'T) = 0 at hdiff
      rw [h] at hdiff
      change Z θT - Z θ'T = 0 at hdiff
      linarith
    have hbound : ∀ y, euclideanCovectorNorm (θ'f y) ≤ 2 * R * (N * C₁) := by
      intro y
      change euclideanCovectorNorm (ψ y • (θT : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ _
      rw [hsmul]
      by_cases hy : y ∈ ball x (2 * R)
      · rw [hθval y hy, abs_of_nonneg ψ.nonneg]
        have h1 : euclideanCovectorNorm (ωf y - α) ≤ N * (C₁ * ‖y - x‖) :=
          (euclNormLe _).trans (mul_le_mul_of_nonneg_left (hlip y x) hN0)
        have h2 : ‖y - x‖ < 2 * R := by rwa [mem_ball, dist_eq_norm] at hy
        have h3 : euclideanCovectorNorm (ωf y - α) ≤ 2 * R * (N * C₁) := by
          refine h1.trans ?_
          have : N * (C₁ * ‖y - x‖) = (N * C₁) * ‖y - x‖ := by ring
          rw [this, mul_comm (2 * R)]
          exact mul_le_mul_of_nonneg_left h2.le (by positivity)
        calc ψ y * euclideanCovectorNorm (ωf y - α) ≤ 1 * euclideanCovectorNorm (ωf y - α) :=
              mul_le_mul_of_nonneg_right ψ.le_one (euclideanCovectorNorm_nonneg _)
          _ ≤ 2 * R * (N * C₁) := by rw [one_mul]; exact h3
      · have h0 : ψ y = 0 := by
          by_contra h
          have : y ∈ Function.support ψ := h
          rw [ψ.support_eq] at this
          exact hy this
        rw [h0, abs_zero, zero_mul]
        positivity
    calc |Z ω| = |Z θ'T| := by rw [hZθ, hZθ']
      _ ≤ K * (2 * R * (N * C₁)) := hZm θ'T _ hbound
      _ = K * (2 * (N * C₁)) * R := by ring
  set c' : ℝ := κ / (4 * 2 ^ m * ((m : ℝ) + 1)) with hc'
  have hc'pos : 0 < c' := by positivity
  set ωN : ℝ≥0∞ := MeasureTheory.realUnitBallVolume ((m + 1 : ℕ) : ℝ) (by positivity) with hωN
  have hωN0 : ωN ≠ 0 := (MeasureTheory.realUnitBallVolume_pos (by positivity)).ne'
  have hωNtop : ωN ≠ ∞ := MeasureTheory.realUnitBallVolume_ne_top _ (by positivity)
  set ε₀ : ℝ≥0∞ := ENNReal.ofReal (c' ^ (m + 1)) / ωN with hε₀
  have hε₀pos : 0 < ε₀ := ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' hωNtop
  set A₀ : Set (EuclideanSpace ℝ (Fin P)) :=
    {x | dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x < ε₀} with hA₀def
  have hsmallball : ∀ x ∈ A₀, ∀ δ₀ > 0, ∃ δ ∈ Ioo 0 δ₀,
      (μ (ball x δ)).toReal < (κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1) := by
    intro x hx δ₀ hδ₀
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), MeasureTheory.dimensionalDensityQuotient
        μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x r < ε₀ :=
      eventually_lt_of_limsup_lt hx (by isBoundedDefault)
    have hev2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀
    obtain ⟨δ, hδq, hδI⟩ := (hev.and hev2).exists
    refine ⟨δ, hδI, ?_⟩
    have hδ0 : 0 < δ := hδI.1
    unfold MeasureTheory.dimensionalDensityQuotient at hδq
    rw [Measure.toOuterMeasure_apply, univ_inter] at hδq
    have hpowne : ENNReal.ofReal δ ^ (((m + 1 : ℕ) : ℝ)) ≠ 0 := by
      rw [ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity)]
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hpowtop : ENNReal.ofReal δ ^ (((m + 1 : ℕ) : ℝ)) ≠ ∞ := by
      rw [ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity)]
      exact ENNReal.ofReal_ne_top
    rw [ENNReal.div_lt_iff (Or.inl (mul_ne_zero hωN0 hpowne))
      (Or.inl (ENNReal.mul_ne_top hωNtop hpowtop))] at hδq
    have heq : ε₀ * (ωN * ENNReal.ofReal δ ^ (((m + 1 : ℕ) : ℝ))) =
        ENNReal.ofReal ((κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1)) := by
      rw [hε₀, ← mul_assoc, ENNReal.div_mul_cancel hωN0 hωNtop,
        ENNReal.ofReal_rpow_of_nonneg hδ0.le (by positivity), Real.rpow_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      congr 2
      rw [hc', div_mul_eq_mul_div]
    rw [heq] at hδq
    have hlt := (measure_mono (μ := μ) ball_subset_closedBall).trans_lt hδq
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).2 hlt |>.trans_le
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  let fadm : EuclideanSpace ℝ (Fin P) → Set ℝ := fun x => {r | 0 < r ∧ μ (sphere x r) = 0 ∧
    ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
      (∀ θ, Sr.boundary θ = (AB x r).boundary θ) ∧
      (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1))) (closedBall x (3 * r)) →
          Sr θ = 0) ∧
      Sr.mass ≤ 2⁻¹ * μ (ball x r)}
  have hfadm : ∀ x ∈ A₀, ∀ δ > 0, (fadm x ∩ Ioo 0 δ).Nonempty := by
    intro x hx δ₀ hδ₀
    obtain ⟨δ, hδI, hδs⟩ := hsmallball x hx δ₀ hδ₀
    obtain ⟨r, hrI, him, hsp, hmass⟩ := hC x κ δ hκ hδI.1 hδs
    obtain ⟨Sr, h1, h2, h3⟩ := hDκ x r hrI.1 him hmass
    exact ⟨r, ⟨hrI.1, hsp, Sr, h1, h2, h3⟩, hrI.1, hrI.2.trans hδI.2⟩
  have hA₀ : μ A₀ = 0 := by
    by_contra hne
    set a : ℝ≥0∞ := μ A₀ with ha
    have hatop : a ≠ ∞ := ne_top_of_le_ne_top (measure_ne_top μ univ) (measure_mono (subset_univ _))
    have hapos : 0 < a.toReal := ENNReal.toReal_pos hne hatop
    have haU : a.toReal ≤ (μ univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
    have hkey : ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ 1) →
        T ω ≤ (μ univ).toReal - a.toReal / 2 := by
      intro ω hω1
      obtain ⟨L, hL0, hL⟩ := hcone ω
      have hint : Integrable (fun y => v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y)) μ' :=
        (hrep ω).1
      have hl : ∀ l : ℕ, T ω ≤ (μ univ).toReal - a.toReal / 2 +
          9 / 2 * L * (μ univ).toReal * (1 / ((l : ℝ) + 1)) := by
        intro l
        have hRpos : (0 : ℝ) < 1 / ((l : ℝ) + 1) := by positivity
        obtain ⟨t, rr, htc, -, htr, htnull, htdisj⟩ :=
          Besicovitch.exists_disjoint_closedBall_covering_ae μ fadm A₀ hfadm
            (fun _ => 1 / ((l : ℝ) + 1)) (fun _ _ => hRpos)
        have hSx : ∀ i : t, ∃ Sr : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
            (∀ θ, Sr.boundary θ = (AB (i : EuclideanSpace ℝ (Fin P)) (rr i)).boundary θ) ∧
            (∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
              Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)))
                (closedBall (i : EuclideanSpace ℝ (Fin P)) (3 * rr i)) → Sr θ = 0) ∧
            Sr.mass ≤ 2⁻¹ * μ (ball (i : EuclideanSpace ℝ (Fin P)) (rr i)) := fun i => (htr i i.2).1.2.2
        choose SS hSSb hSSv hSSm using hSx
        have : Countable t := htc.to_subtype
        have hBm : ∀ i : t, MeasurableSet (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i)) :=
          fun i => measurableSet_closedBall
        have hBd : Pairwise (Function.onFun Disjoint fun i : t => closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i)) :=
          fun i j hij => htdisj i.2 j.2 (fun h => hij (Subtype.ext h))
        set U : Set (EuclideanSpace ℝ (Fin P)) := ⋃ i : t, closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i) with hUdef
        have hUm : MeasurableSet U := MeasurableSet.iUnion hBm
        have hAU : a ≤ μ U := by
          have hU' : (⋃ x ∈ t, closedBall x (rr x)) = U := Set.biUnion_eq_iUnion _ _
          rw [hU'] at htnull
          calc a = μ A₀ := rfl
            _ ≤ μ (A₀ \ U ∪ U) := measure_mono (fun y hy => by
                by_cases hyU : y ∈ U
                · exact Or.inr hyU
                · exact Or.inl ⟨hy, hyU⟩)
            _ ≤ μ (A₀ \ U) + μ U := measure_union_le _ _
            _ = μ U := by rw [htnull, zero_add]
        have hTω : T ω = ∫ y in Uᶜ, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' +
            ∫ y in U, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' := by
          rw [(hrep ω).2]
          exact (integral_add_compl hUm hint).symm.trans (add_comm _ _)
        have hsum : HasSum (fun i : t => ∫ y in closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i),
            v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ')
            (∫ y in U, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ') :=
          hasSum_integral_iUnion hBm hBd hint.integrableOn
        obtain ⟨Rc, hRc⟩ := hμres Uᶜ hUm.compl
        have hcompl : ∫ y in Uᶜ, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
            (μ Uᶜ).toReal := by
          rw [← hresval _ _ hRc ω]
          have h := habs Rc ω 1 (by rw [hresmass _ _ hRc]; exact measure_ne_top μ _) hω1
          rw [hresmass _ _ hRc, mul_one] at h
          exact (le_abs_self _).trans h
        set cl : ℝ := 9 / 2 * L * (1 / ((l : ℝ) + 1)) with hcl
        have hcl0 : 0 ≤ cl := by positivity
        have hball : ∀ i : t, ∫ y in closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i),
            v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
              (2⁻¹ + cl) * (μ (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i))).toReal := by
          rintro ⟨x, hxt⟩
          have hr := htr x hxt
          obtain ⟨⟨hr0, hsp, -⟩, -, hrl⟩ := hr
          change ∫ y in closedBall x (rr x), v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
            (2⁻¹ + cl) * (μ (closedBall x (rr x))).toReal
          have hcb : ∫ y in closedBall x (rr x), v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' =
              AB x (rr x) ω := by
            rw [hresval _ _ (hAB x (rr x)) ω, hballSet]
            obtain ⟨Rs, hRs⟩ := hμres (sphere x (rr x)) isClosed_sphere.measurableSet
            have hs0 : ∫ y in sphere x (rr x), v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ'
                = 0 := by
              rw [← hresval _ _ hRs ω]
              have h := habs Rs ω 1 (by rw [hresmass _ _ hRs]; exact measure_ne_top μ _) hω1
              rw [hresmass _ _ hRs, hsp, ENNReal.toReal_zero, zero_mul] at h
              exact abs_nonpos_iff.1 h
            have hdisj : Disjoint (ball x (rr x)) (sphere x (rr x)) :=
              Set.disjoint_left.2 fun y h1 h2 => by
                rw [mem_ball] at h1; rw [mem_sphere] at h2; linarith
            rw [← ball_union_sphere, setIntegral_union hdisj isClosed_sphere.measurableSet
              hint.integrableOn hint.integrableOn, hs0, add_zero]
          set Sx := SS ⟨x, hxt⟩ with hSxdef
          set Ax := AB x (rr x) with hAxdef
          let Zx : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1) :=
            ⟨Sx.toAlgebraicCurrent - Ax.toAlgebraicCurrent, fun ωs h => by
              simpa using (Sx.continuous' ωs h).sub (Ax.continuous' ωs h)⟩
          have hZxapp : ∀ θ, Zx θ = Sx θ - Ax θ := fun θ => rfl
          have hZxb : Zx.boundary = 0 := by
            apply CurrentOn.ext
            intro θ
            have h := hSSb ⟨x, hxt⟩ θ
            rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply] at h
            rw [CurrentOn.boundary_apply, hZxapp, CurrentOn.zero_apply]
            rw [hSxdef, h, sub_self]
          have hZxv : ∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
              Disjoint (tsupport (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)))
                (closedBall x (3 * rr x)) → Zx θ = 0 := by
            intro θ hθ
            rw [hZxapp, hSSv ⟨x, hxt⟩ θ hθ, hAxdef, hresval _ _ (hAB x (rr x)) θ, zero_sub,
              neg_eq_zero]
            apply setIntegral_eq_zero_of_forall_eq_zero
            intro y hy
            have hyb : y ∈ closedBall x (3 * rr x) := by
              have h := hy.2
              rw [mem_closedBall]
              linarith
            have h0 : (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y = 0 :=
              image_eq_zero_of_notMem_tsupport (fun h => Set.disjoint_left.1 hθ h hyb)
            rw [h0, map_zero]
          have hSxfin : Sx.mass ≠ ∞ :=
            ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _))
              (hSSm ⟨x, hxt⟩)
          have hAxm : Ax.mass = μ (ball x (rr x)) := by
            rw [hAxdef, hresmass _ _ (hAB x (rr x)), hballSet]
          have hAxfin : Ax.mass ≠ ∞ := by rw [hAxm]; exact measure_ne_top μ _
          have hZxm : ∀ (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (C : ℝ),
              (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ≤ C) →
                |Zx θ| ≤ (Sx.mass.toReal + Ax.mass.toReal) * C := by
            intro θ C hC
            rw [hZxapp]
            calc |Sx θ - Ax θ| ≤ |Sx θ| + |Ax θ| := abs_sub _ _
              _ ≤ Sx.mass.toReal * C + Ax.mass.toReal * C :=
                add_le_add (habs Sx θ C hSxfin hC) (habs Ax θ C hAxfin hC)
              _ = (Sx.mass.toReal + Ax.mass.toReal) * C := by ring
          have hcone' := hL Zx x (3 * rr x) (Sx.mass.toReal + Ax.mass.toReal) (by linarith)
            (by positivity) hZxb hZxv hZxm
          have hμbc : μ (ball x (rr x)) ≤ μ (closedBall x (rr x)) :=
            measure_mono ball_subset_closedBall
          have hSxm' : Sx.mass.toReal ≤ 2⁻¹ * (μ (closedBall x (rr x))).toReal := by
            have h1 : Sx.mass ≤ 2⁻¹ * μ (closedBall x (rr x)) :=
              (hSSm ⟨x, hxt⟩).trans (mul_le_mul_of_nonneg_left hμbc bot_le)
            have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)) h1
            rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at h2
          have hAxm' : Ax.mass.toReal ≤ (μ (closedBall x (rr x))).toReal := by
            rw [hAxm]; exact ENNReal.toReal_mono (measure_ne_top μ _) hμbc
          have hSxω : Sx ω ≤ 2⁻¹ * (μ (closedBall x (rr x))).toReal := by
            have h := habs Sx ω 1 hSxfin hω1
            rw [mul_one] at h
            exact (le_abs_self _).trans (h.trans hSxm')
          have hK : Sx.mass.toReal + Ax.mass.toReal ≤ 3 / 2 * (μ (closedBall x (rr x))).toReal := by
            linarith
          have hZω : -Zx ω ≤ cl * (μ (closedBall x (rr x))).toReal := by
            have h1 := neg_le_abs (Zx ω)
            have h2 : (Sx.mass.toReal + Ax.mass.toReal) * L * (3 * rr x) ≤
                3 / 2 * (μ (closedBall x (rr x))).toReal * L * (3 * (1 / ((l : ℝ) + 1))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hK hL0) (by linarith)
                (by linarith) (mul_nonneg (by positivity) hL0)
            have h3 : 3 / 2 * (μ (closedBall x (rr x))).toReal * L * (3 * (1 / ((l : ℝ) + 1))) =
                cl * (μ (closedBall x (rr x))).toReal := by rw [hcl]; ring
            linarith
          have hAx : Ax ω = Sx ω - Zx ω := by rw [hZxapp]; ring
          rw [hcb, hAx]
          have h4 : (2⁻¹ + cl) * (μ (closedBall x (rr x))).toReal =
              2⁻¹ * (μ (closedBall x (rr x))).toReal + cl * (μ (closedBall x (rr x))).toReal := by
            ring
          linarith
        have hsum2 : HasSum (fun i : t => (2⁻¹ + cl) * (μ (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i))).toReal)
            ((2⁻¹ + cl) * (μ U).toReal) := by
          apply HasSum.mul_left
          have h1 : μ U = ∑' i : t, μ (closedBall (i : EuclideanSpace ℝ (Fin P)) (rr i)) := measure_iUnion hBd hBm
          rw [h1, ENNReal.tsum_toReal_eq (fun i => measure_ne_top μ _)]
          exact (ENNReal.summable_toReal (h1 ▸ measure_ne_top μ U)).hasSum
        have hUle : ∫ y in U, v' y ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' ≤
            (2⁻¹ + cl) * (μ U).toReal := hasSum_le hball hsum hsum2
        have hμsplit : (μ Uᶜ).toReal + (μ U).toReal = (μ univ).toReal := by
          rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), add_comm,
            measure_add_measure_compl hUm]
        have haU' : a.toReal ≤ (μ U).toReal := ENNReal.toReal_mono (measure_ne_top μ _) hAU
        have hUuniv : (μ U).toReal ≤ (μ univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (subset_univ _))
        have hprod : 0 ≤ cl * ((μ univ).toReal - (μ U).toReal) :=
          mul_nonneg hcl0 (sub_nonneg.2 hUuniv)
        rw [hTω]
        have h5 : 9 / 2 * L * (μ univ).toReal * (1 / ((l : ℝ) + 1)) = cl * (μ univ).toReal := by
          rw [hcl]; ring
        rw [h5]
        nlinarith [hcompl, hUle]
      have htend : Tendsto (fun l : ℕ => (μ univ).toReal - a.toReal / 2 +
          9 / 2 * L * (μ univ).toReal * (1 / ((l : ℝ) + 1))) atTop
          (𝓝 ((μ univ).toReal - a.toReal / 2)) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul
          (9 / 2 * L * (μ univ).toReal)
        have h' := h.const_add ((μ univ).toReal - a.toReal / 2)
        simpa using h'
      exact ge_of_tendsto' htend hl
    have hTm : T.mass ≤ ENNReal.ofReal ((μ univ).toReal - a.toReal / 2) := by
      apply sSup_le
      rintro _ ⟨ω, hω, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hkey ω hω.2)
    have hlt : ENNReal.ofReal ((μ univ).toReal - a.toReal / 2) < μ univ := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by linarith) (measure_ne_top μ univ)]
      linarith
    exact absurd (hTm.trans_lt (hlt.trans_eq hμuniv)) (lt_irrefl _)
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) hA₀
  have hx' : ¬ 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := hx
  rw [not_lt, nonpos_iff_eq_zero] at hx'
  change _ < ε₀
  rw [hx']
  exact hε₀pos



private theorem positive_density_aux : ∀ (P m : ℕ), m + 2 ≤ P → slicingHypothesis → isoperimetricHypothesis → (∀ (Yj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegerMultiplicity (Yj j).boundary) → (⨆ j, (Yj j).boundary.mass) < ∞ → WeaklyConvergesOn (fun j => (Yj j).boundary) Y.boundary → IsIntegerMultiplicity Y.boundary) → ∀ (Tj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ j, (Tj j).boundary = 0) → (⨆ j, (Tj j).mass) < ∞ → WeaklyConvergesOn Tj T → ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), IsMassMeasure T μ ∧ ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := by
  have restriction_weak_limit_apply := DifferentialGeometry.Analysis.GeometricMeasure.Currents.restriction_weak_limit
  have smooth_pushforward_apply := DifferentialGeometry.Analysis.GeometricMeasure.Currents.smooth_pushforward
  intro P m hmP hSlice hIso hBLI Tj T hTim hTbd hΛ hconv
  classical
  have hR1 := DifferentialGeometry.Analysis.GeometricMeasure.Currents.CurrentOn.IsRestriction.unique
  have hR2 := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_isMassMeasure_and_isRestriction
  have intOn : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U)
      {X : CurrentOn U k} {μ : Measure (EuclideanSpace ℝ (Fin P))} {v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hrep : IsMeasureRepresentation X μ v) {K : Set (EuclideanSpace ℝ (Fin P))} (hK : IsCompact K) (hKU : K ⊆ U)
      (α : Covector (EuclideanSpace ℝ (Fin P)) k), IntegrableOn (fun x => v x α) K μ := by
    intro P k U hU X μ v hrep K hK hKU α
    obtain ⟨W, hW, hcov⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compactlyContainedOpen_exhaustion P U hU
    obtain ⟨i, hKi⟩ := hcov K hK hKU
    obtain ⟨hWo, hWc, hWU⟩ := hW i
    obtain ⟨χ, hχs, -, hχsupp, hχ1⟩ :=
      exists_contDiff_support_eq_eq_one_iff (n := ⊤) hWo hK.isClosed hKi
    let ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => χ x • α
    have hωsmooth : IsSmoothForm ω := hχs.smul contDiff_const
    have hsuppω : Function.support ω ⊆ W i := by
      intro x hx
      rw [← hχsupp]
      intro h0
      apply hx
      simp [ω, h0]
    have htsupp : tsupport ω ⊆ closure (W i) := closure_mono hsuppω
    have hcpt : HasCompactSupport ω := hWc.of_isClosed_subset (isClosed_tsupport _) htsupp
    have hmem : ω ∈ TestFormOn U k := ⟨⟨hωsmooth, hcpt⟩, htsupp.trans hWU⟩
    have hint := (hrep ⟨ω, hmem⟩).1
    have hfun : (fun x => v x (((⟨ω, hmem⟩ : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) =
        fun x => χ x * v x α := by
      funext x
      change v x (χ x • α) = χ x * v x α
      rw [map_smul, smul_eq_mul]
    rw [hfun] at hint
    refine hint.integrableOn.congr_fun ?_ hK.measurableSet
    intro x hx
    simp [(hχ1 x).1 hx]
  have setInt : ∀ {P k : ℕ} {U : Set (EuclideanSpace ℝ (Fin P))} (hU : IsOpen U)
      {X : CurrentOn U k} {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin P))} {v₁ v₂ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k}
      (hrep₁ : IsMeasureRepresentation X μ₁ v₁) (hrep₂ : IsMeasureRepresentation X μ₂ v₂)
      {A : Set (EuclideanSpace ℝ (Fin P))} (hA : MeasurableSet A) (ω : TestFormOn U k),
      ∫ x in A, v₁ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₁ =
        ∫ x in A, v₂ x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ₂ := by
    intro P k U hU X μ₁ μ₂ v₁ v₂ hrep₁ hrep₂ A hA ω
    have hKc : IsCompact (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k)) := ω.2.1.2
    have hKU : tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ U := ω.2.2
    obtain ⟨W, hW, hcov⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compactlyContainedOpen_exhaustion P U hU
    obtain ⟨i, hKi⟩ := hcov _ hKc hKU
    obtain ⟨hWo, hWc, hWU⟩ := hW i
    set O := W i with hO
    have hLm : MeasurableSet (closure O) := isClosed_closure.measurableSet
    let d : IncreasingMultiIndex k P → Covector (EuclideanSpace ℝ (Fin P)) k :=
      fun I => wedgeCovectors k (fun j => EuclideanSpace.proj (I j))
    let c : IncreasingMultiIndex k P → EuclideanSpace ℝ (Fin P) → ℝ :=
      fun I x => euclideanCovectorCoordinate ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) I
    have hcont_c : ∀ I, Continuous (c I) := by
      intro I
      have hω : Continuous (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) := ω.2.1.1.continuous
      exact (continuous_eval_const (fun j => EuclideanSpace.single (I j) (1 : ℝ))).comp hω
    have hc0 : ∀ I x, x ∉ O → c I x = 0 := by
      intro I x hx
      have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx (hKi h))
      simp [c, h0, euclideanCovectorCoordinate]
    have hbdd : ∀ I, ∃ B : ℝ, ∀ x, |A.indicator (c I) x| ≤ B := by
      intro I
      have hcs : HasCompactSupport (c I) := by
        apply HasCompactSupport.intro hKc
        intro x hx
        have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [c, h0, euclideanCovectorCoordinate]
      obtain ⟨B, hB⟩ := (hcs.isCompact_range (hcont_c I)).isBounded.exists_norm_le
      refine ⟨max B 0, fun x => ?_⟩
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        exact (hB _ (mem_range_self x)).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx]; simp
    have hcoord : ∀ I, ∫ x, A.indicator (c I) x * v₁ x (d I) ∂(μ₁.restrict (closure O)) =
        ∫ x, A.indicator (c I) x * v₂ x (d I) ∂(μ₂.restrict (closure O)) := by
      intro I
      have hg₁ : Integrable (fun x => v₁ x (d I)) (μ₁.restrict (closure O)) :=
        intOn hU hrep₁ hWc hWU (d I)
      have hg₂ : Integrable (fun x => v₂ x (d I)) (μ₂.restrict (closure O)) :=
        intOn hU hrep₂ hWc hWU (d I)
      have hsmooth : ∀ ψ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ O → ∫ x, ψ x * v₁ x (d I) ∂(μ₁.restrict (closure O)) =
            ∫ x, ψ x * v₂ x (d I) ∂(μ₂.restrict (closure O)) := by
        intro ψ hψ hψc hψO
        let η : EuclideanForm (EuclideanSpace ℝ (Fin P)) k := fun x => ψ x • d I
        have hηt : tsupport η ⊆ tsupport ψ := tsupport_smul_subset_left _ _
        have hmem : η ∈ TestFormOn U k :=
          ⟨⟨hψ.smul contDiff_const, hψc.smul_right⟩, hηt.trans (hψO.trans (subset_closure.trans hWU))⟩
        have e₁ := (hrep₁ ⟨η, hmem⟩).2
        have e₂ := (hrep₂ ⟨η, hmem⟩).2
        have hv : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (x : EuclideanSpace ℝ (Fin P)),
            v x (((⟨η, hmem⟩ : TestFormOn U k) : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) = ψ x * v x (d I) := by
          intro v x
          change v x (ψ x • d I) = ψ x * v x (d I)
          rw [map_smul, smul_eq_mul]
        simp only [hv] at e₁ e₂
        have hoff : ∀ (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k) (μ : Measure (EuclideanSpace ℝ (Fin P))),
            ∫ x, ψ x * v x (d I) ∂(μ.restrict (closure O)) = ∫ x, ψ x * v x (d I) ∂μ := by
          intro v μ
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          have : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (subset_closure (hψO h)))
          simp [this]
        rw [hoff v₁ μ₁, hoff v₂ μ₂, ← e₁, ← e₂]
      have hcont := DifferentialGeometry.Analysis.GeometricMeasure.Currents.integral_mul_eq_of_smooth_compactSupport_eq P (μ₁.restrict (closure O))
        (μ₂.restrict (closure O)) _ _ hg₁ hg₂ O hWo hsmooth
      refine DifferentialGeometry.Analysis.GeometricMeasure.Currents.integral_mul_eq_of_continuous_compactSupport_eq P (μ₁.restrict (closure O))
        (μ₂.restrict (closure O)) _ _ hg₁ hg₂ O hWo hcont (A.indicator (c I))
        (((hcont_c I).measurable).indicator hA) (hbdd I) ?_
      intro x hx
      by_cases hxA : x ∈ A
      · rw [indicator_of_mem hxA]; exact hc0 I x hx
      · rw [indicator_of_notMem hxA]
    have hexp : ∀ (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k),
        IsMeasureRepresentation X μ v →
        ∫ x in A, v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x) ∂μ =
          ∑ I, ∫ x, A.indicator (c I) x * v x (d I) ∂(μ.restrict (closure O)) := by
      intro μ v hrep
      have hpt : ∀ x, A.indicator (fun x => v x ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x)) x =
          ∑ I, A.indicator (c I) x * v x (d I) := by
        intro x
        by_cases hxA : x ∈ A
        · rw [indicator_of_mem hxA]
          conv_lhs => rw [DifferentialGeometry.Analysis.GeometricMeasure.Currents.covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x), map_sum]
          refine Finset.sum_congr rfl (fun I _ => ?_)
          rw [indicator_of_mem hxA, map_smul, smul_eq_mul]
        · rw [indicator_of_notMem hxA]
          simp [indicator_of_notMem hxA]
      have hterm : ∀ I, Integrable (fun x => A.indicator (c I) x * v x (d I)) (μ.restrict (closure O)) := by
        intro I
        obtain ⟨B, hB⟩ := hbdd I
        have hg : Integrable (fun x => v x (d I)) (μ.restrict (closure O)) :=
          intOn hU hrep hWc hWU (d I)
        refine hg.bdd_mul (c := B) ?_ ?_
        · exact (((hcont_c I).measurable).indicator hA).aestronglyMeasurable
        · exact Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hB x)
      rw [← integral_indicator hA]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closure O)]
      · simp_rw [hpt]
        exact integral_finsetSum _ (fun I _ => hterm I)
      · intro x hx
        have h0 : (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (subset_closure (hKi h)))
        simp [h0]
    rw [hexp μ₁ v₁ hrep₁, hexp μ₂ v₂ hrep₂]
    exact Finset.sum_congr rfl (fun I _ => hcoord I)
  have euclNormLe : ∀ {k : ℕ} (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm α ≤ Real.sqrt (Fintype.card (Fin k → Fin P)) * ‖α‖ := by
    intro k α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ I : Fin k → Fin P, (if StrictMono I then
          (α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))) ^ 2 else 0)
        ≤ ∑ _I : Fin k → Fin P, ‖α‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro I _
          split_ifs
          · have h := α.le_opNorm (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
            simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] at h
            have h' : |α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))| ≤ ‖α‖ := by
              simpa [Real.norm_eq_abs] using h
            have := sq_le_sq' (neg_le_of_abs_le h') (le_of_abs_le h')
            simpa using this
          · positivity
      _ = (Fintype.card (Fin k → Fin P) : ℝ) * ‖α‖ ^ 2 := by simp
  have hsmul : ∀ {k : ℕ} (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro k t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  have hbdd : ∀ {k : ℕ} (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k), ∃ C : ℝ,
      ∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ≤ C := by
    intro k θ
    obtain ⟨C, hC⟩ := θ.property.1.1.continuous.bounded_above_of_compact_support θ.property.1.2
    exact ⟨Real.sqrt (Fintype.card (Fin k → Fin P)) * C, fun y =>
      (euclNormLe _).trans (mul_le_mul_of_nonneg_left (hC y) (Real.sqrt_nonneg _))⟩
  have habs : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (C : ℝ), X.mass ≠ ∞ →
      (∀ y, euclideanCovectorNorm ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) ≤ C) →
      |X θ| ≤ X.mass.toReal * C := by
    intro k X θ C hX hC
    refine DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le P k univ univ X θ X.mass.toReal C
      ENNReal.toReal_nonneg ?_ (subset_univ _) hC
    rw [ENNReal.ofReal_toReal hX]
    exact le_rfl
  have hzero_of_mass : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k),
      X.mass = 0 → X = 0 := by
    intro k X hX
    apply CurrentOn.ext
    intro θ
    obtain ⟨C, hC⟩ := hbdd θ
    have h := habs X θ C (by rw [hX]; exact ENNReal.zero_ne_top) hC
    rw [hX, ENNReal.toReal_zero, zero_mul] at h
    rw [CurrentOn.zero_apply]
    exact abs_nonpos_iff.1 h
  have hmass_zero : ∀ {k : ℕ} (W : Set (EuclideanSpace ℝ (Fin P))),
      (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k).massOn W = 0 := by
    intro k W
    apply le_antisymm ?_ bot_le
    apply sSup_le
    rintro _ ⟨θ, -, rfl⟩
    simp
  have hzeroRestr : ∀ {k : ℕ} (A : Set (EuclideanSpace ℝ (Fin P))) (B : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k),
      IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) A B → B = 0 := by
    intro k A B hB
    have h0 : IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) A 0 :=
      ⟨hB.1, 0, 0, fun θ => ⟨integrable_zero_measure, by simp⟩, fun θ => by simp⟩
    exact hR1 P k univ isOpen_univ 0 A B 0 hB h0
  have hF2 : ∀ {k : ℕ} (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k)
      (θ₁ θ₂ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (N : Set (EuclideanSpace ℝ (Fin P))), IsOpen N →
      X.support ⊆ N → (∀ y ∈ N, (θ₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y =
        (θ₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y) → X θ₁ = X θ₂ := by
    intro k X θ₁ θ₂ N hN hsupp heq
    have hts : tsupport ((θ₁ - θ₂ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) :
        EuclideanForm (EuclideanSpace ℝ (Fin P)) k) ⊆ Nᶜ := by
      refine closure_minimal (fun y hy hyN => hy ?_) hN.isClosed_compl
      change (θ₁ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y - (θ₂ : EuclideanForm (EuclideanSpace ℝ (Fin P)) k) y = 0
      rw [heq y hyN, sub_self]
    have h := DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support P k univ X (θ₁ - θ₂)
      (Disjoint.mono_left hts (disjoint_compl_left_iff_subset.2 hsupp))
    change X.toAlgebraicCurrent (θ₁ - θ₂) = 0 at h
    rw [map_sub X.toAlgebraicCurrent θ₁ θ₂] at h
    exact sub_eq_zero.1 h
  have pullSmooth : ∀ {k : ℕ} (Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P)) (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) k),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) := by
    intro k Φ ω hΦ hω
    have hexp : (fun y => (ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) = fun y =>
        ∑ I : IncreasingMultiIndex k P, euclideanCovectorCoordinate
          ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I •
            wedgeCovectors k (fun j => EuclideanSpace.proj (I j)) := by
      funext y
      exact DifferentialGeometry.Analysis.GeometricMeasure.Currents.covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P k _
    rw [hexp]
    refine ContDiff.sum fun I _ => ?_
    suffices hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => euclideanCovectorCoordinate
        ((ω (Φ y)).compContinuousLinearMap (fderiv ℝ Φ y)) I) from hc.smul contDiff_const
    have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => fderiv ℝ Φ y) :=
      hΦ.fderiv_right (by simp)
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y =>
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ (fun _ => fderiv ℝ Φ y)) :=
      (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ => hD)
    let L : Covector (EuclideanSpace ℝ (Fin P)) k →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => L (ω (Φ y))) :=
      L.contDiff.comp (hω.comp hΦ)
    have h3 := h1.clm_apply h2
    have h4 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin P)) ℝ
      (fun j => EuclideanSpace.single (I j) (1 : ℝ))).contDiff.comp h3
    convert h4 using 1
    funext y
    rfl
  have hcomp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), 0 < r →
      ∃ Φ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ ∧
        (∀ y ∈ ball x (2 * r), Φ =ᶠ[𝓝 y] id) ∧ (∀ y, Φ y ∈ ball x (3 * r)) ∧
        (∀ y, ‖fderiv ℝ Φ y‖ ≤ C) ∧ (∀ y, 3 * r < dist y x → Φ =ᶠ[𝓝 y] fun _ => x) := by
    let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin P)) := ⟨2, 3, by norm_num, by norm_num⟩
    let Φ₀ : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) := fun z => b z • z
    have hΦ₀s : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Φ₀ := b.contDiff.smul contDiff_id
    have hΦ₀c : HasCompactSupport Φ₀ := b.hasCompactSupport.smul_right
    obtain ⟨C, hC⟩ := (hΦ₀s.continuous_fderiv (by simp)).bounded_above_of_compact_support
      (HasCompactSupport.fderiv (𝕜 := ℝ) hΦ₀c)
    refine ⟨C, (norm_nonneg _).trans (hC 0), fun x r hr => ?_⟩
    let g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin P) := fun y => r⁻¹ • (y - x)
    have hgc : Continuous g := (continuous_id.sub continuous_const).const_smul r⁻¹
    have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      (contDiff_id.sub contDiff_const).const_smul r⁻¹
    have hgn : ∀ y, ‖g y‖ = r⁻¹ * dist y x := by
      intro y
      simp only [g, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm]
    refine ⟨fun y => x + r • Φ₀ (g y), ?_, ?_, ?_, ?_, ?_⟩
    · exact contDiff_const.add ((hΦ₀s.comp hgs).const_smul r)
    · intro y hy
      have hgy : g y ∈ ball (0 : EuclideanSpace ℝ (Fin P)) 2 := by
        rw [mem_ball_zero_iff, hgn, inv_mul_lt_iff₀ hr]
        rw [mem_ball] at hy
        linarith
      filter_upwards [hgc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hgy)] with z hz
      have h1 : b (g z) = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hz)
      change x + r • (b (g z) • g z) = z
      rw [h1, one_smul]
      simp only [g, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    · intro y
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have h3 : ‖Φ₀ (g y)‖ < 3 := by
        by_cases h0 : b (g y) = 0
        · simp [Φ₀, h0]
        · have hmem : g y ∈ ball (0 : EuclideanSpace ℝ (Fin P)) 3 := by
            have := b.support_eq
            rw [← this]
            exact h0
          simp only [Φ₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
          calc b (g y) * ‖g y‖ ≤ 1 * ‖g y‖ :=
                mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
            _ < 3 := by simpa using (mem_ball_zero_iff.1 hmem)
      nlinarith
    · intro y
      have h1 : HasFDerivAt g (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P))) y :=
        ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x).const_smul r⁻¹
      have h2 : HasFDerivAt (fun y => Φ₀ (g y))
          ((fderiv ℝ Φ₀ (g y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P)))) y :=
        ((hΦ₀s.differentiable (by simp)).differentiableAt (x := g y)).hasFDerivAt.comp y h1
      have h3 : HasFDerivAt (fun y => x + r • Φ₀ (g y))
          (r • (fderiv ℝ Φ₀ (g y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P)))) y :=
        (h2.const_smul r).const_add x
      have heq : r • (fderiv ℝ Φ₀ (g y)).comp (r⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin P))) =
          fderiv ℝ Φ₀ (g y) := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      rw [h3.fderiv, heq]
      exact hC _
    · intro y hy
      have hgy : g y ∈ {z : EuclideanSpace ℝ (Fin P) | 3 < ‖z‖} := by
        change 3 < ‖g y‖
        rw [hgn, lt_inv_mul_iff₀ hr]
        linarith
      filter_upwards [hgc.continuousAt.preimage_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hgy)] with z hz
      have h0 : b (g z) = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]; exact le_of_lt hz)
      change x + r • (b (g z) • g z) = x
      rw [h0, zero_smul, smul_zero, add_zero]
  have hZD : ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0, IsIntegerMultiplicity Z →
      Z.mass < 1 → Z = 0 := by
    intro Z hZ hm
    classical
    obtain ⟨M, θ, ξ, htri, hθN, hZeq⟩ := hZ
    set ν : Measure (EuclideanSpace ℝ (Fin P)) := (μHE[0] : Measure (EuclideanSpace ℝ (Fin P))) with hν
    have hν0 : ν = μH[0] := MeasureTheory.Measure.euclideanHausdorffMeasure_zero
    have hsing : ∀ y : EuclideanSpace ℝ (Fin P), ν {y} = 1 := by
      intro y; rw [hν0]; exact Measure.hausdorffMeasure_zero_singleton y
    suffices hM : M = ∅ by
      apply CurrentOn.ext
      intro ω
      rw [hZeq ω]
      simp [rectifiableCurrentIntegral, hM]
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.2 hne
    have hθ1 : ∀ x ∈ M, 1 ≤ θ x := by
      intro x hx
      obtain ⟨k, hk⟩ := hθN x hx
      have hpos := htri.pos x hx
      rw [hk] at hpos ⊢
      have : k ≠ 0 := by rintro rfl; simp at hpos
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hinfm : ∀ s : Set (EuclideanSpace ℝ (Fin P)), s.Infinite → ν s = ∞ := by
      intro s hs
      refine ENNReal.eq_top_of_forall_nnreal_le fun c => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (c : ℝ)
      obtain ⟨F, hFs, hFc⟩ := hs.exists_subset_card_eq n
      calc (c : ℝ≥0∞) ≤ n := by exact_mod_cast hn
        _ = ∑ y ∈ F, ν {y} := by simp [hsing, hFc]
        _ = ν (⋃ y ∈ F, {y}) := (measure_biUnion_finset (fun a _ b _ hab => by
              simpa using hab) (fun y _ => measurableSet_singleton y)).symm
        _ ≤ ν s := measure_mono (Set.iUnion₂_subset fun y hy => Set.singleton_subset_iff.2 (hFs hy))
    have hfin : (M ∩ closedBall x₀ 1).Finite := by
      by_contra hinf
      have hint := htri.integrableOn (closedBall x₀ 1) (isCompact_closedBall _ _) (subset_univ _)
      have hnm : NullMeasurableSet (M ∩ closedBall x₀ 1) ν :=
        htri.nullMeasurableSet.inter measurableSet_closedBall.nullMeasurableSet
      have hle : ν (M ∩ closedBall x₀ 1) ≤ ∫⁻ x in M ∩ closedBall x₀ 1, ENNReal.ofReal (θ x) ∂ν := by
        rw [← setLIntegral_one]
        apply lintegral_mono_ae
        rw [ae_restrict_iff'₀ hnm]
        refine Eventually.of_forall fun x hx => ?_
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hθ1 x hx.1)
      have hlt : ∫⁻ x in M ∩ closedBall x₀ 1, ENNReal.ofReal (θ x) ∂ν < ∞ := hint.lintegral_lt_top
      rw [hinfm _ hinf] at hle
      exact absurd (hle.trans_lt hlt) (lt_irrefl _)
    have hF : ((M ∩ closedBall x₀ 1) \ {x₀}).Finite := hfin.sdiff
    obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hF.isClosed.isOpen_compl x₀ (by simp)
    set ρ := min ρ₀ 1 with hρ
    have hρpos : 0 < ρ := lt_min hρ₀ one_pos
    have hiso : ∀ y ∈ M, y ∈ ball x₀ ρ → y = x₀ := by
      intro y hyM hyb
      by_contra hne'
      have h1 : y ∈ ball x₀ ρ₀ := ball_subset_ball (min_le_left _ _) hyb
      have h2 : y ∈ closedBall x₀ 1 := ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hyb)
      exact hball h1 ⟨⟨hyM, h2⟩, hne'⟩
    let one0 : Covector (EuclideanSpace ℝ (Fin P)) 0 := ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin P)) (Fin 0) (1 : ℝ)
    have hor : ∃ τ : Fin 0 → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
        HasWeightedApproximateTangentSpaceAt 0 M θ x₀ (Submodule.span ℝ (range τ)) ∧
        (ξ x₀ = simpleNVector τ ∨ ξ x₀ = -simpleNVector τ) := by
      by_contra hcon
      have h := htri.orients
      rw [ae_iff] at h
      have hsub : ({x₀} : Set (EuclideanSpace ℝ (Fin P))) ⊆ {x | ¬∃ τ : Fin 0 → EuclideanSpace ℝ (Fin P), Orthonormal ℝ τ ∧
          HasWeightedApproximateTangentSpaceAt 0 M θ x (Submodule.span ℝ (range τ)) ∧
          (ξ x = simpleNVector τ ∨ ξ x = -simpleNVector τ)} := by
        intro z hz; rw [mem_singleton_iff] at hz; subst hz; exact hcon
      have h0 := measure_mono_null hsub h
      rw [Measure.restrict_apply (measurableSet_singleton x₀),
        (Set.singleton_subset_iff.2 hx₀ : ({x₀} : Set (EuclideanSpace ℝ (Fin P))) ⊆ M) |> Set.inter_eq_left.2,
        hsing] at h0
      exact one_ne_zero h0
    obtain ⟨τ, -, -, hτ⟩ := hor
    set s : ℝ := ξ x₀ one0 with hs
    have hs2 : s * s = 1 := by
      have h1 : simpleNVector τ one0 = 1 := by
        simp [one0, simpleNVector_apply]
      rcases hτ with h | h
      · rw [hs, h, h1]; norm_num
      · rw [hs, h]
        change -(simpleNVector τ one0) * -(simpleNVector τ one0) = 1
        rw [h1]; norm_num
    let φ : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
    let ωf : EuclideanForm (EuclideanSpace ℝ (Fin P)) 0 := fun y => (s * φ y) • one0
    have hωs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ωf :=
      (contDiff_const.mul φ.contDiff).smul contDiff_const
    have hωc : HasCompactSupport ωf := by
      have : HasCompactSupport (fun y => s * φ y) := φ.hasCompactSupport.mul_left
      exact this.smul_right
    let ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0 := ⟨ωf, ⟨hωs, hωc⟩, subset_univ _⟩
    have hval : Z ω = θ x₀ := by
      rw [hZeq ω]
      unfold rectifiableCurrentIntegral
      have hzero : ∀ y ∈ M \ {x₀}, θ y * ξ y (ωf y) = 0 := by
        intro y hy
        have hyb : y ∉ ball x₀ ρ := fun hb => hy.2 (hiso y hy.1 hb)
        have h0 : φ y = 0 := by
          by_contra h
          have : y ∈ Function.support φ := h
          rw [φ.support_eq] at this
          exact hyb this
        simp [ωf, h0]
      change ∫ x in M, θ x * ξ x (ωf x) ∂ν = θ x₀
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero htri.nullMeasurableSet
        (Set.singleton_subset_iff.2 hx₀) (Eventually.of_forall hzero), integral_singleton]
      have hφ1 : φ x₀ = 1 := φ.one_of_mem_closedBall (mem_closedBall_self (by positivity))
      have hsing' : (μHE[0] : Measure (EuclideanSpace ℝ (Fin P))) {x₀} = 1 := hsing x₀
      simp only [measureReal_def, hsing', ENNReal.toReal_one, ωf, hφ1, mul_one, map_smul,
        smul_eq_mul, one_mul]
      rw [← hs, hs2, mul_one]
    have hnorm1 : euclideanCovectorNorm one0 = 1 := by
      unfold euclideanCovectorNorm
      have hsm : ∀ I : Fin 0 → Fin P, StrictMono I := fun I a => a.elim0
      simp [hsm, one0]
    have hsmul : ∀ (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) 0),
        euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
      intro t α
      unfold euclideanCovectorNorm
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      split_ifs
      · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
      · simp
    have hadm : ω ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin P))) 0 univ := by
      refine ⟨subset_univ _, fun y => ?_⟩
      change euclideanCovectorNorm ((s * φ y) • one0) ≤ 1
      rw [hsmul, hnorm1, mul_one, abs_mul]
      have habs : |s| = 1 := by
        have := hs2
        nlinarith [abs_mul_abs_self s, abs_nonneg s]
      rw [habs, one_mul, abs_of_nonneg φ.nonneg]
      exact φ.le_one
    have hle := Z.le_massOn hadm
    rw [hval] at hle
    have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (θ x₀) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hθ1 x₀ hx₀)
    exact absurd (this.trans hle) (not_le.2 hm)
  set Λ : ℝ≥0∞ := ⨆ j, (Tj j).mass with hΛdef
  have hTb : T.boundary = 0 := by
    apply CurrentOn.ext
    intro θ
    have h1 := hconv.boundary θ
    have h2 : (fun j => (Tj j).boundary θ) = fun _ => (0 : ℝ) := by
      funext j; rw [hTbd j]; rfl
    rw [h2] at h1
    rw [CurrentOn.zero_apply]
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hTmass : T.mass ≤ Λ :=
    (hconv.massOn_le_liminf univ).trans (le_trans liminf_le_limsup limsup_le_iSup)
  have hTfinW : ∀ W, IsCompactlyContainedOpen W (univ : Set (EuclideanSpace ℝ (Fin P))) → T.massOn W < ∞ :=
    fun W _ => (T.massOn_mono (subset_univ W)).trans_lt (hTmass.trans_lt hΛ)
  obtain ⟨μ, hμ, hμres, hμmass⟩ := hR2 P (m + 1) univ isOpen_univ T hTfinW
  refine ⟨μ, hμ, ?_⟩
  obtain ⟨S₀, hS₀⟩ := hμres univ MeasurableSet.univ
  obtain ⟨μ', v', hrep, -⟩ := hS₀.2
  have hresval : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → ∀ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        R θ = ∫ y in A, v' y ((θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) (m + 1)) y) ∂μ' := by
    intro A R hR θ
    obtain ⟨hA, μ₁, v₁, hrep₁, hR₁⟩ := hR
    rw [hR₁ θ]
    exact setInt isOpen_univ hrep₁ hrep hA θ
  have hS₀T : S₀ = T := by
    apply CurrentOn.ext
    intro θ
    rw [hresval univ S₀ hS₀ θ, Measure.restrict_univ]
    exact ((hrep θ).2).symm
  have hμuniv : μ univ = T.mass := by
    have h := hμmass univ S₀ hS₀ univ isOpen_univ (subset_univ _)
    rw [hS₀T, inter_univ] at h
    exact h.symm
  have hμfin : μ univ < ∞ := hμuniv ▸ (hTmass.trans_lt hΛ)
  have : IsFiniteMeasure μ := ⟨hμfin⟩
  have hresmass : ∀ (A : Set (EuclideanSpace ℝ (Fin P))) (R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)),
      IsRestriction T A R → R.mass = μ A := by
    intro A R hR
    have h := hμmass A R hR univ isOpen_univ (subset_univ _)
    rw [univ_inter] at h
    exact h
  have hballSet : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ),
      {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} = ball x r := by
    intro x r; ext y; simp [mem_ball]
  choose AB hAB using fun (x : EuclideanSpace ℝ (Fin P)) (r : ℝ) =>
    hμres {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} (by rw [hballSet]; exact measurableSet_ball)
  have hd1 : ∀ x : EuclideanSpace ℝ (Fin P), LipschitzOnWith 1 (fun y => dist y x) (univ : Set (EuclideanSpace ℝ (Fin P))) :=
    fun x => (LipschitzWith.dist_left x).lipschitzOnWith
  have hdder : ∀ x : EuclideanSpace ℝ (Fin P), ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) →
      ‖fderiv ℝ (fun y => dist y x) y‖₊ ≤ (1 : ℝ≥0) := by
    intro x
    refine Eventually.of_forall fun y _ => ?_
    have h := norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.dist_left x) (x₀ := y)
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact_mod_cast h
  have hTfin2 : ∀ W, IsCompactlyContainedOpen W (univ : Set (EuclideanSpace ℝ (Fin P))) →
      T.massOn W < ∞ ∧ T.boundary.massOn W < ∞ :=
    fun W hW => ⟨hTfinW W hW, by rw [hTb, hmass_zero]; exact ENNReal.zero_lt_top⟩
  choose S hSsl hSsupp hSim hSint using fun x : EuclideanSpace ℝ (Fin P) =>
    hSlice P m univ isOpen_univ T hTfin2 (fun y => dist y x) 1 (hd1 x)
  have hSeq : ∀ (x : EuclideanSpace ℝ (Fin P)) (r : ℝ), S x r = (AB x r).boundary := by
    intro x r
    obtain ⟨A, B, hA, hB, hSAB⟩ := hSsl x r
    have hB' : IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
        {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < r} B := by rw [← hTb]; exact hB
    have hB0 : B = 0 := hzeroRestr _ B hB'
    have hAA : A = AB x r := hR1 P (m + 1) univ isOpen_univ T _ A (AB x r) hA (hAB x r)
    apply CurrentOn.ext
    intro θ
    rw [hSAB θ, hB0, hAA, CurrentOn.zero_apply, sub_zero]
  have hsph : ∀ x : EuclideanSpace ℝ (Fin P), ∀ᵐ r ∂(volume : Measure ℝ), μ (sphere x r) = 0 := by
    intro x
    have hc : {r : ℝ | 0 < μ (sphere x r)}.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (fun r => isClosed_sphere.measurableSet)
        (fun r₁ r₂ h => Set.disjoint_left.2 fun y h1 h2 => h (by
          rw [mem_sphere] at h1 h2; rw [← h1, ← h2]))
    filter_upwards [hc.ae_notMem volume] with r hr
    simpa [pos_iff_ne_zero] using hr
  have hdm : ∀ x : EuclideanSpace ℝ (Fin P), Measurable (fun y : EuclideanSpace ℝ (Fin P) => dist y x) :=
    fun x => (continuous_id.dist continuous_const).measurable
  have hB3 : ∀ x : EuclideanSpace ℝ (Fin P), ∀ᵐ r ∂(volume : Measure ℝ), 0 < r → IsIntegerMultiplicity (S x r) := by
    intro x
    have hTjmass : ∀ j, (Tj j).mass ≤ Λ := fun j => le_iSup (fun j => (Tj j).mass) j
    have hTjfin : ∀ j W, IsCompactlyContainedOpen W (univ : Set (EuclideanSpace ℝ (Fin P))) →
        (Tj j).massOn W < ∞ ∧ (Tj j).boundary.massOn W < ∞ := fun j W _ =>
      ⟨((Tj j).massOn_mono (subset_univ W)).trans_lt ((hTjmass j).trans_lt hΛ),
        by rw [hTbd j, hmass_zero]; exact ENNReal.zero_lt_top⟩
    choose Sj hSjsl hSjsupp hSjim hSjint using fun j =>
      hSlice P m univ isOpen_univ (Tj j) (hTjfin j) (fun y => dist y x) 1 (hd1 x)
    have hTjres : ∀ j (A : Set (EuclideanSpace ℝ (Fin P))), MeasurableSet A →
        ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1), IsRestriction (Tj j) A R ∧
          R.mass ≤ Λ := by
      intro j A hA
      obtain ⟨μj, -, hμjres, hμjmass⟩ :=
        hR2 P (m + 1) univ isOpen_univ (Tj j) (fun W hW => (hTjfin j W hW).1)
      obtain ⟨R, hR⟩ := hμjres A hA
      obtain ⟨S₁, hS₁⟩ := hμjres univ MeasurableSet.univ
      have hS₁T : S₁ = Tj j := by
        apply CurrentOn.ext
        intro θ
        obtain ⟨μ₁, v₁, hrep₁, hS₁v⟩ := hS₁.2
        rw [hS₁v θ, Measure.restrict_univ]
        exact ((hrep₁ θ).2).symm
      refine ⟨R, hR, ?_⟩
      have h1 := hμjmass A R hR univ isOpen_univ (subset_univ _)
      have h2 := hμjmass univ S₁ hS₁ univ isOpen_univ (subset_univ _)
      rw [hS₁T] at h2
      calc R.mass = μj (univ ∩ A) := h1
        _ ≤ μj (univ ∩ univ) := measure_mono (inter_subset_inter_right _ (subset_univ _))
        _ = (Tj j).mass := h2.symm
        _ ≤ Λ := hTjmass j
    have hSjeq : ∀ j t, ∃ A : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1),
        IsRestriction (Tj j) {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < t} A ∧
          Sj j t = A.boundary := by
      intro j t
      obtain ⟨A, B, hA, hB, hSAB⟩ := hSjsl j t
      have hB' : IsRestriction (0 : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) m)
          {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ dist y x < t} B := by rw [← hTbd j]; exact hB
      have hB0 := hzeroRestr _ B hB'
      refine ⟨A, hA, ?_⟩
      apply CurrentOn.ext
      intro θ
      rw [hSAB θ, hB0, CurrentOn.zero_apply, sub_zero]
    choose Aj hAj hSjA using hSjeq
    have key : ∀ Nn : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (0 : ℝ) ((Nn : ℝ) + 1) →
        IsIntegerMultiplicity (S x t) := by
      intro Nn
      have hWfin : (⨆ j, (Tj j).massOn (ball x ((Nn : ℝ) + 2))) < ∞ :=
        (iSup_mono fun j => (Tj j).massOn_mono (subset_univ _)).trans_lt hΛ
      obtain ⟨ψ, Ex, hψ, hEx, hlim⟩ := restriction_weak_limit_apply P (m + 1) univ isOpen_univ Tj T
        (ball x ((Nn : ℝ) + 2)) (fun y => dist y x) hconv isOpen_ball (subset_univ _) hWfin
        (continuous_id.dist continuous_const).continuousOn
      have hgj : ∀ j, ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
          (∀ t ∈ Ioo (0 : ℝ) ((Nn : ℝ) + 1), (Sj j t).mass ≤ g t) ∧
          ∫⁻ t in Ioo (0 : ℝ) ((Nn : ℝ) + 1), g t ≤ Λ := by
        intro j
        obtain ⟨R, hR, hRm⟩ := hTjres j
          {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ 0 < dist y x ∧ dist y x < (Nn : ℝ) + 1}
          (MeasurableSet.univ.inter ((measurableSet_lt measurable_const (hdm x)).inter
            (measurableSet_lt (hdm x) measurable_const)))
        obtain ⟨g, hg, hgle, hgint⟩ := hSjint j univ isOpen_univ (subset_refl _) 1 (hdder x) 0
          ((Nn : ℝ) + 1) (by positivity) R hR
        refine ⟨g, hg, hgle, hgint.trans ?_⟩
        rw [ENNReal.coe_one, one_mul]
        exact hRm
      choose g hgm hgle hgint using hgj
      set h : ℝ → ℝ≥0∞ := fun t => liminf (fun j => g (ψ j) t) atTop with hh
      have hhm : Measurable h := Measurable.liminf fun j => hgm (ψ j)
      have hhint : ∫⁻ t in Ioo (0 : ℝ) ((Nn : ℝ) + 1), h t ≤ Λ :=
        (lintegral_liminf_le fun j => hgm (ψ j)).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall fun j => hgint (ψ j)))
      have hhfin : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) ((Nn : ℝ) + 1))), h t < ∞ :=
        ae_lt_top hhm (ne_top_of_le_ne_top hΛ.ne hhint)
      rw [ae_restrict_iff' measurableSet_Ioo] at hhfin
      have him : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, IsIntegerMultiplicity (Sj (ψ j) t) :=
        ae_all_iff.2 fun j => hSjim (ψ j) (hTim (ψ j))
      filter_upwards [hhfin, him, hEx.ae_notMem volume] with t ht1 ht2 ht3 htI
      have hht := ht1 htI
      obtain ⟨-, hK⟩ := hlim t ht3 (fun j => Aj (ψ j) t) (AB x t) (fun j => hAj (ψ j) t) (hAB x t)
      have hconvA : WeaklyConvergesOn (fun j => Aj (ψ j) t) (AB x t) :=
        hK (closedBall x t) (isCompact_closedBall x t)
          (closedBall_subset_ball (by linarith [htI.2])) (fun y hy => by
            simpa [mem_closedBall] using hy.2)
      have hfreq : ∃ᶠ j in atTop, g (ψ j) t < h t + 1 :=
        frequently_lt_of_liminf_lt (by isBoundedDefault)
          (ENNReal.lt_add_right hht.ne one_ne_zero)
      obtain ⟨σ, hσ, hσg⟩ := extraction_of_frequently_atTop hfreq
      have hmassσ : (⨆ j, (Aj (ψ (σ j)) t).boundary.mass) < ∞ := by
        refine lt_of_le_of_lt (iSup_le fun j => ?_) (ENNReal.add_lt_top.2 ⟨hht, ENNReal.one_lt_top⟩)
        rw [← hSjA]
        exact (hgle (ψ (σ j)) t htI).trans (hσg j).le
      have hconvσ : WeaklyConvergesOn (fun j => (Aj (ψ (σ j)) t).boundary) (AB x t).boundary :=
        fun θ => (hconvA.boundary θ).comp hσ.tendsto_atTop
      have him' := hBLI (fun j => Aj (ψ (σ j)) t) (AB x t)
        (fun j => by rw [← hSjA]; exact ht2 (σ j)) hmassσ hconvσ
      rw [hSeq]
      exact him'
    have hall := ae_all_iff.2 key
    filter_upwards [hall] with t ht htpos
    obtain ⟨Nn, hNn⟩ := exists_nat_gt t
    exact ht Nn ⟨htpos, by linarith⟩
  set F : EuclideanSpace ℝ (Fin P) → ℝ → ℝ := fun x r => (μ (ball x r)).toReal ^ (((m + 1 : ℕ) : ℝ)⁻¹) with hFdef
  have hC : ∀ (x : EuclideanSpace ℝ (Fin P)) (κ δ : ℝ), 0 < κ → 0 < δ →
      (μ (ball x δ)).toReal < (κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1))) ^ (m + 1) →
      ∃ r ∈ Ioo 0 δ, IsIntegerMultiplicity (S x r) ∧ μ (sphere x r) = 0 ∧
        (S x r).mass ≤ ENNReal.ofReal (κ * F x r ^ m) := by
    intro x κ δ hκ hδ hsmall
    by_contra hcon
    push Not at hcon
    have hgood : ∀ᵐ t ∂(volume : Measure ℝ), 0 < t →
        IsIntegerMultiplicity (S x t) ∧ μ (sphere x t) = 0 := by
      filter_upwards [hB3 x, hsph x] with t h1 h2 ht using ⟨h1 ht, h2⟩
    set f : ℝ → ℝ := fun r => (μ (ball x r)).toReal with hf
    have hfnn : ∀ r, 0 ≤ f r := fun r => ENNReal.toReal_nonneg
    have hfmono : Monotone f := fun r₁ r₂ h =>
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (ball_subset_ball h))
    have hFmono : Monotone (F x) := fun r₁ r₂ h =>
      Real.rpow_le_rpow (hfnn r₁) (hfmono h) (by positivity)
    have hFnn : ∀ r, 0 ≤ F x r := fun r => Real.rpow_nonneg (hfnn r) _
    have hFpow : ∀ r, F x r ^ (m + 1) = f r := fun r =>
      Real.rpow_inv_natCast_pow (hfnn r) (Nat.succ_ne_zero m)
    have hFpos : ∀ t ∈ Ioo 0 δ, 0 < F x t := by
      intro t₀ ht₀
      by_contra hle
      have hF0 : F x t₀ = 0 := le_antisymm (not_lt.1 hle) (hFnn t₀)
      have hex : ∃ t ∈ Ioo 0 t₀, IsIntegerMultiplicity (S x t) ∧ μ (sphere x t) = 0 := by
        by_contra hno
        push Not at hno
        have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo 0 t₀ := by
          filter_upwards [hgood] with t ht htI
          obtain ⟨h1, h2⟩ := ht htI.1
          exact hno t htI h1 h2
        have h2 := measure_eq_zero_iff_ae_notMem.2 h1
        rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at h2
        linarith [ht₀.1]
      obtain ⟨t, ht, him, hsp⟩ := hex
      have hft : f t = 0 := by
        have h1 : f t ≤ f t₀ := hfmono ht.2.le
        have h0 : f t₀ = 0 := by rw [← hFpow t₀, hF0]; simp
        linarith [hfnn t]
      have hμt : μ (ball x t) = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hft with h | h
        · exact h
        · exact absurd h (measure_ne_top μ _)
      have hA0 : AB x t = 0 := by
        apply hzero_of_mass
        rw [hresmass _ _ (hAB x t), hballSet]
        exact hμt
      have hS0 : S x t = 0 := by
        rw [hSeq, hA0]
        apply CurrentOn.ext
        intro θ
        rfl
      have h1 := hcon t ⟨ht.1, ht.2.trans ht₀.2⟩ him hsp
      have h2 : (S x t).mass = 0 := by rw [hS0]; exact hmass_zero univ
      rw [h2] at h1
      exact absurd h1 (not_lt.2 bot_le)
    have hC2 : ∀ a b, 0 < a → a < b → b < δ → κ * (b - a) * F x a ^ m ≤ f b - f a := by
      intro a b ha hab hbδ
      have hmeasab : MeasurableSet
          {y | y ∈ (univ : Set (EuclideanSpace ℝ (Fin P))) ∧ a < dist y x ∧ dist y x < b} :=
        MeasurableSet.univ.inter ((measurableSet_lt measurable_const (hdm x)).inter
          (measurableSet_lt (hdm x) measurable_const))
      obtain ⟨R, hR⟩ := hμres _ hmeasab
      obtain ⟨g, hg, hgle, hgint⟩ := hSint x univ isOpen_univ (subset_refl _) 1 (hdder x) a b hab R hR
      have hRm : R.massOn univ ≤ μ (ball x b) - μ (ball x a) := by
        have h := hμmass _ R hR univ isOpen_univ (subset_univ _)
        rw [h, ← measure_sdiff (ball_subset_ball hab.le) measurableSet_ball.nullMeasurableSet
          (measure_ne_top μ _)]
        apply measure_mono
        rintro y ⟨-, -, hy1, hy2⟩
        exact ⟨mem_ball.2 hy2, fun h => (not_lt.2 hy1.le) (mem_ball.1 h)⟩
      have hlow : ENNReal.ofReal (κ * F x a ^ m) * volume (Ioo a b) ≤ ∫⁻ t in Ioo a b, g t := by
        rw [← setLIntegral_const]
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hgood] with t ht htI
        obtain ⟨him, hsp⟩ := ht (ha.trans htI.1)
        have h1 := hcon t ⟨ha.trans htI.1, htI.2.trans hbδ⟩ him hsp
        have h2 : (S x t).mass ≤ g t := hgle t htI
        have h3 : ENNReal.ofReal (κ * F x a ^ m) ≤ ENNReal.ofReal (κ * F x t ^ m) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hFnn a) (hFmono htI.1.le) m) hκ.le)
        exact h3.trans (h1.le.trans h2)
      have htot : ENNReal.ofReal (κ * F x a ^ m * (b - a)) ≤ μ (ball x b) - μ (ball x a) := by
        rw [ENNReal.ofReal_mul (by positivity), ← Real.volume_Ioo]
        refine hlow.trans (hgint.trans ?_)
        rw [ENNReal.coe_one, one_mul]
        exact hRm
      have hfin : μ (ball x b) - μ (ball x a) ≠ ∞ :=
        ne_top_of_le_ne_top (measure_ne_top μ (ball x b)) tsub_le_self
      have h := (ENNReal.ofReal_le_iff_le_toReal hfin).1 htot
      rw [ENNReal.toReal_sub_of_le (measure_mono (ball_subset_ball hab.le)) (measure_ne_top μ _)] at h
      calc κ * (b - a) * F x a ^ m = κ * F x a ^ m * (b - a) := by ring
        _ ≤ f b - f a := h
    set c : ℝ := κ / (2 ^ m * ((m : ℝ) + 1)) with hc
    have hcpos : 0 < c := by positivity
    have hstep : ∀ a s, 0 < a → 0 < s → a + s < δ → c * s ≤ F x a →
        F x a + c * s ≤ F x (a + s) := by
      intro a s ha hs hasδ hcs
      have hA := hFpos a ⟨ha, by linarith⟩
      have hAB : F x a ≤ F x (a + s) := hFmono (by linarith)
      by_cases h2 : F x (a + s) ≤ 2 * F x a
      · have h1 := hC2 a (a + s) ha (by linarith) hasδ
        rw [← hFpow, ← hFpow] at h1
        have hgeo : F x (a + s) ^ (m + 1) - F x a ^ (m + 1) ≤
            ((m : ℝ) + 1) * F x (a + s) ^ m * (F x (a + s) - F x a) := by
          rw [← geom_sum₂_mul]
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 hAB)
          calc ∑ i ∈ Finset.range (m + 1), F x (a + s) ^ i * F x a ^ (m + 1 - 1 - i)
              ≤ ∑ _i ∈ Finset.range (m + 1), F x (a + s) ^ m := by
                apply Finset.sum_le_sum
                intro i hi
                have hi' : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
                calc F x (a + s) ^ i * F x a ^ (m + 1 - 1 - i)
                    ≤ F x (a + s) ^ i * F x (a + s) ^ (m + 1 - 1 - i) :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hAB _)
                        (pow_nonneg (hA.le.trans hAB) _)
                  _ = F x (a + s) ^ m := by rw [← pow_add]; congr 1; omega
            _ = ((m : ℝ) + 1) * F x (a + s) ^ m := by simp
        have hBm : F x (a + s) ^ m ≤ 2 ^ m * F x a ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (hA.le.trans hAB) h2 m
        have hApos : 0 < F x a ^ m := pow_pos hA m
        have hkey : κ * s * F x a ^ m ≤
            (((m : ℝ) + 1) * 2 ^ m * (F x (a + s) - F x a)) * F x a ^ m := by
          calc κ * s * F x a ^ m = κ * (a + s - a) * F x a ^ m := by ring
            _ ≤ F x (a + s) ^ (m + 1) - F x a ^ (m + 1) := h1
            _ ≤ ((m : ℝ) + 1) * F x (a + s) ^ m * (F x (a + s) - F x a) := hgeo
            _ ≤ ((m : ℝ) + 1) * (2 ^ m * F x a ^ m) * (F x (a + s) - F x a) := by
                apply mul_le_mul_of_nonneg_right _ (sub_nonneg.2 hAB)
                exact mul_le_mul_of_nonneg_left hBm (by positivity)
            _ = (((m : ℝ) + 1) * 2 ^ m * (F x (a + s) - F x a)) * F x a ^ m := by ring
        have hks : κ * s ≤ ((m : ℝ) + 1) * 2 ^ m * (F x (a + s) - F x a) :=
          le_of_mul_le_mul_right hkey hApos
        have : c * s ≤ F x (a + s) - F x a := by
          rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          linarith
        linarith
      · push Not at h2
        linarith
    have hiter : ∀ (a₀ σ : ℝ), 0 < a₀ → 0 < σ → c * σ ≤ F x a₀ → ∀ k : ℕ,
        a₀ + k * σ < δ → F x a₀ + c * (k * σ) ≤ F x (a₀ + k * σ) := by
      intro a₀ σ ha₀ hσ hcσ k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        push_cast at hk
        have hk' : a₀ + k * σ < δ := by nlinarith
        have ih' := ih hk'
        have hstep' := hstep (a₀ + k * σ) σ (by positivity) hσ (by linarith)
          (hcσ.trans (hFmono (by nlinarith)))
        push_cast
        calc F x a₀ + c * ((k + 1) * σ) = (F x a₀ + c * (k * σ)) + c * σ := by ring
          _ ≤ F x (a₀ + k * σ) + c * σ := by linarith
          _ ≤ F x (a₀ + k * σ + σ) := hstep'
          _ = F x (a₀ + (k + 1) * σ) := by ring_nf
    have hF34 : c * δ / 4 ≤ F x (3 * δ / 4) := by
      have ha₀ : (0 : ℝ) < δ / 4 := by positivity
      have hFa₀ := hFpos (δ / 4) ⟨ha₀, by linarith⟩
      by_cases hbig : c * δ / 4 ≤ F x (δ / 4)
      · exact hbig.trans (hFmono (by linarith))
      · push Not at hbig
        set σ := F x (δ / 4) / c with hσdef
        have hσpos : 0 < σ := div_pos hFa₀ hcpos
        have hσlt : σ < δ / 4 := by
          rw [hσdef, div_lt_iff₀ hcpos]; linarith
        have hcσ : c * σ ≤ F x (δ / 4) := by
          rw [hσdef, mul_div_cancel₀ _ hcpos.ne']
        set k := ⌊(δ / 2) / σ⌋₊ with hkdef
        have hk1 : (k : ℝ) * σ ≤ δ / 2 := by
          have := Nat.floor_le (div_nonneg (by positivity : (0 : ℝ) ≤ δ / 2) hσpos.le)
          rw [← hkdef, le_div_iff₀ hσpos] at this
          exact this
        have hk2 : δ / 2 < ((k : ℝ) + 1) * σ := by
          have := Nat.lt_floor_add_one ((δ / 2) / σ)
          rw [← hkdef, div_lt_iff₀ hσpos] at this
          exact this
        have h := hiter (δ / 4) σ ha₀ hσpos hcσ k (by linarith)
        calc c * δ / 4 ≤ c * (k * σ) := by nlinarith
          _ ≤ F x (δ / 4) + c * (k * σ) := by linarith [hFnn (δ / 4)]
          _ ≤ F x (δ / 4 + k * σ) := h
          _ ≤ F x (3 * δ / 4) := hFmono (by linarith)
    have hfδ : (c * δ / 4) ^ (m + 1) ≤ f δ := by
      calc (c * δ / 4) ^ (m + 1) ≤ F x (3 * δ / 4) ^ (m + 1) :=
            pow_le_pow_left₀ (by positivity) hF34 _
        _ = f (3 * δ / 4) := hFpow _
        _ ≤ f δ := hfmono (by linarith)
    have hceq : c * δ / 4 = κ * δ / (4 * 2 ^ m * ((m : ℝ) + 1)) := by
      rw [hc, div_mul_eq_mul_div, div_div]
      congr 1
      ring
    rw [hceq] at hfδ
    exact absurd hsmall (not_lt.2 hfδ)
  have hIsoP : ∀ m' : ℕ, m = m' + 1 → ∃ c₁ : ℝ≥0,
      ∀ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 1),
      IsIntegerMultiplicity Z → IsCompact Z.support → Z.boundary = 0 →
      ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m' + 2), IsIntegerMultiplicity R ∧
        IsCompact R.support ∧ R.boundary = Z ∧
        R.mass ^ (((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ)) ≤ c₁ * Z.mass := by
    intro m' hm'
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, P = m' + 2 + ℓ := ⟨P - (m' + 2), by omega⟩
    subst hℓ
    exact hIso m' ℓ (by omega)
  have hD := positive_density_filling P m μ S AB F (fun x r => by rw [hFdef]) (fun x r y hy => (hSsupp x r hy).2) hSeq hIsoP hcomp hF2 hZD hmass_zero
  obtain ⟨κ, hκ, hDκ⟩ := hD
  exact positive_density_final P m μ T S AB F κ hκ hDκ euclNormLe hμuniv hμres hAB μ' v' hresval hresmass hsmul habs hC hrep hballSet
theorem positive_density_of_slicing_isoperimetric_boundary_limit : ∀ (P m : ℕ), m + 2 ≤ P → (∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : CurrentOn U (m + 1), (∀ W, IsCompactlyContainedOpen W U → T.massOn W < ∞ ∧ T.boundary.massOn W < ∞) → ∀ (f : EuclideanSpace ℝ (Fin P) → ℝ) (L : ℝ≥0), LipschitzOnWith L f U → ∃ S : ℝ → CurrentOn U m, (∀ t, IsSlice T f t (S t)) ∧ (∀ t, (S t).support ⊆ T.support ∩ {x | f x = t}) ∧ (IsIntegerMultiplicity T → ∀ᵐ t ∂(volume : Measure ℝ), IsIntegerMultiplicity (S t)) ∧ ∀ W, IsOpen W → W ⊆ U → ∀ LW : ℝ≥0, (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin P))), x ∈ W → ‖fderiv ℝ f x‖₊ ≤ LW) → ∀ a b : ℝ, a < b → ∀ R : CurrentOn U (m + 1), IsRestriction T {x | x ∈ U ∧ a < f x ∧ f x < b} R → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ t ∈ Ioo a b, (S t).massOn W ≤ g t) ∧ ∫⁻ t in Ioo a b, g t ≤ (LW : ℝ≥0∞) * R.massOn W) → (∀ m ℓ : ℕ, 1 ≤ ℓ → ∃ c : ℝ≥0, ∀ T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 2 + ℓ)))) (m + 1), IsIntegerMultiplicity T → IsCompact T.support → T.boundary = 0 → ∃ R : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 2 + ℓ)))) (m + 2), IsIntegerMultiplicity R ∧ IsCompact R.support ∧ R.boundary = T ∧ R.mass ^ (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) ≤ c * T.mass) → (∀ (Yj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegerMultiplicity (Yj j).boundary) → (⨆ j, (Yj j).boundary.mass) < ∞ → WeaklyConvergesOn (fun j => (Yj j).boundary) Y.boundary → IsIntegerMultiplicity Y.boundary) → ∀ (Tj : ℕ → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) (m + 1)), (∀ j, IsIntegerMultiplicity (Tj j)) → (∀ j, (Tj j).boundary = 0) → (⨆ j, (Tj j).mass) < ∞ → WeaklyConvergesOn Tj T → ∃ μ : Measure (EuclideanSpace ℝ (Fin P)), IsMassMeasure T μ ∧ ∀ᵐ x ∂μ, 0 < dimensionalUpperDensity μ.toOuterMeasure ((m + 1 : ℕ) : ℝ) (by positivity) univ x := by
  intro P m hmP hSlice hIso hBLI Tj T hTim hTbd hΛ hconv
  exact positive_density_aux P m hmP (show slicingHypothesis from hSlice) (show isoperimetricHypothesis from hIso) hBLI Tj T hTim hTbd hΛ hconv
end DifferentialGeometry.Analysis.GeometricMeasure.Currents

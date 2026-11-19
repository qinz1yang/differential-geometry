/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.IntervalProduct
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LipschitzPushforwardConvergence
public import DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.Integrality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.WeakLimitPositiveDensity
public import DifferentialGeometry.Analysis.GeometricMeasure.Slicing.MassBound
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

private theorem slice_testForm :
    ∀ (P m : ℕ) (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (P + 1)))) (m + 1)),
      ∃ φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m,
        Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin P) => (φ p.1 : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) p.2) ∧
        ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin P)) (v : Fin m → EuclideanSpace ℝ (Fin P)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin P)) m) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1))
              ((EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ (v i)))) := by
  intro P m η
  obtain ⟨ι, hι⟩ : ∃ ι : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin (P + 1)), ∀ w : EuclideanSpace ℝ (Fin P),
      ι w = (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
        (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ w)) := by
    let ιₗ : EuclideanSpace ℝ (Fin P) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P + 1)) :=
      { toFun := fun w => (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin P) ℝ w))
        map_add' := fun a b => by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp
        map_smul' := fun c a => by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp }
    exact ⟨LinearMap.toContinuousLinearMap ιₗ, fun w => rfl⟩
  have hΦ : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin P)),
      (EuclideanSpace.equiv (Fin (P + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin P) ℝ x))
        = s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (P + 1))) + ι x := by
    intro s x
    rw [hι]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  have hnorm : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin P)),
      ‖x‖ ≤ ‖s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (P + 1))) + ι x‖ := by
    intro s x
    rw [← hΦ, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    apply Real.sqrt_le_sqrt
    simp only [PiLp.continuousLinearEquiv_symm_apply, PiLp.toLp_apply, Fin.cons_zero,
      Fin.cons_succ, PiLp.continuousLinearEquiv_apply]
    exact le_add_of_nonneg_left (sq_nonneg _)
  set e₀ : EuclideanSpace ℝ (Fin (P + 1)) := EuclideanSpace.single 0 1
  obtain ⟨L, hL⟩ : ∃ L : Covector (EuclideanSpace ℝ (Fin (P + 1))) (m + 1) →L[ℝ] Covector (EuclideanSpace ℝ (Fin P)) m,
      ∀ (α : Covector (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) (v : Fin m → EuclideanSpace ℝ (Fin P)),
        L α v = α (Fin.cons e₀ fun i => ι (v i)) := by
    refine ⟨(ContinuousAlternatingMap.compContinuousLinearMapCLM ι).comp
      ((ContinuousLinearMap.apply ℝ (Covector (EuclideanSpace ℝ (Fin (P + 1))) m) e₀).comp
        (ContinuousAlternatingMap.curryLeftLI :
          Covector (EuclideanSpace ℝ (Fin (P + 1))) (m + 1) →ₗᵢ[ℝ] _).toContinuousLinearMap), ?_⟩
    intro α v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, ContinuousAlternatingMap.curryLeftLI_apply,
      ContinuousLinearMap.apply_apply, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    rfl
  have hηs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) :=
    η.2.1.1
  have hηc : HasCompactSupport (η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) := η.2.1.2
  have hΦc : ∀ s : ℝ, Continuous fun x : EuclideanSpace ℝ (Fin P) => s • e₀ + ι x := fun s =>
    continuous_const.add ι.continuous
  have htest : ∀ s : ℝ, (fun x : EuclideanSpace ℝ (Fin P) => L ((η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1))
      (s • e₀ + ι x))) ∈ TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) m := by
    intro s
    refine ⟨⟨?_, ?_⟩, subset_univ _⟩
    · exact L.contDiff.comp (hηs.comp (contDiff_const.add ι.contDiff))
    · obtain ⟨ρ, hρ⟩ := hηc.isCompact.isBounded.subset_closedBall 0
      have hK : IsCompact ((fun x : EuclideanSpace ℝ (Fin P) => s • e₀ + ι x) ⁻¹'
          tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1))) := by
        refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin P)) ρ).of_isClosed_subset
          ((isClosed_tsupport _).preimage (hΦc s)) ?_
        intro x hx
        have hx' := hρ hx
        rw [mem_closedBall, dist_zero_right] at hx' ⊢
        exact (hnorm s x).trans hx'
      refine hK.of_isClosed_subset (isClosed_tsupport _) ?_
      exact (tsupport_comp_subset (g := L) (map_zero L) _).trans
        (tsupport_comp_subset_preimage _ (hΦc s))
  refine ⟨fun s => ⟨_, htest s⟩, ?_, ?_⟩
  · change Continuous fun p : ℝ × EuclideanSpace ℝ (Fin P) =>
      L ((η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) (p.1 • e₀ + ι p.2))
    exact L.continuous.comp (hηs.continuous.comp
      ((continuous_fst.smul continuous_const).add (ι.continuous.comp continuous_snd)))
  · intro s x v
    change L ((η : EuclideanForm (EuclideanSpace ℝ (Fin (P + 1))) (m + 1)) (s • e₀ + ι x)) v = _
    rw [hL, hΦ s x]
    simp only [hι]

private theorem exists_mollifier :
    ∀ (P : ℕ) (σ : ℝ), 0 < σ → ∃ ρ : EuclideanSpace ℝ (Fin P) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ ∧
      HasCompactSupport ρ ∧ (∀ y, 0 ≤ ρ y) ∧ (∀ y : EuclideanSpace ℝ (Fin P), σ ≤ ‖y‖ → ρ y = 0) ∧
      ∫ y, ρ y = 1 := by
  intro P σ hσ
  let φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin P)) := ⟨σ / 2, σ, half_pos hσ, half_lt_self hσ⟩
  have hφi : Integrable φ := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hc : 0 < ∫ y, φ y := by
    rw [integral_pos_iff_support_of_nonneg (fun y => φ.nonneg) hφi, φ.support_eq]
    exact measure_ball_pos _ _ hσ
  refine ⟨fun y => (∫ y, φ y)⁻¹ * φ y, contDiff_const.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun y => mul_nonneg (inv_nonneg.2 hc.le) φ.nonneg,
    fun y hy => mul_eq_zero_of_right _ (φ.zero_of_le_dist (by rwa [dist_zero_right])), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hc.ne']

private theorem mollify_lipschitz :
    ∀ (m m' : ℕ) (F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (L : ℝ≥0), LipschitzWith L F → ∀ σ : ℝ, 0 < σ →
      ∃ Fs : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Fs ∧ LipschitzWith L Fs ∧
        (∀ x, ‖Fs x - F x‖ ≤ (L : ℝ) * σ) ∧
        (∀ (x : EuclideanSpace ℝ (Fin m)) (Λ' : ℝ≥0), LipschitzOnWith Λ' F (ball x (2 * σ)) →
          LipschitzOnWith Λ' Fs (ball x σ) ∧ ‖fderiv ℝ Fs x‖ ≤ (Λ' : ℝ) ∧
            ‖Fs x - F x‖ ≤ (Λ' : ℝ) * σ) ∧
        ∀ (x : EuclideanSpace ℝ (Fin m)) (i : Fin m') (c : ℝ), (∀ y ∈ ball x σ, F y i = c) → Fs x i = c := by
  intro m m' F L hF σ hσ
  obtain ⟨ρ, hρs, hρc, hρ0, hρz, hρ1⟩ :=
    exists_mollifier m (σ / 2) (half_pos hσ)
  have hρi : Integrable ρ := hρs.continuous.integrable_of_hasCompactSupport hρc
  let Fs : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m') := fun x => ∫ w, ρ w • F (x - w)
  have hint : ∀ x, Integrable (fun w => ρ w • F (x - w)) := fun x =>
    (hρs.continuous.smul (hF.continuous.comp (continuous_const.sub continuous_id))
      ).integrable_of_hasCompactSupport hρc.smul_right
  have hbound : ∀ (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (B : ℝ), (∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ < σ / 2 → ‖G w‖ ≤ B) →
      ‖∫ w, ρ w • G w‖ ≤ B := by
    intro G B hG
    calc ‖∫ w, ρ w • G w‖ ≤ ∫ w, ρ w * B := by
          refine norm_integral_le_of_norm_le (hρi.mul_const B) (Eventually.of_forall fun w => ?_)
          by_cases hw : ‖w‖ < σ / 2
          · rw [norm_smul, Real.norm_of_nonneg (hρ0 w)]
            exact mul_le_mul_of_nonneg_left (hG w hw) (hρ0 w)
          · rw [hρz w (not_lt.1 hw), zero_smul, norm_zero, zero_mul]
      _ = B := by rw [integral_mul_const, hρ1, one_mul]
  have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Fs := by
    have : Fs = convolution ρ F (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
      funext x
      rw [convolution_lsmul]
    rw [this]
    exact hρc.contDiff_convolution_left _ hρs hF.continuous.locallyIntegrable
  have hE : ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (Λ' : ℝ≥0), LipschitzOnWith Λ' F U → ∀ y y' : EuclideanSpace ℝ (Fin m),
      (∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ < σ / 2 → y - w ∈ U ∧ y' - w ∈ U) →
        ‖Fs y - Fs y'‖ ≤ Λ' * ‖y - y'‖ := by
    intro U Λ' hU y y' hyy'
    have : Fs y - Fs y' = ∫ w, ρ w • (F (y - w) - F (y' - w)) := by
      simp only [Fs, smul_sub]
      rw [integral_sub (hint y) (hint y')]
    rw [this]
    refine hbound _ _ fun w hw => ?_
    obtain ⟨h1, h2⟩ := hyy' w hw
    calc ‖F (y - w) - F (y' - w)‖ ≤ Λ' * ‖(y - w) - (y' - w)‖ := hU.norm_sub_le h1 h2
      _ = Λ' * ‖y - y'‖ := by rw [sub_sub_sub_cancel_right]
  have hC : ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (Λ' : ℝ≥0), LipschitzOnWith Λ' F U → ∀ x : EuclideanSpace ℝ (Fin m), x ∈ U →
      (∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ < σ / 2 → x - w ∈ U) → ‖Fs x - F x‖ ≤ Λ' * σ := by
    intro U Λ' hU x hx hxw
    have h1 : ∫ w, ρ w • F x = F x := by rw [integral_smul_const, hρ1, one_smul]
    have : Fs x - F x = ∫ w, ρ w • (F (x - w) - F x) := by
      simp only [Fs, smul_sub]
      rw [integral_sub (hint x) (hρi.smul_const (F x)), h1]
    rw [this]
    refine hbound _ _ fun w hw => ?_
    calc ‖F (x - w) - F x‖ ≤ Λ' * ‖(x - w) - x‖ := hU.norm_sub_le (hxw w hw) hx
      _ = Λ' * ‖w‖ := by rw [sub_sub_cancel_left, norm_neg]
      _ ≤ Λ' * σ := by gcongr; linarith
  refine ⟨Fs, hsmooth, ?_, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact hE univ L hF.lipschitzOnWith y y' fun w _ => ⟨mem_univ _, mem_univ _⟩
  · exact fun x => hC univ L hF.lipschitzOnWith x (mem_univ _) fun w _ => mem_univ _
  · intro x Λ' hΛ
    have hmem : ∀ y ∈ ball x σ, ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ < σ / 2 → y - w ∈ ball x (2 * σ) := by
      intro y hy w hw
      rw [mem_ball, dist_eq_norm] at hy ⊢
      calc ‖y - w - x‖ = ‖(y - x) - w‖ := by rw [sub_right_comm]
        _ ≤ ‖y - x‖ + ‖w‖ := norm_sub_le _ _
        _ < 2 * σ := by linarith
    have hLoc : LipschitzOnWith Λ' Fs (ball x σ) := by
      refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact hE _ Λ' hΛ y y' fun w hw => ⟨hmem y hy w hw, hmem y' hy' w hw⟩
    refine ⟨hLoc, norm_fderiv_le_of_lipschitzOn ℝ (ball_mem_nhds x hσ) hLoc, ?_⟩
    exact hC _ Λ' hΛ x (mem_ball_self (by linarith)) (hmem x (mem_ball_self hσ))
  · intro x i c hc
    have h1 : Fs x i = ∫ w, ρ w * F (x - w) i := by
      have := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m') →L[ℝ] ℝ).integral_comp_comm (hint x)
      simpa [Fs] using this.symm
    rw [h1]
    have h2 : ∀ w, ρ w * F (x - w) i = ρ w * c := by
      intro w
      by_cases hw : ‖w‖ < σ / 2
      · rw [hc (x - w) (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)]
      · rw [hρz w (not_lt.1 hw), zero_mul, zero_mul]
    simp_rw [h2]
    rw [integral_mul_const, hρ1, one_mul]
private theorem covector_comp_eq_zero :
    ∀ (m m' k : ℕ) (α : IncreasingMultiIndex k m') (γ : EuclideanSpace ℝ (Fin m') [⋀^Fin k]→L[ℝ] ℝ) (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m')), γ (fun j => EuclideanSpace.single (α j) (1 : ℝ)) = 0 → (∀ (v : EuclideanSpace ℝ (Fin m)) (i : Fin m'), i ∉ range α → T v i = 0) → γ.compContinuousLinearMap T = 0 := by
  intro m m' k α γ T hγ hT
  let S : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m') :=
    Fintype.linearCombination ℝ fun q => EuclideanSpace.single (α q) (1 : ℝ)
  have hfac : ∀ v, T v = S fun q => T v (α q) := by
    intro v
    refine PiLp.ext fun i => ?_
    simp only [S, Fintype.linearCombination_apply, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hi : i ∈ range α
    · obtain ⟨q₀, rfl⟩ := hi
      simp [α.injective.eq_iff]
    · rw [hT v i hi, Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hi ⟨q, h.symm⟩]
  have h0 : γ.toAlternatingMap.compLinearMap S = 0 := by
    have hb : (fun q => S (Pi.basisFun ℝ (Fin k) q)) =
        fun j => EuclideanSpace.single (α j) (1 : ℝ) := by
      funext q
      simp [S]
    rw [← AlternatingMap.map_basis_eq_zero_iff (Pi.basisFun ℝ (Fin k)),
      AlternatingMap.compLinearMap_apply, ContinuousAlternatingMap.coe_toAlternatingMap, hb]
    exact hγ
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  rw [show ⇑T ∘ v = fun p => S fun q => T (v p) (α q) from funext fun p => hfac (v p)]
  exact AlternatingMap.congr_fun h0 fun p q => T (v p) (α q)
private theorem lipschitz_smooth_approx :
    ∀ (m m' : ℕ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (A : Set (EuclideanSpace ℝ (Fin m))) (δ : ℝ), 0 < δ →
      LipschitzOnWith Λ G (thickening δ A) →
      ∃ (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (L : ℝ≥0),
        LipschitzWith L G' ∧ EqOn G' G (thickening δ A) ∧
        (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj j)) ∧ (∀ j, LipschitzWith L (Gj j)) ∧
        TendstoUniformly Gj G' atTop ∧
        (∀ j, ∀ x ∈ thickening (δ / 2) A, ‖fderiv ℝ (Gj j) x‖ ≤ Λ) ∧
        ∀ (k : ℕ) (α : IncreasingMultiIndex k m') (z : EuclideanSpace ℝ (Fin m'))
          (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ε : ℝ), 0 < ε →
          (∀ x ∈ thickening ε A,
            G x ∈ thickening ε (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k)) →
              ∀ i, i ∉ range α → G x i = z i) →
          (∀ y, (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) y
            (fun j => EuclideanSpace.single (α j) (1 : ℝ)) = 0) →
          ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ x ∈ thickening r A,
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj j x)).compContinuousLinearMap
              (fderiv ℝ (Gj j) x) = 0 := by
  intro m m' G Λ A δ hδ hG
  obtain ⟨G', L, hG'L, hG'⟩ : ∃ (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (L : ℝ≥0),
      LipschitzWith L G' ∧ EqOn G' G (thickening δ A) :=
    let ⟨G', hG'L, hGG'⟩ := hG.extend_finite_dimension
    ⟨G', _, hG'L, hGG'.symm⟩
  obtain ⟨σ, hσ, hσδ, hσ0⟩ : ∃ σ : ℕ → ℝ, (∀ j, 0 < σ j) ∧ (∀ j, σ j ≤ δ / 8) ∧
      Tendsto σ atTop (𝓝 0) := by
    refine ⟨fun j => δ / 8 * (1 / ((j : ℝ) + 1)), fun j => by positivity, fun j => ?_, ?_⟩
    · dsimp only
      rw [mul_one_div]
      exact div_le_self (by positivity) (by linarith [j.cast_nonneg (α := ℝ)])
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 8)
  choose Gj hGj hGjL hGjG' hGjloc hGjc using fun j =>
    mollify_lipschitz m m' G' L hG'L (σ j) (hσ j)
  have hball : ∀ j, ∀ x ∈ thickening (δ / 2) A, ball x (2 * σ j) ⊆ thickening δ A :=
    fun j x hx => (ball_subset_thickening hx (2 * σ j)).trans
      ((thickening_thickening_subset (2 * σ j) (δ / 2) A).trans
        (thickening_mono (by linarith [hσδ j]) A))
  have hlocal : ∀ j, ∀ x ∈ thickening (δ / 2) A, LipschitzOnWith Λ G' (ball x (2 * σ j)) :=
    fun j x hx => LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => by
      rw [hG' (hball j x hx hy), hG' (hball j x hx hy')]
      exact hG.dist_le_mul y (hball j x hx hy) y' (hball j x hx hy')
  refine ⟨G', Gj, L, hG'L, hG', hGj, hGjL, ?_,
    fun j x hx => (hGjloc j x Λ (hlocal j x hx)).2.1, ?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hL := hσ0.const_mul (L : ℝ)
    rw [mul_zero] at hL
    filter_upwards [hL.eventually_lt_const hη] with j hj x
    rw [dist_comm, dist_eq_norm]
    exact (hGjG' j x).trans_lt hj
  intro k α z ω ε hε hH1 hH2
  obtain ⟨μ, hμ, hμε, hμδ⟩ : ∃ μ : ℝ, 0 < μ ∧ μ ≤ ε ∧ μ ≤ δ :=
    ⟨min ε δ, lt_min hε hδ, min_le_left _ _, min_le_right _ _⟩
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  refine ⟨μ / 4, by positivity, ?_⟩
  have hc : 0 < min (μ / 8) (ε / (4 * Λ + 4)) := lt_min (by positivity) (by positivity)
  filter_upwards [hσ0.eventually_lt_const hc] with j hj x hx
  have hj1 : σ j < μ / 8 := hj.trans_le (min_le_left _ _)
  have hj2 : σ j * (4 * Λ + 4) < ε :=
    (lt_div_iff₀ (by positivity)).1 (hj.trans_le (min_le_right _ _))
  have hx2 : x ∈ thickening (δ / 2) A := thickening_mono (by linarith) A hx
  have hxδ : x ∈ thickening δ A := thickening_mono (by linarith) A hx
  by_cases hsupp : Gj j x ∈ tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k)
  · refine covector_comp_eq_zero m m' k α _ _ (hH2 _) fun v i hi => ?_
    have hnormal : ∀ y ∈ ball x (2 * σ j), G' y i = z i := by
      intro y hy
      have hyA : y ∈ thickening (2 * σ j + μ / 4) A :=
        thickening_thickening_subset (2 * σ j) (μ / 4) A (ball_subset_thickening hx _ hy)
      have hyδ : y ∈ thickening δ A := thickening_mono (by linarith) A hyA
      rw [hG' hyδ]
      refine hH1 y (thickening_mono (by linarith) A hyA) ?_ i hi
      refine mem_thickening_iff.2 ⟨Gj j x, hsupp, ?_⟩
      have h1 : dist (G y) (G x) ≤ Λ * dist y x := hG.dist_le_mul y hyδ x hxδ
      have h2 : ‖Gj j x - G' x‖ ≤ Λ * σ j := (hGjloc j x Λ (hlocal j x hx2)).2.2
      rw [hG' hxδ, ← dist_eq_norm] at h2
      have h3 : dist y x < 2 * σ j := hy
      calc dist (G y) (Gj j x) ≤ dist (G y) (G x) + dist (Gj j x) (G x) :=
            dist_triangle_right _ _ _
        _ ≤ Λ * (2 * σ j) + Λ * σ j :=
            add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3.le hΛ)) h2
        _ < ε := by nlinarith [mul_nonneg hΛ (hσ j).le, hσ j]
    have hconst : (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m') →L[ℝ] ℝ) ∘ Gj j =ᶠ[𝓝 x] fun _ => z i :=
      Filter.mem_of_superset (ball_mem_nhds x (hσ j)) fun x' hx' =>
        hGjc j x' i (z i) fun y hy => hnormal y (by
          rw [mem_ball] at hx' hy ⊢
          linarith [dist_triangle y x' x])
    have hD := ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin m') →L[ℝ] ℝ).hasFDerivAt.comp x
      (((hGj j).differentiable (by simp)).differentiableAt.hasFDerivAt)).unique
      ((hasFDerivAt_const (z i) x).congr_of_eventuallyEq hconst)
    simpa using congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ => T v) hD
  · rw [image_eq_zero_of_notMem_tsupport hsupp]
    ext v
    simp
private theorem proper_transfer :
    (∀ (m m' : ℕ) (G g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (F : Set (EuclideanSpace ℝ (Fin m))) (d : ℝ), IsClosed F → Continuous g → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ F)) → (∀ x ∈ F, dist (g x) (G x) ≤ d) → ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (g ⁻¹' K ∩ F)) ∧ (∀ (m m' : ℕ) (G F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (F : Set (EuclideanSpace ℝ (Fin m))) (d : ℝ), IsClosed F → Continuous F₀ → Continuous F₁ → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ F)) → (∀ x ∈ F, dist (F₀ x) (G x) ≤ d) → (∀ x ∈ F, dist (F₁ x) (G x) ≤ d) → ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ F})) := by
  refine ⟨?_, ?_⟩
  · intro m m' G g F d hF hg hG hd K hK
    refine (hG _ (hK.cthickening (r := d))).of_isClosed_subset
      ((hK.isClosed.preimage hg).inter hF) ?_
    rintro x ⟨hxK, hxF⟩
    exact ⟨mem_cthickening_of_dist_le (G x) (g x) d K hxK ((dist_comm _ _).trans_le (hd x hxF)),
      hxF⟩
  · intro m m' G F₀ F₁ F d hF hF₀ hF₁ hG hd₀ hd₁ K hK
    set e := EuclideanSpace.equiv (Fin (m + 1)) ℝ
    set e' := EuclideanSpace.equiv (Fin m) ℝ
    have ht : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) => e y 0 := (continuous_apply 0).comp e.continuous
    have htl : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) => e'.symm (Fin.tail (e y)) :=
      e'.symm.continuous.comp (continuous_pi fun i => (continuous_apply i.succ).comp e.continuous)
    have hH : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ (e'.symm (Fin.tail (e y))) +
        e y 0 • (F₁ (e'.symm (Fin.tail (e y))) - F₀ (e'.symm (Fin.tail (e y)))) :=
      (hF₀.comp htl).add (ht.smul ((hF₁.comp htl).sub (hF₀.comp htl)))
    have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin m) => e.symm (Fin.cons p.1 (e' p.2) : Fin (m + 1) → ℝ) :=
      e.symm.continuous.comp
        (continuous_fst.finCons (A := fun _ => ℝ) (e'.continuous.comp continuous_snd))
    refine (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (hG _ (hK.cthickening (r := d)))).image hc).of_isClosed_subset
      ((hK.isClosed.preimage hH).inter ((isClosed_Icc.preimage ht).inter (hF.preimage htl))) ?_
    rintro y ⟨hyK, hyt, hyF⟩
    refine ⟨(e y 0, e'.symm (Fin.tail (e y))), ⟨hyt, ?_, hyF⟩, ?_⟩
    · have hmem := (convex_closedBall (G (e'.symm (Fin.tail (e y)))) d).add_smul_sub_mem
        (mem_closedBall.2 (hd₀ _ hyF)) (mem_closedBall.2 (hd₁ _ hyF)) hyt
      exact mem_cthickening_of_dist_le _ _ d K hyK
        ((dist_comm _ _).trans_le (mem_closedBall.1 hmem))
    · change e.symm (Fin.cons (e y 0) (e' (e'.symm (Fin.tail (e y))))) = y
      rw [e'.apply_symm_apply, Fin.cons_self_tail, e.symm_apply_apply]
private theorem reference_sequence : (∀ (m m' : ℕ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (A : Set (EuclideanSpace ℝ (Fin m))) (δ : ℝ), 0 < δ → LipschitzOnWith Λ G (thickening δ A) → ∃ (G' : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (L : ℝ≥0), LipschitzWith L G' ∧ EqOn G' G (thickening δ A) ∧ (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj j)) ∧ (∀ j, LipschitzWith L (Gj j)) ∧ TendstoUniformly Gj G' atTop ∧ (∀ j, ∀ x ∈ thickening (δ / 2) A, ‖fderiv ℝ (Gj j) x‖ ≤ Λ) ∧ ∀ (k : ℕ) (α : IncreasingMultiIndex k m') (z : EuclideanSpace ℝ (Fin m')) (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ε : ℝ), 0 < ε → (∀ x ∈ thickening ε A, G x ∈ thickening ε (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k)) → ∀ i, i ∉ range α → G x i = z i) → (∀ y, (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) y (fun j => EuclideanSpace.single (α j) (1 : ℝ)) = 0) → ∃ r : ℝ, 0 < r ∧ ∀ᶠ j in atTop, ∀ x ∈ thickening r A, ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj j x)).compContinuousLinearMap (fderiv ℝ (Gj j) x) = 0) → (∀ (m m' : ℕ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (F : Set (EuclideanSpace ℝ (Fin m))), 0 < r → IsClosed F → LipschitzOnWith Λ G (thickening r F) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ F)) → ∃ Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'), (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) ∧ (∀ n, ∀ x ∈ thickening (r / 2) F, ‖fderiv ℝ (Gj n) x‖ ≤ Λ) ∧ TendstoUniformlyOn Gj G atTop (thickening (r / 2) F) ∧ ∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ F)) := by
  intro hSA m m' G Λ r F hr hF hG hprop
  obtain ⟨G', Gj, L, -, hG'G, hsmooth, -, hconv, hderiv, -⟩ := hSA m m' G Λ F r hr hG
  have hsub : thickening (r / 2) F ⊆ thickening r F := thickening_mono (half_le_self hr.le) F
  have hconvG : TendstoUniformlyOn Gj G atTop (thickening (r / 2) F) :=
    hconv.tendstoUniformlyOn.congr_right (hG'G.mono hsub)
  refine ⟨Gj, hsmooth, hderiv, hconvG, ?_⟩
  have hFsub : F ⊆ thickening (r / 2) F := self_subset_thickening (half_pos hr) F
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hconvG 1 one_pos] with n hn
  exact proper_transfer.1 m m' G (Gj n) F 1 hF (hsmooth n).continuous hprop
    fun x hx => by
      rw [dist_comm]
      exact (hn x (hFsub hx)).le
private theorem affine_homotopy : ∀ (m m' : ℕ) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), G = (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) → (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) = F₀ ∧ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) = F₁ ∧ (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) := by
  intro m m' F₀ F₁ G hG
  subst hG
  refine ⟨funext fun x => ?_, funext fun x => ?_, fun h₀ h₁ => ?_⟩
  · change F₀ x + (0 : ℝ) • (F₁ x - F₀ x) = F₀ x
    rw [zero_smul, add_zero]
  · change F₀ x + (1 : ℝ) • (F₁ x - F₀ x) = F₁ x
    rw [one_smul, add_sub_cancel]
  · have htail : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Fin.tail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ ℝ i.succ
    have htl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
        (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) :=
      (EuclideanSpace.equiv (Fin m) ℝ).symm.contDiff.comp
        (htail.comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).contDiff)
    have ht : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
        EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin (m + 1))).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).contDiff
    exact (h₀.comp htl).add (ht.smul ((h₁.comp htl).sub (h₀.comp htl)))
private theorem comparison_core_estimate : (∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), X.mass < ∞ → ∃ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1), ∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ((∀ (m m' : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) 0) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1)) x = ((extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0)) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → X η₁ - X η₀ = Z η') ∧ (∀ (m m' j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) (Z' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ((j + 1) + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) ((j + 1) + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin j → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z' η = ∫ s in (0 : ℝ)..1, X.boundary (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1)) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) (θ' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1 + 1)) x = ((extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1))) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (θ' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → X η₁ - X η₀ = Z η' + Z' θ') ∧ (∀ (m m' k : ℕ), ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (s L B : ℝ), 0 ≤ s → 0 ≤ L → 0 ≤ B → X.mass ≤ ENNReal.ofReal B → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ → IsOpen O → X.support ⊆ O → (∀ x ∈ O, dist (F₁ x) (F₀ x) ≤ s) → (∀ x ∈ O, ‖fderiv ℝ F₀ x‖ ≤ L) → (∀ x ∈ O, ‖fderiv ℝ F₁ x‖ ≤ L) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ X.support)) → ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (k + 1)) (C : ℝ) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)), (∀ y, euclideanCovectorNorm ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) y) ≤ C) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) x = ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)).compContinuousLinearMap (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)) → |Z η'| ≤ c * s * L ^ k * B * C)) → ∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), X.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 → HEq Y X → Y.boundary.mass < ∞) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (L : ℝ), 0 ≤ L → ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (s : ℝ) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ → IsOpen O → X.support ⊆ O → 0 ≤ s → (∀ x ∈ O, dist (F₁ x) (F₀ x) ≤ s) → (∀ x ∈ O, ‖fderiv ℝ F₀ x‖ ≤ L) → (∀ x ∈ O, ‖fderiv ℝ F₁ x‖ ≤ L) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ X.support)) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (F₀ x)).compContinuousLinearMap (fderiv ℝ F₀ x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (F₁ x)).compContinuousLinearMap (fderiv ℝ F₁ x)) → |X η₁ - X η₀| ≤ C₀ * s := by
  intro hProd hSH m m' k X hXm hbd ω L hL
  obtain ⟨hE0, hE1, hAff⟩ := hSH
  obtain ⟨Z, hZ⟩ := hProd m k X hXm
  obtain ⟨c, hc0, hc⟩ := hAff m m' k
  obtain ⟨C₁, hC₁0, hC₁⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.TestFormOn.exists_covectorEuclideanNorm_le m' (k + 1) univ
    (extDerivTestOn univ k ω)
  obtain ⟨B, hB0, hXB⟩ : ∃ B : ℝ, 0 ≤ B ∧ X.mass ≤ ENNReal.ofReal B :=
    ⟨X.mass.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hXm.ne).ge⟩
  cases k with
  | zero =>
    refine ⟨c * B * C₁, mul_nonneg (mul_nonneg hc0 hB0) hC₁0.le, ?_⟩
    intro F₀ F₁ O s η₀ η₁ hF₀ hF₁ hO hXO hs hdist hD₀ hD₁ hF₀p hHp hη₀ hη₁
    set H : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m') := fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) +
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) •
          (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) -
            F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)))) with hH
    obtain ⟨hH₀, hH₁, hHs⟩ := affine_homotopy m m' F₀ F₁ H hH
    have hHsm := hHs hF₀ hF₁
    obtain ⟨η', -, N, hN, hXN, -, -, hη', -⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm
      (m + 1) m' (0 + 1) univ univ _ H isOpen_univ (subset_univ _) hHsm
      (fun K hK _ => hHp K hK) (extDerivTestOn univ 0 ω)
    rw [hE0 m m' X Z H hXm hZ hHsm hHp ω η₀ η₁ η' (by rw [hH₀]; exact hη₀)
      (by rw [hH₁]; exact hη₁) ⟨N, hN, hXN, hη'⟩]
    calc |Z η'| ≤ c * s * L ^ 0 * B * C₁ :=
          hc X Z F₀ F₁ O s L B hs hL hB0 hXB hZ hF₀ hF₁ hO hXO hdist hD₀ hD₁ hF₀p
            (extDerivTestOn univ 0 ω) C₁ η' hC₁ ⟨N, hN, hXN, hη'⟩
      _ = c * B * C₁ * s := by ring
  | succ j =>
    have hbm : X.boundary.mass < ∞ := hbd j X rfl HEq.rfl
    obtain ⟨B', hB'0, hXB'⟩ : ∃ B' : ℝ, 0 ≤ B' ∧ X.boundary.mass ≤ ENNReal.ofReal B' :=
      ⟨X.boundary.mass.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hbm.ne).ge⟩
    obtain ⟨Z', hZ'⟩ := hProd m j X.boundary hbm
    obtain ⟨c', hc'0, hc'⟩ := hAff m m' j
    obtain ⟨C₂, hC₂0, hC₂⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.TestFormOn.exists_covectorEuclideanNorm_le m' (j + 1) univ ω
    have hsub : X.boundary.support ⊆ X.support := DifferentialGeometry.Analysis.GeometricMeasure.Currents.support_boundary_subset m j univ X
    have hcl : IsClosed X.boundary.support := isClosed_univ.sdiff X.boundary.isOpen_zeroRegion
    refine ⟨c * L ^ (j + 1) * B * C₁ + c' * L ^ j * B' * C₂,
      add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (pow_nonneg hL _)) hB0) hC₁0.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hc'0 (pow_nonneg hL _)) hB'0) hC₂0.le), ?_⟩
    intro F₀ F₁ O s η₀ η₁ hF₀ hF₁ hO hXO hs hdist hD₀ hD₁ hF₀p hHp hη₀ hη₁
    set H : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m') := fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) +
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) •
          (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) -
            F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)))) with hH
    obtain ⟨hH₀, hH₁, hHs⟩ := affine_homotopy m m' F₀ F₁ H hH
    have hHsm := hHs hF₀ hF₁
    obtain ⟨η', -, N, hN, hXN, -, -, hη', -⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm
      (m + 1) m' (j + 1 + 1) univ univ _ H isOpen_univ (subset_univ _) hHsm
      (fun K hK _ => hHp K hK) (extDerivTestOn univ (j + 1) ω)
    obtain ⟨θ', -, N', hN', hXN', -, -, hθ', -⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm
      (m + 1) m' (j + 1) univ univ _ H isOpen_univ (subset_univ _) hHsm
      (fun K hK _ => hHp K hK) ω
    rw [hE1 m m' j X Z Z' H hXm hZ hZ' hHsm hHp ω η₀ η₁ η' θ' (by rw [hH₀]; exact hη₀)
      (by rw [hH₁]; exact hη₁) ⟨N, hN, hXN, hη'⟩ ⟨N', hN', hXN', hθ'⟩]
    have hest : |Z η'| ≤ c * s * L ^ (j + 1) * B * C₁ :=
      hc X Z F₀ F₁ O s L B hs hL hB0 hXB hZ hF₀ hF₁ hO hXO hdist hD₀ hD₁ hF₀p
        (extDerivTestOn univ (j + 1) ω) C₁ η' hC₁ ⟨N, hN, hXN, hη'⟩
    have hF₀p' : ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ X.boundary.support) := by
      intro K hK
      have h := (hF₀p K hK).inter_right hcl
      rwa [inter_assoc, inter_eq_right.mpr hsub] at h
    have hest' : |Z' θ'| ≤ c' * s * L ^ j * B' * C₂ :=
      hc' X.boundary Z' F₀ F₁ O s L B' hs hL hB'0 hXB' hZ' hF₀ hF₁ hO (hsub.trans hXO) hdist hD₀
        hD₁ hF₀p' ω C₂ θ' hC₂ ⟨N', hN', fun y hy => hXN' ⟨hy.1, hsub hy.2⟩, hθ'⟩
    calc |Z η' + Z' θ'| ≤ |Z η'| + |Z' θ'| := abs_add_le _ _
      _ ≤ c * s * L ^ (j + 1) * B * C₁ + c' * s * L ^ j * B' * C₂ := add_le_add hest hest'
      _ = (c * L ^ (j + 1) * B * C₁ + c' * L ^ j * B' * C₂) * s := by ring
private theorem comparison : (∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), X.mass < ∞ → ∃ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1), ∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ((∀ (m m' : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) 0) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1)) x = ((extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0)) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → X η₁ - X η₀ = Z η') ∧ (∀ (m m' j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) (Z' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ((j + 1) + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) ((j + 1) + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin j → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z' η = ∫ s in (0 : ℝ)..1, X.boundary (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1)) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) (θ' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1 + 1)) x = ((extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1))) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (θ' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → X η₁ - X η₀ = Z η' + Z' θ') ∧ (∀ (m m' k : ℕ), ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (s L B : ℝ), 0 ≤ s → 0 ≤ L → 0 ≤ B → X.mass ≤ ENNReal.ofReal B → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ → IsOpen O → X.support ⊆ O → (∀ x ∈ O, dist (F₁ x) (F₀ x) ≤ s) → (∀ x ∈ O, ‖fderiv ℝ F₀ x‖ ≤ L) → (∀ x ∈ O, ‖fderiv ℝ F₁ x‖ ≤ L) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ X.support)) → ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (k + 1)) (C : ℝ) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)), (∀ y, euclideanCovectorNorm ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) y) ≤ C) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) x = ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)).compContinuousLinearMap (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)) → |Z η'| ≤ c * s * L ^ k * B * C)) → (∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 → HEq Y X → Y.boundary.mass < ∞) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) → ∀ (Gj Gj' : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O O' : Set (EuclideanSpace ℝ (Fin m))) (L L' : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → IsOpen O' → X.support ⊆ O' → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj' n)) → (∀ᶠ n in atTop, ∀ x ∈ O', ‖fderiv ℝ (Gj' n) x‖ ≤ L') → TendstoUniformlyOn Gj' G atTop O' → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj ηj' : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj' n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj' n x)).compContinuousLinearMap (fderiv ℝ (Gj' n) x)) → Tendsto (fun n => X (ηj' n) - X (ηj n)) atTop (𝓝 0)) := by
  intro hProd hSH m m' k X G hXm hbd hG Gj Gj' O O' L L' hO hXO hGj hGjL hGjU hO' hXO' hGj'
    hGjL' hGjU' ω ηj ηj' hηj hηj'
  obtain ⟨C₀, hC₀, hcore⟩ := comparison_core_estimate hProd hSH m m' k X hXm hbd ω
    (max (max L L') 0) (le_max_right _ _)
  have hXc : IsClosed X.support := isClosed_univ.sdiff X.isOpen_zeroRegion
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hpos : 0 < 2 * C₀ + 1 := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = δ / (2 * C₀ + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ div_pos hδ hpos
  filter_upwards [hGjL, hGjL', Metric.tendstoUniformlyOn_iff.1 hGjU ε hε0,
    Metric.tendstoUniformlyOn_iff.1 hGjU' ε hε0, hηj, hηj'] with n hL hL' hd hd' hc hc'
  have hd₀ : ∀ x ∈ X.support, dist (Gj n x) (G x) ≤ ε := fun x hx =>
    (dist_comm _ _).trans_le (hd x (hXO hx)).le
  have hd₁ : ∀ x ∈ X.support, dist (Gj' n x) (G x) ≤ ε := fun x hx =>
    (dist_comm _ _).trans_le (hd' x (hXO' hx)).le
  have hest : |X (ηj' n) - X (ηj n)| ≤ C₀ * (2 * ε) :=
    hcore (Gj n) (Gj' n) (O ∩ O') (2 * ε) (ηj n) (ηj' n) (hGj n) (hGj' n) (hO.inter hO')
      (subset_inter hXO hXO') (by linarith)
      (fun x hx => by
        linarith [dist_triangle (Gj' n x) (G x) (Gj n x), dist_comm (Gj' n x) (G x),
          hd x hx.1, hd' x hx.2])
      (fun x hx => (hL x hx.1).trans ((le_max_left L L').trans (le_max_left _ 0)))
      (fun x hx => (hL' x hx.2).trans ((le_max_right L L').trans (le_max_left _ 0)))
      (proper_transfer.1 m m' G (Gj n) X.support ε hXc (hGj n).continuous
        hG hd₀)
      (proper_transfer.2 m m' G (Gj n) (Gj' n) X.support ε hXc
        (hGj n).continuous (hGj' n).continuous hG hd₀ hd₁)
      hc hc'
  rw [Real.dist_eq, sub_zero]
  calc |X (ηj' n) - X (ηj n)| ≤ C₀ * (2 * ε) := hest
    _ = 2 * C₀ * δ / (2 * C₀ + 1) := by rw [hε]; ring
    _ < δ := by
      rw [div_lt_iff₀ hpos]
      linarith
private theorem current_of_bounded_functional : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T₀ : TestFormOn U n → ℝ) (B : ℝ), (∀ ω η : TestFormOn U n, T₀ (ω + η) = T₀ ω + T₀ η) → (∀ (c : ℝ) (ω : TestFormOn U n), T₀ (c • ω) = c * T₀ ω) → (∀ (ω : TestFormOn U n) (C : ℝ), (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y) ≤ C) → |T₀ ω| ≤ B * C) → ∃ S : CurrentOn U n, (∀ ω, S ω = T₀ ω) ∧ S.mass ≤ ENNReal.ofReal B := by
  intro P n U T₀ B hadd hsmul hbound
  let L : TestFormOn U n →ₗ[ℝ] ℝ :=
    { toFun := T₀
      map_add' := hadd
      map_smul' := fun c ω => by rw [RingHom.id_apply, smul_eq_mul]; exact hsmul c ω }
  refine ⟨⟨L, fun ωs hωs => DifferentialGeometry.Analysis.GeometricMeasure.Currents.continuous_of_bound_testForm P n U T₀
    (fun _ _ _ => ⟨B, fun ω C _ _ hω => hbound ω C hω⟩) ωs hωs⟩, fun _ => rfl, ?_⟩
  apply sSup_le
  rintro _ ⟨ω, hω, rfl⟩
  exact ENNReal.ofReal_le_ofReal
    ((le_abs_self _).trans ((hbound ω 1 hω.2).trans_eq (mul_one B)))
private theorem bounded_compatible_form :
    ∀ (m m' k : ℕ) (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (A O : Set (EuclideanSpace ℝ (Fin m))) (Λ : ℝ≥0), IsOpen O → A ⊆ O →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → (∀ x ∈ O, ‖fderiv ℝ f x‖ ≤ Λ) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (f ⁻¹' K ∩ A)) →
      ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k, ∃ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k,
        (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ A ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)) ∧
        ∀ C : ℝ, (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) y) ≤ C) →
          ∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x) ≤ (Λ : ℝ) ^ k * C := by
  intro m m' k f A O Λ hO hAO hf hDf hprop ω
  obtain ⟨η₀, ζ, N, hN, hAN, hζ, hη₀, hη₀N, -⟩ :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm m m' k O univ A f hO hAO hf
      (fun K hK _ => hprop K hK) ω
  obtain ⟨hη₀test, hη₀O⟩ := η₀.property
  refine ⟨⟨(η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k), hη₀test, subset_univ _⟩, ⟨N, hN, hAN, hη₀N⟩,
    fun C hC x => ?_⟩
  change euclideanCovectorNorm ((η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x) ≤ (Λ : ℝ) ^ k * C
  have hsmul : ∀ (c : ℝ) (γ : Covector (EuclideanSpace ℝ (Fin m)) k),
      euclideanCovectorNorm (c • γ) = |c| * euclideanCovectorNorm γ := by
    intro c γ
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · rw [mul_zero]
  have hC0 : 0 ≤ C := (euclideanCovectorNorm_nonneg _).trans (hC 0)
  by_cases hx : x ∈ O
  · rw [hη₀ x, hsmul, abs_of_nonneg (hζ x).1]
    calc _ ≤ euclideanCovectorNorm
          (((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (f x)).compContinuousLinearMap (fderiv ℝ f x)) :=
          mul_le_of_le_one_left (euclideanCovectorNorm_nonneg _) (hζ x).2
      _ ≤ ‖fderiv ℝ f x‖ ^ k * euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (f x)) :=
          DifferentialGeometry.Analysis.GeometricMeasure.Currents.euclideanCovectorNorm_pullback_le m m' k _ _
      _ ≤ (Λ : ℝ) ^ k * C :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hDf x hx) k) (hC _)
            (euclideanCovectorNorm_nonneg _) (pow_nonneg Λ.coe_nonneg k)
  · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hη₀O h), euclideanCovectorNorm_zero]
    exact mul_nonneg (pow_nonneg Λ.coe_nonneg k) hC0
private theorem tendsto_of_index_maps :
    ∀ a : ℕ → ℝ, (∀ p q : ℕ → ℕ, Tendsto p atTop atTop → Tendsto q atTop atTop →
      Tendsto (fun i => a (q i) - a (p i)) atTop (𝓝 0)) → ∃ s : ℝ, Tendsto a atTop (𝓝 s) := by
  intro a ha
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    by_contra hne
    push Not at hne
    obtain ⟨ε, hε, hgap⟩ := hne
    choose p hp q hq hpq using hgap
    have hpt : Tendsto p atTop atTop := tendsto_atTop_mono hp tendsto_id
    have hqt : Tendsto q atTop atTop := tendsto_atTop_mono hq tendsto_id
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 (ha p q hpt hqt) ε hε).exists
    have hgap_i := hpq i
    rw [Real.dist_eq, sub_zero] at hi
    rw [Real.dist_eq, abs_sub_comm] at hgap_i
    exact lt_irrefl ε (hgap_i.trans_lt hi)
  exact cauchySeq_tendsto_of_complete hcauchy
private theorem support_subset_closure_image :
    ∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k)
      (S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
      (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')),
      (∀ n, Continuous (Gj n)) → TendstoUniformlyOn Gj G atTop X.support →
      (∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k)
          (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
        (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧
          ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
              (fderiv ℝ (Gj n) x)) →
        Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) →
      S.support ⊆ closure (G '' X.support) := by
  intro m m' k X S G Gj hGj hunif hchar y hy
  by_contra hyc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hyc
  have hfar : ∀ x ∈ X.support, ε ≤ dist (G x) y := by
    intro x hx
    by_contra hlt
    exact hball (mem_ball.mpr (not_le.mp hlt)) (subset_closure (mem_image_of_mem G hx))
  have hρ : 0 < ε / 3 := by positivity
  have hvan : S.VanishesOn (ball y (ε / 3)) := by
    intro ω hω
    have hT := hchar ω (fun _ => 0) <| by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 3) hρ] with n hn
      refine ⟨Gj n ⁻¹' (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k))ᶜ,
        (isClosed_tsupport _).isOpen_compl.preimage (hGj n), ?_, ?_⟩
      · intro x hx hmem
        have h1 : dist (Gj n x) y < ε / 3 := mem_ball.mp (hω hmem)
        linarith [hfar x hx, hn x hx, dist_triangle (G x) (Gj n x) y]
      · intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx]
        ext v
        simp
    simp only [map_zero] at hT
    exact (tendsto_nhds_unique tendsto_const_nhds hT).symm
  exact hy.2 (mem_sUnion.mpr ⟨ball y (ε / 3), ⟨⟨isOpen_ball,
    (isCompact_closedBall y (ε / 3)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, subset_univ _⟩, hvan⟩, mem_ball_self hρ⟩)
private theorem pushforward_exists : (∀ (m m' : ℕ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (F : Set (EuclideanSpace ℝ (Fin m))), 0 < r → IsClosed F → LipschitzOnWith Λ G (thickening r F) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ F)) → ∃ Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'), (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) ∧ (∀ n, ∀ x ∈ thickening (r / 2) F, ‖fderiv ℝ (Gj n) x‖ ≤ Λ) ∧ TendstoUniformlyOn Gj G atTop (thickening (r / 2) F) ∧ ∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ F)) → (∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 → HEq Y X → Y.boundary.mass < ∞) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) → ∀ (Gj Gj' : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O O' : Set (EuclideanSpace ℝ (Fin m))) (L L' : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → IsOpen O' → X.support ⊆ O' → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj' n)) → (∀ᶠ n in atTop, ∀ x ∈ O', ‖fderiv ℝ (Gj' n) x‖ ≤ L') → TendstoUniformlyOn Gj' G atTop O' → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj ηj' : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj' n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj' n x)).compContinuousLinearMap (fderiv ℝ (Gj' n) x)) → Tendsto (fun n => X (ηj' n) - X (ηj n)) atTop (𝓝 0)) → (∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ), X.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 → HEq Y X → Y.boundary.mass < ∞) → 0 < r → LipschitzOnWith Λ G (thickening r X.support) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k, (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) ∧ (∀ S' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k, (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S' ω))) → S' = S) ∧ S.mass ≤ (Λ : ℝ≥0∞) ^ k * X.mass ∧ S.support ⊆ closure (G '' X.support)) := by
  intro hRS hCL m m' k X G Λ r hXm hXb hr hLip hprop
  have hXc : IsClosed X.support := isClosed_univ.sdiff X.isOpen_zeroRegion
  obtain ⟨Gs, hGs, hGsd, hGsu, hGsp⟩ := hRS m m' G Λ r X.support hr hXc hLip hprop
  set O₀ := thickening (r / 2) X.support
  have hO₀ : IsOpen O₀ := isOpen_thickening
  have hXO₀ : X.support ⊆ O₀ := self_subset_thickening (half_pos hr) _
  have hGsd' : ∀ᶠ n in atTop, ∀ x ∈ O₀, ‖fderiv ℝ (Gs n) x‖ ≤ (Λ : ℝ) :=
    Eventually.of_forall hGsd
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hGsp
  have hη : ∀ (n : ℕ) (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k),
      ∃ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k,
        (n₀ ≤ n → ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
          (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gs n x)).compContinuousLinearMap
              (fderiv ℝ (Gs n) x)) ∧
        ∀ C : ℝ, (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) y) ≤ C) →
          ∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x) ≤ (Λ : ℝ) ^ k * C := by
    intro n ω
    by_cases hn : n₀ ≤ n
    · obtain ⟨η, hc, hb⟩ := bounded_compatible_form m m' k (Gs n) X.support
        O₀ Λ hO₀ hXO₀ (hGs n) (hGsd n) (hn₀ n hn) ω
      exact ⟨η, fun _ => hc, hb⟩
    · refine ⟨0, fun h => absurd h hn, fun C hC x => ?_⟩
      have hC0 : 0 ≤ C := (euclideanCovectorNorm_nonneg _).trans (hC 0)
      rw [Submodule.coe_zero, Pi.zero_apply, euclideanCovectorNorm_zero]
      positivity
  choose η hηc hηb using hη
  have hηc0 : ∀ ω, ∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
      (η n ω : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gs n x)).compContinuousLinearMap
          (fderiv ℝ (Gs n) x) :=
    fun ω => (eventually_ge_atTop n₀).mono fun n hn => hηc n ω hn
  have hGsu' : ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
      TendstoUniformlyOn (fun i => Gs (p i)) G atTop O₀ :=
    fun p hp u hu => hp.eventually (hGsu u hu)
  have hηc' : ∀ p : ℕ → ℕ, Tendsto p atTop atTop → ∀ ω, ∀ᶠ i in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)),
      IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η (p i) ω : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gs (p i) x)).compContinuousLinearMap
          (fderiv ℝ (Gs (p i)) x) :=
    fun p hp ω => (hp.eventually_ge_atTop n₀).mono fun i hi => hηc (p i) ω hi
  have hlim : ∀ ω, ∃ s, Tendsto (fun n => X (η n ω)) atTop (𝓝 s) := by
    intro ω
    refine tendsto_of_index_maps _ fun p q hp hq => ?_
    exact hCL m m' k X G hXm hXb hprop (fun i => Gs (p i)) (fun i => Gs (q i)) O₀ O₀ Λ Λ
      hO₀ hXO₀ (fun i => hGs (p i)) (Eventually.of_forall fun i => hGsd (p i)) (hGsu' p hp)
      hO₀ hXO₀ (fun i => hGs (q i)) (Eventually.of_forall fun i => hGsd (q i)) (hGsu' q hq)
      ω (fun i => η (p i) ω) (fun i => η (q i) ω) (hηc' p hp ω) (hηc' q hq ω)
  choose S₀ hS₀ using hlim
  have hconv : ∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O →
      X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
      (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
      ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
        (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
          (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
              (fderiv ℝ (Gj n) x)) →
        Tendsto (fun n => X (ηj n)) atTop (𝓝 (S₀ ω)) := by
    intro Gj O L hO hXO hGj hGjd hGju ω ηj hηj
    have h := hCL m m' k X G hXm hXb hprop Gs Gj O₀ O Λ L hO₀ hXO₀ hGs hGsd' hGsu hO hXO hGj
      hGjd hGju ω (fun n => η n ω) ηj (hηc0 ω) hηj
    simpa using h.add (hS₀ ω)
  have hadd : ∀ ω ω' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k, S₀ (ω + ω') = S₀ ω + S₀ ω' := by
    intro ω ω'
    have hc : ∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
        ((η n ω + η n ω' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          (((ω + ω' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) : EuclideanForm (EuclideanSpace ℝ (Fin m')) k)
            (Gs n x)).compContinuousLinearMap (fderiv ℝ (Gs n) x) := by
      filter_upwards [hηc0 ω, hηc0 ω'] with n ⟨N, hN, hXN, hNe⟩ ⟨N', hN', hXN', hNe'⟩
      refine ⟨N ∩ N', hN.inter hN', subset_inter hXN hXN', fun x hx => ?_⟩
      rw [Submodule.coe_add, Pi.add_apply, hNe x hx.1, hNe' x hx.2, Submodule.coe_add,
        Pi.add_apply]
      ext v
      simp
    exact tendsto_nhds_unique (hconv Gs O₀ Λ hO₀ hXO₀ hGs hGsd' hGsu _ _ hc)
      (((hS₀ ω).add (hS₀ ω')).congr fun n => (map_add X.toAlgebraicCurrent (η n ω) (η n ω')).symm)
  have hsmul : ∀ (c : ℝ) (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k), S₀ (c • ω) = c * S₀ ω := by
    intro c ω
    have hc : ∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
        ((c • η n ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          (((c • ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) : EuclideanForm (EuclideanSpace ℝ (Fin m')) k)
            (Gs n x)).compContinuousLinearMap (fderiv ℝ (Gs n) x) := by
      filter_upwards [hηc0 ω] with n ⟨N, hN, hXN, hNe⟩
      refine ⟨N, hN, hXN, fun x hx => ?_⟩
      rw [Submodule.coe_smul, Pi.smul_apply, hNe x hx, Submodule.coe_smul, Pi.smul_apply]
      ext v
      simp
    exact tendsto_nhds_unique (hconv Gs O₀ Λ hO₀ hXO₀ hGs hGsd' hGsu _ _ hc)
      (((hS₀ ω).const_mul c).congr fun n => (by rw [map_smul, smul_eq_mul]))
  have hXη : ∀ (n : ℕ) (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (C : ℝ),
      (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) y) ≤ C) →
        |X (η n ω)| ≤ X.mass.toReal * ((Λ : ℝ) ^ k * C) :=
    fun n ω C hC => DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le m k univ univ X (η n ω) _ _
      ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hXm.ne).ge (subset_univ _) (hηb n ω C hC)
  have hS₀b : ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (C : ℝ),
      (∀ y, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) y) ≤ C) →
        |S₀ ω| ≤ ((Λ : ℝ) ^ k * X.mass.toReal) * C := by
    intro ω C hC
    calc |S₀ ω| ≤ X.mass.toReal * ((Λ : ℝ) ^ k * C) :=
          le_of_tendsto' (hS₀ ω).abs fun n => hXη n ω C hC
      _ = ((Λ : ℝ) ^ k * X.mass.toReal) * C := by ring
  obtain ⟨S, hSS₀, hSm⟩ := current_of_bounded_functional m' k univ S₀
    ((Λ : ℝ) ^ k * X.mass.toReal) hadd hsmul hS₀b
  have hS : ∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O →
      X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
      (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
      ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
        (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
          (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
              (fderiv ℝ (Gj n) x)) →
        Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω)) := by
    intro Gj O L hO hXO hGj hGjd hGju ω ηj hηj
    rw [hSS₀ ω]
    exact hconv Gj O L hO hXO hGj hGjd hGju ω ηj hηj
  refine ⟨S, hS, fun S' hS' => ?_, ?_, ?_⟩
  · ext ω
    exact tendsto_nhds_unique (hS' Gs O₀ Λ hO₀ hXO₀ hGs hGsd' hGsu ω _ (hηc0 ω))
      (hS Gs O₀ Λ hO₀ hXO₀ hGs hGsd' hGsu ω _ (hηc0 ω))
  · refine hSm.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg Λ),
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hXm.ne]
  · exact support_subset_closure_image m m' k X S G Gs
      (fun n => (hGs n).continuous) (hGsu.mono hXO₀) (hS Gs O₀ Λ hO₀ hXO₀ hGs hGsd' hGsu)
private theorem pushforward_boundary :
    (∀ (m m' : ℕ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (F : Set (EuclideanSpace ℝ (Fin m))), 0 < r →
      IsClosed F → LipschitzOnWith Λ G (thickening r F) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ F)) →
      ∃ Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'), (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) ∧
        (∀ n, ∀ x ∈ thickening (r / 2) F, ‖fderiv ℝ (Gj n) x‖ ≤ Λ) ∧
        TendstoUniformlyOn Gj G atTop (thickening (r / 2) F) ∧
        ∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ F)) →
    (∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
      (Λ : ℝ≥0) (r : ℝ), X.mass < ∞ →
      (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 → HEq Y X →
        Y.boundary.mass < ∞) →
      0 < r → LipschitzOnWith Λ G (thickening r X.support) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) →
      ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k,
        (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O →
          (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
          (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
          ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k)
            (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
            (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
              (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
                ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
                  (fderiv ℝ (Gj n) x)) →
            Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) ∧
        (∀ S' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k,
          (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O →
            (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
            (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
            ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k)
              (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
              (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
                (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
                  ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
                    (fderiv ℝ (Gj n) x)) →
              Tendsto (fun n => X (ηj n)) atTop (𝓝 (S' ω))) → S' = S) ∧
        S.mass ≤ (Λ : ℝ≥0∞) ^ k * X.mass ∧ S.support ⊆ closure (G '' X.support)) →
    (∀ (m m' j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1))
      (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ)
      (S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1)),
      X.mass < ∞ → X.boundary.mass < ∞ → 0 < r → LipschitzOnWith Λ G (thickening r X.support) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) →
      (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O →
        (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
        (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
        ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1))
          (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)),
          (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
            (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x =
              ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) (Gj n x)).compContinuousLinearMap
                (fderiv ℝ (Gj n) x)) →
          Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) →
      (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O →
        X.boundary.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
        (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
        ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) j)
          (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j),
          (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.boundary.support ⊆ N ∧ ∀ x ∈ N,
            (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x =
              ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) j) (Gj n x)).compContinuousLinearMap
                (fderiv ℝ (Gj n) x)) →
          Tendsto (fun n => X.boundary (ηj n)) atTop (𝓝 (S.boundary ω)))) := by
  intro hRS hI m m' j X G Λ r S _ hXbm hr hLip hprop hS Gj O L hO hXO hGj hL hGjG ω ηj hη
  have hsub : X.boundary.support ⊆ X.support := DifferentialGeometry.Analysis.GeometricMeasure.Currents.support_boundary_subset m j univ X
  have hcl : ∀ {k : ℕ} (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), IsClosed Z.support :=
    fun Z => isClosed_univ.sdiff Z.isOpen_zeroRegion
  obtain ⟨Sb, hSb, -⟩ := hI m m' j X.boundary G Λ r hXbm (by
      intro j' Y hj hY
      subst hj
      obtain rfl := eq_of_heq hY
      rw [CurrentOn.boundary_boundary]
      refine lt_of_le_of_lt (sSup_le ?_) ENNReal.zero_lt_top
      rintro _ ⟨φ, -, rfl⟩
      simp) hr (hLip.mono (thickening_subset_of_subset r hsub)) fun K hK => by
    have h := (hprop K hK).inter_right (hcl X.boundary)
    rwa [inter_assoc, inter_eq_right.2 hsub] at h
  suffices key : Sb ω = S.boundary ω by
    rw [← key]
    exact hSb Gj O L hO hXO hGj hL hGjG ω ηj hη
  obtain ⟨Gn, hGns, hGnd, hGnu, hGnp⟩ := hRS m m' G Λ r X.support hr (hcl X) hLip hprop
  have hXO₀ : X.support ⊆ thickening (r / 2) X.support := self_subset_thickening (half_pos hr) _
  have hθ : ∀ n, ∃ θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j,
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gn n ⁻¹' K ∩ X.support)) →
      ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
        (θ : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) j) (Gn n x)).compContinuousLinearMap
            (fderiv ℝ (Gn n) x) := by
    intro n
    by_cases hp : ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gn n ⁻¹' K ∩ X.support)
    · obtain ⟨θ, -, N, hN, hXN, -, -, hθN, -⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm
        m m' j univ univ X.support (Gn n) isOpen_univ (subset_univ _) (hGns n)
        (fun K hK _ => hp K hK) ω
      exact ⟨θ, fun _ => ⟨N, hN, hXN, hθN⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose θ hθ using hθ
  have h1 : Tendsto (fun n => X.boundary (θ n)) atTop (𝓝 (Sb ω)) :=
    hSb Gn (thickening (r / 2) X.support) Λ isOpen_thickening (hsub.trans hXO₀) hGns
      (Eventually.of_forall hGnd) hGnu ω θ (hGnp.mono fun n hn => by
        obtain ⟨N, hN, hXN, hθN⟩ := hθ n hn
        exact ⟨N, hN, hsub.trans hXN, hθN⟩)
  have h2 : Tendsto (fun n => X (extDerivTestOn univ j (θ n))) atTop
      (𝓝 (S (extDerivTestOn univ j ω))) :=
    hS Gn (thickening (r / 2) X.support) Λ isOpen_thickening hXO₀ hGns
      (Eventually.of_forall hGnd) hGnu (extDerivTestOn univ j ω)
      (fun n => extDerivTestOn univ j (θ n)) (hGnp.mono fun n hn => by
        obtain ⟨N, hN, hXN, hθN⟩ := hθ n hn
        refine ⟨N, hN, hXN, fun x hx => ?_⟩
        have hev : (θ n : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) =ᶠ[𝓝 x] fun y =>
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) j) (Gn n y)).compContinuousLinearMap
              (fderiv ℝ (Gn n) y) :=
          eventually_of_mem (hN.mem_nhds hx) hθN
        change extDeriv (θ n : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x =
          (extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) j) (Gn n x)).compContinuousLinearMap
            (fderiv ℝ (Gn n) x)
        rw [hev.extDeriv_eq]
        exact extDeriv_pullback ((ω.property.1.1.differentiable (by simp)).differentiableAt)
          (hGns n).contDiffAt (by simp))
  exact tendsto_nhds_unique h1 h2
private theorem pushforward_linearity :
    (∀ (m m' : ℕ) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (F : Set (EuclideanSpace ℝ (Fin m))), 0 < r →
      IsClosed F → LipschitzOnWith Λ G (thickening r F) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ F)) →
      ∃ Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'), (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) ∧
        (∀ n, ∀ x ∈ thickening (r / 2) F, ‖fderiv ℝ (Gj n) x‖ ≤ Λ) ∧
        TendstoUniformlyOn Gj G atTop (thickening (r / 2) F) ∧
        ∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ F)) →
    (∀ (m m' k : ℕ) (X X₁ X₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k)
      (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ)
      (S S₁ S₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (a a₁ : ℝ),
      0 < r → LipschitzOnWith Λ G (thickening r (X.support ∪ X₁.support)) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ (X.support ∪ X₁.support))) →
      (∀ ω, X₂ ω = a * X ω + a₁ * X₁ ω) →
      (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O →
        (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
        (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
        ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
          (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
            (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
              ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
                (fderiv ℝ (Gj n) x)) →
          Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) →
      (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X₁.support ⊆ O →
        (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
        (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
        ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
          (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X₁.support ⊆ N ∧ ∀ x ∈ N,
            (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
              ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
                (fderiv ℝ (Gj n) x)) →
          Tendsto (fun n => X₁ (ηj n)) atTop (𝓝 (S₁ ω))) →
      (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X₂.support ⊆ O →
        (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
        (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
        ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
          (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X₂.support ⊆ N ∧ ∀ x ∈ N,
            (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
              ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
                (fderiv ℝ (Gj n) x)) →
          Tendsto (fun n => X₂ (ηj n)) atTop (𝓝 (S₂ ω))) →
      ∀ ω, S₂ ω = a * S ω + a₁ * S₁ ω) := by
  intro hRS m m' k X X₁ X₂ G Λ r S S₁ S₂ a a₁ hr hLip hprop hX₂ hS hS₁ hS₂ ω
  have hFc : IsClosed (X.support ∪ X₁.support) :=
    (isClosed_univ.sdiff X.isOpen_zeroRegion).union (isClosed_univ.sdiff X₁.isOpen_zeroRegion)
  have hX₂F : X₂.support ⊆ X.support ∪ X₁.support :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.support_add_subset m k univ isOpen_univ X X₁ X₂ a a₁ hX₂
  obtain ⟨Gj, hGs, hGd, hGu, hGp⟩ := hRS m m' G Λ r _ hr hFc hLip hprop
  have hO : IsOpen (thickening (r / 2) (X.support ∪ X₁.support)) := isOpen_thickening
  have hFO : X.support ∪ X₁.support ⊆ thickening (r / 2) (X.support ∪ X₁.support) :=
    self_subset_thickening (half_pos hr) _
  have hdb : ∀ᶠ n in atTop, ∀ x ∈ thickening (r / 2) (X.support ∪ X₁.support),
      ‖fderiv ℝ (Gj n) x‖ ≤ (Λ : ℝ) :=
    Eventually.of_forall hGd
  have hη : ∀ n, ∃ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k,
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ (X.support ∪ X₁.support))) →
      ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ∪ X₁.support ⊆ N ∧ ∀ x ∈ N,
        (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
            (fderiv ℝ (Gj n) x) := by
    intro n
    by_cases hpn : ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K →
        IsCompact (Gj n ⁻¹' K ∩ (X.support ∪ X₁.support))
    · obtain ⟨η, _, N, hN, hFN, _, _, hηN, _⟩ :=
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm m m' k univ univ _ (Gj n) isOpen_univ
          (subset_univ _) (hGs n) (fun K hK _ => hpn K hK) ω
      exact ⟨η, fun _ => ⟨N, hN, hFN, hηN⟩⟩
    · exact ⟨0, fun h => absurd h hpn⟩
  choose ηj hηj using hη
  have hcomp : ∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ∪ X₁.support ⊆ N ∧
      ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
        ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
          (fderiv ℝ (Gj n) x) :=
    hGp.mono fun n hn => hηj n hn
  have h₀ := hS Gj _ Λ hO (subset_union_left.trans hFO) hGs hdb hGu ω ηj
    (hcomp.mono fun n ⟨N, hN, hFN, hηN⟩ => ⟨N, hN, subset_union_left.trans hFN, hηN⟩)
  have h₁ := hS₁ Gj _ Λ hO (subset_union_right.trans hFO) hGs hdb hGu ω ηj
    (hcomp.mono fun n ⟨N, hN, hFN, hηN⟩ => ⟨N, hN, subset_union_right.trans hFN, hηN⟩)
  have h₂ := hS₂ Gj _ Λ hO (hX₂F.trans hFO) hGs hdb hGu ω ηj
    (hcomp.mono fun n ⟨N, hN, hFN, hηN⟩ => ⟨N, hN, hX₂F.trans hFN, hηN⟩)
  exact tendsto_nhds_unique h₂
    (((h₀.const_mul a).add (h₁.const_mul a₁)).congr fun n => (hX₂ (ηj n)).symm)
private theorem isIntegerMultiplicity_of_interval_product : ∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)), IsIntegerMultiplicity X → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → IsIntegerMultiplicity Z := by
  intro m k X Z hX hZ
  obtain ⟨Z', hZ'IM, hZ'⟩ := DifferentialGeometry.Analysis.GeometricMeasure.Currents.interval_product_integer_multiplicity m k X hX
  have hEq : ∀ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1), Z η = Z' η := by
    intro η
    obtain ⟨φ, -, hφ⟩ := slice_testForm m k η
    rw [hZ η φ (fun s _ x v => hφ s x v), hZ' η φ (fun s _ x v => hφ s x v)]
  obtain ⟨M, θ, ξ, hT, hN, hτ⟩ := hZ'IM
  exact ⟨M, θ, ξ, hT, hN, fun ω => (hEq ω).trans (hτ ω)⟩
theorem lipschitz_pushforward_exists : (∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ), X.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 → HEq Y X → Y.boundary.mass < ∞) → 0 < r → LipschitzOnWith Λ G (thickening r X.support) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k, (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) ∧ (∀ S' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k, (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S' ω))) → S' = S) ∧ S.mass ≤ (Λ : ℝ≥0∞) ^ k * X.mass ∧ S.support ⊆ closure (G '' X.support)) ∧ (∀ (m m' j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1)), X.mass < ∞ → X.boundary.mass < ∞ → 0 < r → LipschitzOnWith Λ G (thickening r X.support) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) → (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1)) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) → (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.boundary.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) j) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.boundary.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) j) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X.boundary (ηj n)) atTop (𝓝 (S.boundary ω)))) ∧ (∀ (m m' k : ℕ) (X X₁ X₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (S S₁ S₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (a a₁ : ℝ), 0 < r → LipschitzOnWith Λ G (thickening r (X.support ∪ X₁.support)) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ (X.support ∪ X₁.support))) → (∀ ω, X₂ ω = a * X ω + a₁ * X₁ ω) → (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) → (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X₁.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X₁.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X₁ (ηj n)) atTop (𝓝 (S₁ ω))) → (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X₂.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X₂.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X₂ (ηj n)) atTop (𝓝 (S₂ ω))) → ∀ ω, S₂ ω = a * S ω + a₁ * S₁ ω) := by
  have hRef := reference_sequence lipschitz_smooth_approx
  have hCmp := comparison
    (fun m k X hX => (DifferentialGeometry.Analysis.GeometricMeasure.Currents.interval_product.1 m k X hX).imp fun _ hZ => hZ.1)
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.smooth_homotopy_formula
  have hI := pushforward_exists hRef hCmp
  exact ⟨hI, pushforward_boundary hRef hI, pushforward_linearity hRef⟩
private theorem lipschitz_pushforward_preserves_isIntegerMultiplicity : (∀ (P Q k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin P))) k M θ ξ → (∀ x ∈ M, ∃ j : ℕ, θ x = j) → (∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k, X ω = rectifiableCurrentIntegral k M θ ξ ω) → ∀ (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Λ : ℝ≥0), LipschitzWith Λ g → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → IsCompact (g ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin Q))) k, IsLipschitzPushforward X g S ∧ IsIntegerMultiplicity S ∧ ∀ (gj : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Λ' : ℝ≥0), (∀ j, ContDiff ℝ 1 (gj j)) → (∀ j, LipschitzWith Λ' (gj j)) → TendstoUniformly gj g atTop → ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin Q))) k, Tendsto (fun j => ∫ x in M, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (gj j x)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) atTop (𝓝 (S ω))) → ∀ (m m' k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (Λ : ℝ≥0) (r : ℝ) (S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k), IsIntegerMultiplicity X → 0 < r → LipschitzOnWith Λ G (thickening r X.support) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ X.support)) → (∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ), IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) → (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) → Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω))) → IsIntegerMultiplicity S := by
  intro hS5 m m' k X G Λ r S hX hr hGLip hGprop hLipPF
  obtain ⟨M, θ, ξ, hT, hθ, hXτ⟩ := hX
  obtain ⟨G', Gj, L, hG'Lip, hG'eq, hGjsmooth, hGjLip, hGjconv, hGjderiv, -⟩ :=
    lipschitz_smooth_approx m m' G Λ X.support r hr hGLip
  have hsptO : X.support ⊆ thickening (r / 2) X.support := self_subset_thickening (half_pos hr) _
  have hOr : thickening (r / 2) X.support ⊆ thickening r X.support :=
    thickening_mono (half_le_self hr.le) _
  have hsptr : X.support ⊆ thickening r X.support := self_subset_thickening hr _
  have hconvO : TendstoUniformlyOn Gj G atTop (thickening (r / 2) X.support) :=
    hGjconv.tendstoUniformlyOn.congr_right (hG'eq.mono hOr)
  have hG'prop : ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G' ⁻¹' K ∩ X.support) := by
    intro K hK
    have hEq : G' ⁻¹' K ∩ X.support = G ⁻¹' K ∩ X.support := by
      ext x
      simp only [mem_inter_iff, mem_preimage]
      constructor
      · rintro ⟨hx, hxs⟩
        exact ⟨hG'eq (hsptr hxs) ▸ hx, hxs⟩
      · rintro ⟨hx, hxs⟩
        exact ⟨(hG'eq (hsptr hxs)).symm ▸ hx, hxs⟩
    rw [hEq]
    exact hGprop K hK
  obtain ⟨S', -, hS'im, hS'lim⟩ := hS5 m m' k X M θ ξ hT hθ hXτ G' L hG'Lip hG'prop
  have hsptClosed : IsClosed X.support := isClosed_univ.sdiff X.isOpen_zeroRegion
  have hprop_ev : ∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K →
      IsCompact (Gj n ⁻¹' K ∩ X.support) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hconvO.mono hsptO) 1 one_pos] with n hn
    intro K hK
    refine (hGprop (cthickening 1 K) hK.cthickening).of_isClosed_subset
      ((hK.isClosed.preimage (hGjsmooth n).continuous).inter hsptClosed) ?_
    rintro x ⟨hxK, hxs⟩
    exact ⟨Metric.mem_cthickening_of_dist_le (G x) (Gj n x) 1 K hxK (hn x hxs).le, hxs⟩
  have hnull := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.rectifiable_support_null m k univ X M θ ξ hT hXτ
  have hspt : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin m))).restrict M), x ∈ X.support := by
    rw [ae_restrict_iff'₀ hT.nullMeasurableSet]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxM
    by_contra hxX
    exact hx ⟨hxM, hxX⟩
  have hSeq : ∀ ω, S ω = S' ω := by
    intro ω
    have hex : ∀ n, ∃ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k,
        (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ X.support)) →
        ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
          (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
            ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
              (fderiv ℝ (Gj n) x) := by
      intro n
      by_cases hp : ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (Gj n ⁻¹' K ∩ X.support)
      · obtain ⟨η, _ζ, N, hN, hAN, -, -, hηN, -⟩ :=
          DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm m m' k univ univ X.support (Gj n)
            isOpen_univ (subset_univ _) (hGjsmooth n) (fun K hK _ => hp K hK) ω
        exact ⟨η, fun _ => ⟨N, hN, hAN, hηN⟩⟩
      · exact ⟨0, fun h => absurd h hp⟩
    choose ηj hηj using hex
    have hcompat : ∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
        (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x)).compContinuousLinearMap
            (fderiv ℝ (Gj n) x) :=
      hprop_ev.mono fun n hn => hηj n hn
    have hlim1 : Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω)) :=
      hLipPF Gj (thickening (r / 2) X.support) (Λ : ℝ) isOpen_thickening hsptO hGjsmooth
        (Eventually.of_forall fun n x hx => hGjderiv n x hx) hconvO ω ηj hcompat
    have hlim2 := hS'lim Gj L (fun n => (hGjsmooth n).of_le (by exact_mod_cast le_top))
      hGjLip hGjconv ω
    have hevEq : ∀ᶠ n in atTop, X (ηj n) = ∫ x in M, θ x * nVectorPushforward k
        (fderiv ℝ (Gj n) x) (ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (Gj n x))
          ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin m))) := by
      filter_upwards [hcompat] with n hn
      obtain ⟨N, -, hXN, hηN⟩ := hn
      rw [hXτ, rectifiableCurrentIntegral]
      refine integral_congr_ae ?_
      filter_upwards [hspt] with x hxX
      rw [hηN x (hXN hxX)]
      rfl
    exact tendsto_nhds_unique hlim1 (hlim2.congr' (hevEq.mono fun n h => h.symm))
  obtain ⟨M', θ', ξ', hT', hθ', hS'τ⟩ := hS'im
  exact ⟨M', θ', ξ', hT', hθ', fun ω => (hSeq ω).trans (hS'τ ω)⟩
theorem CurrentOn.IsIntegerMultiplicity.tendsto_contDiff_pushforward_eq_lipschitzPushforward : ∀ (P Q k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin P))) k) (M : Set (EuclideanSpace ℝ (Fin P))) (θ : EuclideanSpace ℝ (Fin P) → ℝ) (ξ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) k), IsRectifiableTriple (univ : Set (EuclideanSpace ℝ (Fin P))) k M θ ξ → (∀ x ∈ M, ∃ j : ℕ, θ x = j) → (∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin P))) k, X ω = rectifiableCurrentIntegral k M θ ξ ω) → ∀ (g : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Λ : ℝ≥0), LipschitzWith Λ g → (∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K → IsCompact (g ⁻¹' K ∩ X.support)) → ∃ S : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin Q))) k, IsLipschitzPushforward X g S ∧ IsIntegerMultiplicity S ∧ ∀ (gj : ℕ → EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (Λ' : ℝ≥0), (∀ j, ContDiff ℝ 1 (gj j)) → (∀ j, LipschitzWith Λ' (gj j)) → TendstoUniformly gj g atTop → ∀ ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin Q))) k, Tendsto (fun j => ∫ x in M, θ x * nVectorPushforward k (fderiv ℝ (gj j) x) (ξ x) ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (gj j x)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P)))) atTop (𝓝 (S ω)) := by
  intro P Q k X M θ ξ hM hθ hX g Λ hg hprop
  have hLPF := DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.lipschitz_pushforward_isIntegerMultiplicity
  obtain ⟨S, hSpush, hSint⟩ := hLPF P Q k univ univ isOpen_univ isOpen_univ X g
    ⟨M, θ, ξ, hM, hθ, hX⟩ (locallyLipschitzOn_univ.2 hg.locallyLipschitz) (mapsTo_univ g univ)
    fun K hK _ => hprop K hK
  refine ⟨S, hSpush, hSint, ?_⟩
  obtain ⟨M', θ', ξ', L', hM', hX', hL', hS⟩ := hSpush
  intro gj Λ' hgj hgjL hgjg ω
  
  obtain ⟨hMM', hθξ⟩ := IsRectifiableTriple.unique_on_open P k univ univ isOpen_univ subset_rfl
    M M' θ θ' ξ ξ' hM hM' fun ω _ => (hX ω).symm.trans (hX' ω)
  have hrestr : (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M =
      (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M' := by
    refine Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.1 ?_)
    simpa only [inter_univ] using hMM'
  have hθξM : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), θ x = θ' x ∧ ξ x = ξ' x := by
    simpa only [inter_univ] using hθξ
  
  have hL : ∀ᵐ x ∂((μHE[k] : Measure (EuclideanSpace ℝ (Fin P))).restrict M), ∀ Tx : Submodule ℝ (EuclideanSpace ℝ (Fin P)),
      HasWeightedApproximateTangentSpaceAt k M θ x Tx →
        ∀ v ∈ Tx, HasDerivAt (fun t : ℝ => g (x + t • v)) (L' x v) 0 := by
    have hL'M := hL'
    rw [← hrestr] at hL'M
    filter_upwards [hL'M, hθξM] with x hx hxθξ Tx hTx
    exact hx Tx (DifferentialGeometry.Analysis.GeometricMeasure.Currents.hasWeightedApproximateTangentSpaceAt_congr_on_open P k M M' θ θ' x univ isOpen_univ
      (mem_univ x) hMM' (hθξ.mono fun y hy => hy.1) hxθξ.1 Tx hTx)
  
  have hint : ∀ K : Set (EuclideanSpace ℝ (Fin Q)), IsCompact K →
      IntegrableOn θ (M ∩ g ⁻¹' K) (μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) := by
    intro K hK
    refine (hM.integrableOn _ (hprop K hK) (subset_univ _)).mono_set_ae (ae_le_set.2 ?_)
    refine measure_mono_null ?_ (DifferentialGeometry.Analysis.GeometricMeasure.Lipschitz.rectifiable_support_null P k univ X M θ ξ hM hX)
    rintro x ⟨⟨hxM, hxK⟩, hx⟩
    exact ⟨hxM, fun hxX => hx ⟨hxM, hxK, hxX⟩⟩
  have hconv := DifferentialGeometry.Analysis.GeometricMeasure.Currents.chart_convergence P Q k M θ ξ g Λ L' hM hg hL hint
    gj Λ' hgj hgjL hgjg (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) ω.property.1.1.continuous
    ω.property.1.2
  have hlim : ∫ x in M, θ x * nVectorPushforward k (L' x) (ξ x)
      ((ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) k) (g x)) ∂(μHE[k] : Measure (EuclideanSpace ℝ (Fin P))) = S ω := by
    rw [hS ω, ← hrestr]
    refine integral_congr_ae ?_
    filter_upwards [hθξM] with x hx
    rw [hx.1, hx.2]
  rw [← hlim]
  exact hconv

theorem deformation_pushforward_homotopy : ∀ D : ℕ, ∃ c : ℕ → ℝ≥0, ∀ f : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D), ∃ (Pf : (k : ℕ) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k) (Hf : (k : ℕ) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (k + 1)), (∀ (k : ℕ) (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k), IsClosed E → 0 < δ → LipschitzOnWith Λ f (thickening δ E) → (∀ x ∈ E, dist (f x) x ≤ b) → X.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (j + 1)), k = j + 1 → HEq Y X → Y.boundary.mass < ∞) → X.support ⊆ E → (Pf k X).mass ≤ (c k : ℝ≥0∞) * (Λ : ℝ≥0∞) ^ k * X.mass ∧ (Hf k X).mass ≤ (c k : ℝ≥0∞) * ENNReal.ofReal b * (1 + (Λ : ℝ≥0∞)) ^ k * X.mass ∧ (Pf k X).support ⊆ closure (f '' X.support) ∧ (Hf k X).support ⊆ cthickening b X.support ∧ (IsIntegerMultiplicity X → IsIntegerMultiplicity (Pf k X) ∧ IsIntegerMultiplicity (Hf k X)) ∧ (∀ (α : IncreasingMultiIndex k D) (z : EuclideanSpace ℝ (Fin D)) (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin D))) k) (ε : ℝ), 0 < ε → (∀ x ∈ thickening ε X.support, f x ∈ thickening ε (tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin D)) k)) → ∀ i, i ∉ range α → f x i = z i) → (∀ y, (ω : EuclideanForm (EuclideanSpace ℝ (Fin D)) k) y (fun j => EuclideanSpace.single (α j) (1 : ℝ)) = 0) → Pf k X ω = 0) ∧ ∀ (X₁ X₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k) (a a₁ : ℝ), X₁.mass < ∞ → (∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (j + 1)), k = j + 1 → HEq Y X₁ → Y.boundary.mass < ∞) → X₁.support ⊆ E → (∀ ω, X₂ ω = a * X ω + a₁ * X₁ ω) → (∀ ω, Pf k X₂ ω = a * Pf k X ω + a₁ * Pf k X₁ ω) ∧ ∀ ω, Hf k X₂ ω = a * Hf k X ω + a₁ * Hf k X₁ ω) ∧ ∀ (j : ℕ) (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (j + 1)), IsClosed E → 0 < δ → LipschitzOnWith Λ f (thickening δ E) → (∀ x ∈ E, dist (f x) x ≤ b) → X.mass < ∞ → X.boundary.mass < ∞ → X.support ⊆ E → (Pf (j + 1) X).boundary = Pf j X.boundary ∧ ∀ ω, X ω - Pf (j + 1) X ω = (Hf (j + 1) X).boundary ω + Hf j X.boundary ω := by
  have hSA := lipschitz_smooth_approx
  have hIP := DifferentialGeometry.Analysis.GeometricMeasure.Currents.interval_product
  have hIPIM := DifferentialGeometry.Analysis.GeometricMeasure.Currents.isIntegerMultiplicity_of_interval_product
  have hSH := DifferentialGeometry.Analysis.GeometricMeasure.Currents.smooth_homotopy_formula
  have hLPF := DifferentialGeometry.Analysis.GeometricMeasure.Currents.lipschitz_pushforward_exists
  have hLPFIM := DifferentialGeometry.Analysis.GeometricMeasure.Currents.lipschitz_pushforward_preserves_isIntegerMultiplicity
  have hS5 := CurrentOn.IsIntegerMultiplicity.tendsto_contDiff_pushforward_eq_lipschitzPushforward
  intro D
  classical
  obtain ⟨tl, htl⟩ : ∃ tl : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D), ∀ y, tl y =
      (EuclideanSpace.equiv (Fin D) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (D + 1)) ℝ y)) := by
    let tlₗ : EuclideanSpace ℝ (Fin (D + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
      { toFun := fun y => (EuclideanSpace.equiv (Fin D) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (D + 1)) ℝ y))
        map_add' := fun a b => by ext i; simp [Fin.tail]
        map_smul' := fun c a => by ext i; simp [Fin.tail] }
    exact ⟨LinearMap.toContinuousLinearMap tlₗ, fun y => rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm : EuclideanSpace ℝ (Fin (D + 1)) →L[ℝ] ℝ, ∀ y,
      tm y = EuclideanSpace.equiv (Fin (D + 1)) ℝ y 0 := by
    let tmₗ : EuclideanSpace ℝ (Fin (D + 1)) →ₗ[ℝ] ℝ :=
      { toFun := fun y => EuclideanSpace.equiv (Fin (D + 1)) ℝ y 0
        map_add' := fun a b => by simp
        map_smul' := fun c a => by simp }
    exact ⟨LinearMap.toContinuousLinearMap tmₗ, fun y => rfl⟩
  have hnorm2 : ∀ y : EuclideanSpace ℝ (Fin (D + 1)), ‖y‖ ^ 2 = tm y ^ 2 + ‖tl y‖ ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, htm, htl]
    simp [Fin.tail]
  have htl_le : ∀ y, ‖tl y‖ ≤ ‖y‖ := fun y => by
    have := hnorm2 y
    nlinarith [sq_nonneg (tm y), norm_nonneg y, norm_nonneg (tl y)]
  have htm_le : ∀ y, |tm y| ≤ ‖y‖ := fun y => by
    have := hnorm2 y
    rw [← sq_abs (tm y)] at this
    nlinarith [abs_nonneg (tm y), norm_nonneg y, norm_nonneg (tl y), sq_nonneg ‖tl y‖]
  have hy_le : ∀ y, ‖y‖ ≤ |tm y| + ‖tl y‖ := fun y => by
    have := hnorm2 y
    rw [← sq_abs (tm y)] at this
    nlinarith [abs_nonneg (tm y), norm_nonneg y, norm_nonneg (tl y)]
  have htl_cons : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin D)), tl ((EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
      (Fin.cons s (EuclideanSpace.equiv (Fin D) ℝ x))) = x := by
    intro s x
    rw [htl, ContinuousLinearEquiv.apply_symm_apply, Fin.tail_cons,
      ContinuousLinearEquiv.symm_apply_apply]
  have htm_cons : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin D)), tm ((EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
      (Fin.cons s (EuclideanSpace.equiv (Fin D) ℝ x))) = s := by
    intro s x
    rw [htm, ContinuousLinearEquiv.apply_symm_apply, Fin.cons_zero]
  have hcyl : ∀ S : Set (EuclideanSpace ℝ (Fin D)), {y : EuclideanSpace ℝ (Fin (D + 1)) | EuclideanSpace.equiv (Fin (D + 1)) ℝ y 0 ∈
      Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin D) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (D + 1)) ℝ y)) ∈ S} =
      {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ S} := by
    intro S
    ext y
    simp only [Set.mem_ofPred_eq, htl, htm]
  have hcyl_closed : ∀ S : Set (EuclideanSpace ℝ (Fin D)), IsClosed S →
      IsClosed {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ S} := fun S hS =>
    (isClosed_Icc.preimage tm.continuous).inter (hS.preimage tl.continuous)
  have hcyl_compact : ∀ K : Set (EuclideanSpace ℝ (Fin D)), IsCompact K →
      IsCompact {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ K} := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine Metric.isCompact_of_isClosed_isBounded (hcyl_closed K hK.isClosed)
      ((isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (D + 1)))) (r := 1 + R)).subset ?_)
    rintro y ⟨ht, hx⟩
    rw [mem_closedBall, dist_zero_right]
    have h1 : |tm y| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], ht.2⟩
    have h2 : ‖tl y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hx
    linarith [hy_le y]
  have hsupp_closed : ∀ (m n : ℕ) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) n),
      IsClosed T.support := by
    intro m n T
    change IsClosed (univ \ T.zeroRegion)
    rw [← compl_eq_univ_sdiff]
    exact T.isOpen_zeroRegion.isClosed_compl
  have hzero_of_supp : ∀ (m n : ℕ) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) n),
      T.support ⊆ ∅ → ∀ ω, T ω = 0 := fun m n T hT ω =>
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support m n univ T ω
      (Set.disjoint_left.2 fun x _ hx => hT hx)
  have hmass_le : ∀ (m n : ℕ) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) n) (C : ℝ),
      (∀ ω ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin m))) n univ, T ω ≤ C) →
      T.mass ≤ ENNReal.ofReal C := by
    intro m n T C hC
    unfold CurrentOn.mass CurrentOn.massOn
    apply sSup_le
    rintro _ ⟨ω, hω, rfl⟩
    exact ENNReal.ofReal_le_ofReal (hC ω hω)
  have hmass_zero : ∀ (m n : ℕ) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) n),
      (∀ ω, T ω = 0) → T.mass = 0 := fun m n T hT =>
    le_antisymm ((hmass_le m n T 0 fun ω _ => (hT ω).le).trans_eq ENNReal.ofReal_zero) zero_le
  have habs_le : ∀ (m n : ℕ) (T : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) n), T.mass < ∞ →
      ∀ ω ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin m))) n univ, |T ω| ≤ T.mass.toReal := by
    intro m n T hT ω hω
    have := DifferentialGeometry.Analysis.GeometricMeasure.Currents.abs_apply_le_of_massOn_le m n univ univ T ω T.mass.toReal 1
      ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hT.ne]; exact le_rfl) (subset_univ _) hω.2
    simpa using this
  have hmass_lin : ∀ (m n : ℕ) (T T₁ T₂ : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) n) (a a₁ : ℝ),
      T.mass < ∞ → T₁.mass < ∞ → (∀ ω, T₂ ω = a * T ω + a₁ * T₁ ω) → T₂.mass < ∞ := by
    intro m n T T₁ T₂ a a₁ hT hT₁ h₂
    refine lt_of_le_of_lt (hmass_le m n T₂ (|a| * T.mass.toReal + |a₁| * T₁.mass.toReal) ?_)
      ENNReal.ofReal_lt_top
    intro ω hω
    rw [h₂ ω]
    have e1 := habs_le m n T hT ω hω
    have e2 := habs_le m n T₁ hT₁ ω hω
    calc a * T ω + a₁ * T₁ ω ≤ |a * T ω| + |a₁ * T₁ ω| := add_le_add (le_abs_self _) (le_abs_self _)
      _ = |a| * |T ω| + |a₁| * |T₁ ω| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * T.mass.toReal + |a₁| * T₁.mass.toReal :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
  obtain ⟨LipPF, hLipPF⟩ : ∃ LipPF : (m m' k : ℕ) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k →
      (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k → Prop,
      ∀ m m' k X G S, LipPF m m' k X G S ↔ ∀ (Gj : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (L : ℝ),
        IsOpen O → X.support ⊆ O → (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Gj n)) →
        (∀ᶠ n in atTop, ∀ x ∈ O, ‖fderiv ℝ (Gj n) x‖ ≤ L) → TendstoUniformlyOn Gj G atTop O →
        ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k) (ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
        (∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
          (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k)
            (Gj n x)).compContinuousLinearMap (fderiv ℝ (Gj n) x)) →
        Tendsto (fun n => X (ηj n)) atTop (𝓝 (S ω)) :=
    ⟨_, fun _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨PC, hPC⟩ : ∃ PC : (m k : ℕ) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k →
      CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1) → Prop,
      ∀ m k X Z, PC m k X Z ↔ ∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
        (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m))
          (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z η = ∫ s in (0 : ℝ)..1, X (φ s) :=
    ⟨_, fun _ _ _ _ => Iff.rfl⟩
  choose c₀ hc₀ hc₀aff using fun k => hSH.2.2 D D k
  obtain ⟨c, hc1, hcc₀⟩ : ∃ c : ℕ → ℝ≥0, (∀ k, (1 : ℝ≥0∞) ≤ c k) ∧
      ∀ k, ENNReal.ofReal (c₀ k) ≤ c k :=
    ⟨fun k => Real.toNNReal (max 1 (c₀ k)), fun k => by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _),
      fun k => ENNReal.ofReal_le_ofReal (le_max_right _ _)⟩
  refine ⟨c, fun f => ?_⟩
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin D), ∀ y, h y = f (tl y) + tm y • (tl y - f (tl y)) :=
    ⟨_, fun y => rfl⟩
  obtain ⟨Pf, hPf⟩ : ∃ Pf : (k : ℕ) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k →
      CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k, ∀ k X S, LipPF D D k X f S →
        (∀ S', LipPF D D k X f S' → S' = S) → Pf k X = S := by
    refine ⟨fun k X => if hX : ∃ S, LipPF D D k X f S then Classical.choose hX else 0,
      fun k X S hS hu => ?_⟩
    have hex : ∃ S, LipPF D D k X f S := ⟨S, hS⟩
    dsimp only
    rw [dite_eq_left hex]
    exact hu _ (Classical.choose_spec hex)
  obtain ⟨Hf, hHf⟩ : ∃ Hf : (k : ℕ) → CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k →
      CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (k + 1), ∀ k X S Z, PC D k X Z →
        LipPF (D + 1) D (k + 1) Z h S → (∀ Z', PC D k X Z' → Z' = Z) →
        (∀ S', LipPF (D + 1) D (k + 1) Z h S' → S' = S) → Hf k X = S := by
    refine ⟨fun k X => if hX : ∃ S Z, PC D k X Z ∧ LipPF (D + 1) D (k + 1) Z h S then
      Classical.choose hX else 0, fun k X S Z hZ hS huZ huS => ?_⟩
    have hex : ∃ S Z, PC D k X Z ∧ LipPF (D + 1) D (k + 1) Z h S := ⟨S, Z, hZ, hS⟩
    dsimp only
    rw [dite_eq_left hex]
    obtain ⟨Z₀, hZ₀, hS₀⟩ := Classical.choose_spec hex
    rw [huZ Z₀ hZ₀] at hS₀
    exact huS _ hS₀
  have hLemH : ∀ (g : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (Λg bg : ℝ≥0) (U : Set (EuclideanSpace ℝ (Fin D))), LipschitzOnWith Λg g U →
      (∀ x ∈ U, dist x (g x) ≤ bg) →
      LipschitzOnWith (3 * Λg + 2 + bg) (fun y => g (tl y) + tm y • (tl y - g (tl y)))
        {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (-2 : ℝ) 2 ∧ tl y ∈ U} := by
    intro g Λg bg U hg hgb
    refine LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_
    have hx := hg.dist_le_mul _ hy.2 _ hy'.2
    have hb' := hgb _ hy'.2
    have ht : |tm y| ≤ 2 := abs_le.2 ⟨hy.1.1, hy.1.2⟩
    have hd1 : ‖tl y - tl y'‖ ≤ ‖y - y'‖ := by rw [← map_sub]; exact htl_le _
    have hd2 : |tm y - tm y'| ≤ ‖y - y'‖ := by rw [← map_sub]; exact htm_le _
    rw [dist_eq_norm] at hx hb' ⊢
    have key : g (tl y) + tm y • (tl y - g (tl y)) - (g (tl y') + tm y' • (tl y' - g (tl y'))) =
        (g (tl y) - g (tl y')) + tm y • ((tl y - tl y') - (g (tl y) - g (tl y'))) +
          (tm y - tm y') • (tl y' - g (tl y')) := by
      simp only [smul_sub, sub_smul]; abel
    rw [key, dist_eq_norm]
    have hA : ‖g (tl y) - g (tl y')‖ ≤ Λg * ‖y - y'‖ :=
      hx.trans (mul_le_mul_of_nonneg_left hd1 Λg.coe_nonneg)
    have hV : ‖(tl y - tl y') - (g (tl y) - g (tl y'))‖ ≤ ‖y - y'‖ + Λg * ‖y - y'‖ :=
      (norm_sub_le _ _).trans (add_le_add hd1 hA)
    have hTV : ‖tm y • ((tl y - tl y') - (g (tl y) - g (tl y')))‖ ≤
        2 * (‖y - y'‖ + Λg * ‖y - y'‖) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ht hV (norm_nonneg _) zero_le_two
    have hdW : ‖(tm y - tm y') • (tl y' - g (tl y'))‖ ≤ ‖y - y'‖ * bg := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hd2 hb' (norm_nonneg _) (norm_nonneg _)
    have h3 := norm_add₃_le (a := g (tl y) - g (tl y'))
      (b := tm y • ((tl y - tl y') - (g (tl y) - g (tl y'))))
      (c := (tm y - tm y') • (tl y' - g (tl y')))
    push_cast
    nlinarith [norm_nonneg (y - y')]
  have hfdist : ∀ (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ), LipschitzOnWith Λ f (thickening δ E) →
      (∀ x ∈ E, dist (f x) x ≤ b) → ∀ ε, 0 < ε → ε ≤ δ → ∀ x ∈ thickening ε E,
        dist x (f x) ≤ b + (1 + Λ) * ε := by
    intro E Λ δ b hLip hb ε hε hεδ x hx
    obtain ⟨y, hyE, hxy⟩ := mem_thickening_iff.1 hx
    have hxδ : x ∈ thickening δ E := thickening_mono hεδ E hx
    have hyδ : y ∈ thickening δ E := self_subset_thickening (hε.trans_le hεδ) E hyE
    have h1 := hLip.dist_le_mul y hyδ x hxδ
    have h2 := hb y hyE
    have h3 : dist x (f x) ≤ dist x y + dist y (f y) + dist (f y) (f x) := dist_triangle4 _ _ _ _
    rw [dist_comm y (f y)] at h3
    rw [dist_comm y x] at h1
    have h4 : (Λ : ℝ) * dist x y ≤ Λ * ε := mul_le_mul_of_nonneg_left hxy.le Λ.coe_nonneg
    linarith
  have hfprop : ∀ (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ) (S : Set (EuclideanSpace ℝ (Fin D))), IsClosed S → S ⊆ E →
      0 < δ → LipschitzOnWith Λ f (thickening δ E) → (∀ x ∈ E, dist (f x) x ≤ b) →
      ∀ K : Set (EuclideanSpace ℝ (Fin D)), IsCompact K → IsCompact (f ⁻¹' K ∩ S) := by
    intro E Λ δ b S hS hSE hδ hLip hb K hK
    have hcont : ContinuousOn f S := hLip.continuousOn.mono
      ((self_subset_thickening hδ S).trans (thickening_subset_of_subset δ hSE))
    have hcl : IsClosed (f ⁻¹' K ∩ S) := by
      rw [inter_comm]; exact hcont.preimage_isClosed_of_isClosed hS hK.isClosed
    refine (hK.cthickening (r := b)).of_isClosed_subset hcl fun x hx => ?_
    exact mem_cthickening_of_dist_le x (f x) b K hx.1 (by rw [dist_comm]; exact hb x (hSE hx.2))
  have hhLip : ∀ (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ), 0 < δ →
      LipschitzOnWith Λ f (thickening δ E) → (∀ x ∈ E, dist (f x) x ≤ b) →
      LipschitzOnWith (3 * Λ + 2 + Real.toNNReal (b + (1 + Λ) * δ)) h
        (thickening (min 1 δ / 2) {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ E}) := by
    intro E Λ δ b hδ hLip hb
    have hsub : thickening (min 1 δ / 2) {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ E} ⊆
        {y | tm y ∈ Icc (-2 : ℝ) 2 ∧ tl y ∈ thickening δ E} := by
      intro y hy
      obtain ⟨y₀, ⟨ht₀, hx₀⟩, hyy₀⟩ := mem_thickening_iff.1 hy
      have hm1 : min 1 δ ≤ 1 := min_le_left _ _
      have hm2 : min 1 δ ≤ δ := min_le_right _ _
      have h1 : |tm y - tm y₀| ≤ dist y y₀ := by rw [dist_eq_norm, ← map_sub]; exact htm_le _
      have h2 : dist (tl y) (tl y₀) ≤ dist y y₀ := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact htl_le _
      have h1' := abs_le.1 h1
      refine ⟨⟨by linarith [ht₀.1, h1'.1], by linarith [ht₀.2, h1'.2]⟩,
        mem_thickening_iff.2 ⟨tl y₀, hx₀, by linarith⟩⟩
    rw [show h = fun y => f (tl y) + tm y • (tl y - f (tl y)) from funext hh]
    exact (hLemH f Λ _ (thickening δ E) hLip fun x hx =>
      (hfdist E Λ δ b hLip hb δ hδ le_rfl x hx).trans (Real.le_coe_toNNReal _)).mono hsub
  have hhdist : ∀ (E : Set (EuclideanSpace ℝ (Fin D))) (b : ℝ), (∀ x ∈ E, dist (f x) x ≤ b) → ∀ y,
      tm y ∈ Icc (0 : ℝ) 1 → tl y ∈ E → dist (h y) (tl y) ≤ b := by
    intro E b hb y ht hx
    have e : h y - tl y = (1 - tm y) • (f (tl y) - tl y) := by
      rw [hh]; simp only [smul_sub, sub_smul, one_smul]; abel
    rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
      ← dist_eq_norm]
    have h1 := hb _ hx
    have h0 : 0 ≤ dist (f (tl y)) (tl y) := dist_nonneg
    nlinarith [ht.1]
  have hhprop : ∀ (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ) (C : Set (EuclideanSpace ℝ (Fin (D + 1)))), IsClosed C →
      C ⊆ {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ E} → 0 < δ → LipschitzOnWith Λ f (thickening δ E) →
      (∀ x ∈ E, dist (f x) x ≤ b) → ∀ K : Set (EuclideanSpace ℝ (Fin D)), IsCompact K → IsCompact (h ⁻¹' K ∩ C) := by
    intro E Λ δ b C hC hCE hδ hLip hb K hK
    have hr : 0 < min 1 δ / 2 := by have := lt_min one_pos hδ; linarith
    have hcont : ContinuousOn h C := (hhLip E Λ δ b hδ hLip hb).continuousOn.mono
      (hCE.trans (self_subset_thickening hr _))
    have hcl : IsClosed (h ⁻¹' K ∩ C) := by
      rw [inter_comm]; exact hcont.preimage_isClosed_of_isClosed hC hK.isClosed
    refine (hcyl_compact _ (hK.cthickening (r := b))).of_isClosed_subset hcl ?_
    rintro y ⟨hyK, hyC⟩
    obtain ⟨ht, hx⟩ := hCE hyC
    exact ⟨ht, mem_cthickening_of_dist_le (tl y) (h y) b K hyK
      (by rw [dist_comm]; exact hhdist E b hb y ht hx)⟩
  have hAPX : ∀ (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ) (S : Set (EuclideanSpace ℝ (Fin D))), IsClosed S → S ⊆ E →
      0 < δ → LipschitzOnWith Λ f (thickening δ E) → (∀ x ∈ E, dist (f x) x ≤ b) →
      ∃ (fn : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (hn : ℕ → EuclideanSpace ℝ (Fin (D + 1)) → EuclideanSpace ℝ (Fin D)) (L₂ : ℝ),
        (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fn n)) ∧
        (∀ n, ∀ x ∈ thickening (δ / 2) S, ‖fderiv ℝ (fn n) x‖ ≤ Λ) ∧
        TendstoUniformlyOn fn f atTop (thickening (δ / 2) S) ∧
        (∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin D)), IsCompact K → IsCompact (fn n ⁻¹' K ∩ S)) ∧
        (∀ n y, hn n y = fn n (tl y) + tm y • (tl y - fn n (tl y))) ∧
        (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (hn n)) ∧
        (∀ᶠ n in atTop, ∀ y ∈ {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Ioo (-1 : ℝ) 2 ∧
          tl y ∈ thickening (δ / 2) S}, ‖fderiv ℝ (hn n) y‖ ≤ L₂) ∧
        TendstoUniformlyOn hn h atTop
          {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Ioo (-1 : ℝ) 2 ∧ tl y ∈ thickening (δ / 2) S} ∧
        (∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin D)), IsCompact K →
          IsCompact (hn n ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ S})) := by
    intro E Λ δ b S hS hSE hδ hLip hb
    obtain ⟨fh, fn, L, -, hhGeq, hfns, -, hfnu, hfnd, -⟩ :=
      hSA D D f Λ S δ hδ (hLip.mono (thickening_subset_of_subset δ hSE))
    have hδ2 : 0 < δ / 2 := half_pos hδ
    have hunif : TendstoUniformlyOn fn f atTop (thickening (δ / 2) S) :=
      hfnu.tendstoUniformlyOn.congr_right (hhGeq.mono (thickening_mono (half_le_self hδ.le) S))
    have hS2E : thickening (δ / 2) S ⊆ thickening (δ / 2) E := thickening_subset_of_subset _ hSE
    have hxf : ∀ x ∈ thickening (δ / 2) S, dist x (f x) ≤ Real.toNNReal (b + (1 + Λ) * δ) :=
      fun x hx => (hfdist E Λ δ b hLip hb (δ / 2) hδ2 (half_le_self hδ.le) x (hS2E hx)).trans
        ((by nlinarith [Λ.coe_nonneg] : b + (1 + Λ) * (δ / 2) ≤ b + (1 + Λ) * δ).trans
          (Real.le_coe_toNNReal _))
    have hev1 : ∀ᶠ n in atTop, ∀ x ∈ thickening (δ / 2) S, dist (f x) (fn n x) < 1 :=
      Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos
    have hhns : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y => fn n (tl y) + tm y • (tl y - fn n (tl y))) := fun n =>
      ((hfns n).comp tl.contDiff).add
        (tm.contDiff.smul (tl.contDiff.sub ((hfns n).comp tl.contDiff)))
    refine ⟨fn, fun n y => fn n (tl y) + tm y • (tl y - fn n (tl y)),
      ((3 * Λ + 2 + (Real.toNNReal (b + (1 + Λ) * δ) + 1) : ℝ≥0) : ℝ), hfns, hfnd, hunif, ?_,
      fun n y => rfl, hhns, ?_, ?_, ?_⟩
    · filter_upwards [hev1] with n hn K hK
      have hcl : IsClosed (fn n ⁻¹' K ∩ S) := (hK.isClosed.preimage (hfns n).continuous).inter hS
      refine (hfprop E Λ δ b S hS hSE hδ hLip hb _ (hK.cthickening (r := 1))).of_isClosed_subset
        hcl ?_
      rintro x ⟨hxK, hxS⟩
      exact ⟨mem_cthickening_of_dist_le (f x) (fn n x) 1 K hxK
        (hn x (self_subset_thickening hδ2 S hxS)).le, hxS⟩
    · filter_upwards [hev1] with n hn y hy
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_thickening (tl y) hy.2
      have hLipU : LipschitzOnWith Λ (fn n) (ball (tl y) ρ) :=
        (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
          (fun x _ => ((hfns n).differentiable (by simp)).differentiableAt)
          (fun x hx => by rw [← NNReal.coe_le_coe, coe_nnnorm]; exact hfnd n x (hball hx))
      have hbU : ∀ x ∈ ball (tl y) ρ, dist x (fn n x) ≤
          ((Real.toNNReal (b + (1 + Λ) * δ) + 1 : ℝ≥0) : ℝ) := fun x hx => by
        have h1 := hxf x (hball hx)
        have h2 := (hn x (hball hx)).le
        push_cast
        linarith [dist_triangle x (f x) (fn n x)]
      have hL := hLemH (fn n) Λ (Real.toNNReal (b + (1 + Λ) * δ) + 1) _ hLipU hbU
      have hnhds : {y' : EuclideanSpace ℝ (Fin (D + 1)) | tm y' ∈ Icc (-2 : ℝ) 2 ∧ tl y' ∈ ball (tl y) ρ} ∈ 𝓝 y := by
        refine Filter.mem_of_superset ((((isOpen_Ioo (a := (-2 : ℝ)) (b := 2)).preimage
          tm.continuous).inter (isOpen_ball.preimage tl.continuous)).mem_nhds
            ⟨⟨by linarith [hy.1.1], hy.1.2⟩, mem_ball_self hρ⟩) ?_
        exact fun y' hy' => ⟨Ioo_subset_Icc_self hy'.1, hy'.2⟩
      exact norm_fderiv_le_of_lipschitzOn ℝ hnhds hL
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)] with n hn y hy
      have e : h y - (fn n (tl y) + tm y • (tl y - fn n (tl y))) =
          (1 - tm y) • (f (tl y) - fn n (tl y)) := by
        rw [hh]; simp only [smul_sub, sub_smul, one_smul]; abel
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
      have h1 : |1 - tm y| ≤ 2 := abs_le.2 ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩
      have h2 := hn (tl y) hy.2
      nlinarith [dist_nonneg (x := f (tl y)) (y := fn n (tl y)), abs_nonneg (1 - tm y)]
    · filter_upwards [hev1] with n hn K hK
      have hcl : IsClosed ((fun y => fn n (tl y) + tm y • (tl y - fn n (tl y))) ⁻¹' K ∩
          {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ S}) :=
        (hK.isClosed.preimage (hhns n).continuous).inter (hcyl_closed S hS)
      refine (hcyl_compact _ (hK.cthickening (r := b + 1))).of_isClosed_subset hcl ?_
      rintro y ⟨hyK, ht, hx⟩
      refine ⟨ht, mem_cthickening_of_dist_le (tl y) _ (b + 1) K hyK ?_⟩
      have e : tl y - (fn n (tl y) + tm y • (tl y - fn n (tl y))) =
          (1 - tm y) • (tl y - fn n (tl y)) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2]),
        ← dist_eq_norm]
      have h1 : dist (tl y) (fn n (tl y)) ≤ b + 1 := by
        have h3 := hb (tl y) (hSE hx)
        have h4 := (hn (tl y) (self_subset_thickening hδ2 S hx)).le
        linarith [dist_triangle (tl y) (f (tl y)) (fn n (tl y)), dist_comm (f (tl y)) (tl y)]
      nlinarith [ht.1, ht.2, dist_nonneg (x := tl y) (y := fn n (tl y))]
  have hCF : ∀ (m m' k : ℕ) (A : Set (EuclideanSpace ℝ (Fin m))) (G : ℕ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
      (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) k), (∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G n)) →
      (∀ᶠ n in atTop, ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G n ⁻¹' K ∩ A)) →
      ∃ ηj : ℕ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k, ∀ᶠ n in atTop, ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧
        A ⊆ N ∧ ∀ x ∈ N, (ηj n : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (G n x)).compContinuousLinearMap
            (fderiv ℝ (G n) x) := by
    intro m m' k A G ω hG hprop
    have hex : ∀ n, ∃ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k,
        (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G n ⁻¹' K ∩ A)) →
        ∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ A ⊆ N ∧ ∀ x ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x =
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) k) (G n x)).compContinuousLinearMap
            (fderiv ℝ (G n) x) := by
      intro n
      by_cases hn : ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G n ⁻¹' K ∩ A)
      · obtain ⟨η, -, N, hN, hAN, -, -, hηN, -⟩ :=
          DifferentialGeometry.Analysis.GeometricMeasure.Currents.exists_compatible_testForm m m' k univ univ A (G n) isOpen_univ
            (subset_univ A) (hG n) (fun K hK _ => hn K hK) ω
        exact ⟨η, fun _ => ⟨N, hN, hAN, hηN⟩⟩
      · exact ⟨0, fun h' => absurd h' hn⟩
    choose ηj hηj using hex
    exact ⟨ηj, hprop.mono fun n hn => hηj n hn⟩
  have key : ∀ (k : ℕ) (E : Set (EuclideanSpace ℝ (Fin D))) (Λ : ℝ≥0) (δ b : ℝ)
      (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) k), IsClosed E → 0 < δ →
      LipschitzOnWith Λ f (thickening δ E) → (∀ x ∈ E, dist (f x) x ≤ b) → Y.mass < ∞ →
      (∀ (j : ℕ) (W : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (j + 1)), k = j + 1 → HEq W Y →
        W.boundary.mass < ∞) → Y.support ⊆ E →
      LipPF D D k Y f (Pf k Y) ∧ (∀ S', LipPF D D k Y f S' → S' = Pf k Y) ∧
      (Pf k Y).mass ≤ (Λ : ℝ≥0∞) ^ k * Y.mass ∧ (Pf k Y).support ⊆ closure (f '' Y.support) ∧
      ∃ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (D + 1)))) (k + 1), PC D k Y Z ∧
        (∀ Z', PC D k Y Z' → Z' = Z) ∧
        Z.support ⊆ {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ Y.support} ∧
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (D + 1)))) (k + 1))
          (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin D))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin D))
            (v : Fin k → EuclideanSpace ℝ (Fin D)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin D)) k) x v =
              (η : EuclideanForm (EuclideanSpace ℝ (Fin (D + 1))) (k + 1))
                ((EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
                  (Fin.cons s (EuclideanSpace.equiv (Fin D) ℝ x)))
                (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                  (EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
                    (Fin.cons 0 (EuclideanSpace.equiv (Fin D) ℝ (v i))))) →
          ContinuousOn (fun s => Y (φ s)) (Icc (0 : ℝ) 1)) ∧
        LipPF (D + 1) D (k + 1) Z h (Hf k Y) ∧
        (∀ S', LipPF (D + 1) D (k + 1) Z h S' → S' = Hf k Y) ∧
        (Hf k Y).support ⊆ closure (h '' Z.support) := by
    intro k E Λ δ b Y hE hδ hLip hb hYm hYn hYE
    have hYcl := hsupp_closed D k Y
    obtain ⟨SP, hSP, hSPu, hSPm, hSPs⟩ := hLPF.1 D D k Y f Λ δ hYm hYn hδ
      (hLip.mono (thickening_subset_of_subset δ hYE)) (hfprop E Λ δ b Y.support hYcl hYE hδ hLip hb)
    have hPY : Pf k Y = SP := hPf k Y SP ((hLipPF _ _ _ _ _ _).2 hSP)
      (fun S' hS' => hSPu S' ((hLipPF _ _ _ _ _ _).1 hS'))
    obtain ⟨Z, hZ, hZu, hZm, hZs, hZc, hZn⟩ := hIP.1 D k Y hYm
    have hZm' : Z.mass < ∞ := lt_of_le_of_lt hZm hYm
    have hZn' : ∀ (j : ℕ) (W : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (D + 1)))) (j + 1)),
        k + 1 = j + 1 → HEq W Z → W.boundary.mass < ∞ := by
      intro j W hj hW
      obtain rfl : k = j := Nat.succ.inj hj
      rw [eq_of_heq hW]
      exact hZn hYn
    have hZcyl : Z.support ⊆ {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ Y.support} := by
      rw [← hcyl]; exact hZs
    have hZE : Z.support ⊆ {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ E} :=
      hZcyl.trans fun y hy => ⟨hy.1, hYE hy.2⟩
    have hr : 0 < min 1 δ / 2 := by have := lt_min one_pos hδ; linarith
    obtain ⟨SH, hSH, hSHu, -, hSHs⟩ := hLPF.1 (D + 1) D (k + 1) Z h _ _ hZm' hZn' hr
      ((hhLip E Λ δ b hδ hLip hb).mono (thickening_subset_of_subset _ hZE))
      (hhprop E Λ δ b Z.support (hsupp_closed _ _ Z) hZE hδ hLip hb)
    have hHY : Hf k Y = SH := hHf k Y SH Z ((hPC _ _ _ _).2 hZ) ((hLipPF _ _ _ _ _ _).2 hSH)
      (fun Z' hZ' => hZu Z' ((hPC _ _ _ _).1 hZ'))
      (fun S' hS' => hSHu S' ((hLipPF _ _ _ _ _ _).1 hS'))
    rw [hPY, hHY]
    exact ⟨(hLipPF _ _ _ _ _ _).2 hSP, fun S' hS' => hSPu S' ((hLipPF _ _ _ _ _ _).1 hS'), hSPm,
      hSPs, Z, (hPC _ _ _ _).2 hZ, fun Z' hZ' => hZu Z' ((hPC _ _ _ _).1 hZ'), hZcyl, hZc,
      (hLipPF _ _ _ _ _ _).2 hSH, fun S' hS' => hSHu S' ((hLipPF _ _ _ _ _ _).1 hS'), hSHs⟩
  refine ⟨Pf, Hf, ?_, ?_⟩
  · intro k E Λ δ b X hE hδ hLip hb hXm hXn hXE
    obtain ⟨hPX, -, hPXm, hPXs, Z, hZ, -, hZcyl, hZc, hHX, -, hHXs⟩ :=
      key k E Λ δ b X hE hδ hLip hb hXm hXn hXE
    have hXcl := hsupp_closed D k X
    have hr : 0 < min 1 δ / 2 := by have := lt_min one_pos hδ; linarith
    have hZE : Z.support ⊆ {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ E} :=
      hZcyl.trans fun y hy => ⟨hy.1, hXE hy.2⟩
    refine ⟨?_, ?_, hPXs, ?_, ?_, ?_, ?_⟩
    · refine hPXm.trans ?_
      rw [mul_assoc]
      exact le_mul_of_one_le_left zero_le (hc1 k)
    · by_cases hb0 : 0 ≤ b
      · obtain ⟨fn, hn, L₂, hfns, hfnd, hfnu, hfnp, hhn, hhns, hhnd, hhnu, hhnp⟩ :=
          hAPX E Λ δ b X.support hXcl hXE hδ hLip hb
        have hOo : IsOpen {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Ioo (-1 : ℝ) 2 ∧
            tl y ∈ thickening (δ / 2) X.support} :=
          (isOpen_Ioo.preimage tm.continuous).inter (isOpen_thickening.preimage tl.continuous)
        have hcylO : {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ X.support} ⊆
            {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Ioo (-1 : ℝ) 2 ∧ tl y ∈ thickening (δ / 2) X.support} :=
          fun y hy => ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
            self_subset_thickening (half_pos hδ) _ hy.2⟩
        have hXB : X.mass ≤ ENNReal.ofReal X.mass.toReal := (ENNReal.ofReal_toReal hXm.ne).ge
        have hΛ0 : (0 : ℝ) ≤ Λ := Λ.coe_nonneg
        have hc0k := hc₀ k
        have hbound : ∀ ψ ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin D))) (k + 1) univ, ∀ t, 0 < t →
            t ≤ δ / 2 →
              |Hf k X ψ| ≤ c₀ k * (b + (1 + Λ) * t + t) * (1 + Λ) ^ k * X.mass.toReal := by
          intro ψ hψ t ht htδ
          obtain ⟨η', hη'⟩ := hCF (D + 1) D (k + 1)
            {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ X.support} hn ψ hhns hhnp
          have hlim := (hLipPF _ _ _ _ _ _).1 hHX hn _ L₂ hOo (hZcyl.trans hcylO) hhns hhnd hhnu
            ψ η'
            (hη'.mono fun n ⟨N, hN, hcN, hηN⟩ => ⟨N, hN, hZcyl.trans hcN, hηN⟩)
          refine le_of_tendsto hlim.abs ?_
          filter_upwards [hη', hfnp, Metric.tendstoUniformlyOn_iff.1 hfnu t ht] with n hηn hpn hdn
          obtain ⟨N, hN, hcN, hηN⟩ := hηn
          have hGa : (fun y : EuclideanSpace ℝ (Fin (D + 1)) => fn n ((EuclideanSpace.equiv (Fin D) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (D + 1)) ℝ y))) +
                (EuclideanSpace.equiv (Fin (D + 1)) ℝ y 0) •
                  (id ((EuclideanSpace.equiv (Fin D) ℝ).symm
                    (Fin.tail (EuclideanSpace.equiv (Fin (D + 1)) ℝ y))) -
                    fn n ((EuclideanSpace.equiv (Fin D) ℝ).symm
                      (Fin.tail (EuclideanSpace.equiv (Fin (D + 1)) ℝ y))))) = hn n :=
            funext fun y => by rw [hhn, htl, htm]; rfl
          have hO2 : thickening t X.support ⊆ thickening (δ / 2) X.support := thickening_mono htδ _
          have := hc₀aff k X Z (fn n) id (thickening t X.support) (b + (1 + Λ) * t + t) (1 + Λ)
            X.mass.toReal (by nlinarith) (by linarith) ENNReal.toReal_nonneg hXB
            ((hPC _ _ _ _).1 hZ) (hfns n) contDiff_id isOpen_thickening
            (self_subset_thickening ht _)
            (fun x hx => by
              have h1 := hfdist E Λ δ b hLip hb t ht (htδ.trans (half_le_self hδ.le)) x
                (thickening_subset_of_subset t hXE hx)
              have h2 := (hdn x (hO2 hx)).le
              rw [id]
              linarith [dist_triangle x (f x) (fn n x)])
            (fun x hx => (hfnd n x (hO2 hx)).trans (by linarith))
            (fun x _ => by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le.trans (by linarith))
            hpn ψ 1 (η' n) hψ.2 ⟨N, hN, by rw [hcyl]; exact hcN, by rw [hGa]; exact hηN⟩
          simpa using this
        have hbound0 : ∀ ψ ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin D))) (k + 1) univ,
            |Hf k X ψ| ≤ c₀ k * b * (1 + Λ) ^ k * X.mass.toReal := by
          intro ψ hψ
          have hcont : Tendsto (fun t : ℝ => c₀ k * (b + (1 + Λ) * t + t) * (1 + Λ) ^ k *
              X.mass.toReal) (𝓝[>] 0) (𝓝 (c₀ k * (b + (1 + Λ) * 0 + 0) * (1 + Λ) ^ k *
                X.mass.toReal)) :=
            ((by fun_prop : Continuous fun t : ℝ => c₀ k * (b + (1 + Λ) * t + t) * (1 + Λ) ^ k *
              X.mass.toReal).tendsto 0).mono_left nhdsWithin_le_nhds
          have := ge_of_tendsto hcont (by
            filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with t ht using
              hbound ψ hψ t ht.1 ht.2.le)
          simpa using this
        refine (hmass_le D (k + 1) (Hf k X) _ fun ψ hψ =>
          (le_abs_self _).trans (hbound0 ψ hψ)).trans ?_
        have hp1 : 0 ≤ c₀ k * b := mul_nonneg hc0k hb0
        have hp2 : 0 ≤ c₀ k * b * (1 + (Λ : ℝ)) ^ k := mul_nonneg hp1 (pow_nonneg (by linarith) k)
        rw [ENNReal.ofReal_mul hp2, ENNReal.ofReal_mul hp1, ENNReal.ofReal_mul hc0k,
          ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_add zero_le_one hΛ0, ENNReal.ofReal_one,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hXm.ne]
        gcongr
        exact hcc₀ k
      · have hE0 : E ⊆ ∅ := fun x hx => by
          have h1 := hb x hx
          have h2 : 0 ≤ dist (f x) x := dist_nonneg
          exact absurd (h2.trans h1) hb0
        have hZe : Z.support ⊆ ∅ := fun y hy => hE0 (hXE (hZcyl hy).2)
        have hHe : (Hf k X).support ⊆ ∅ := by
          refine hHXs.trans ?_
          rw [subset_empty_iff.1 hZe, image_empty, closure_empty]
        rw [hmass_zero D (k + 1) (Hf k X) (hzero_of_supp D (k + 1) (Hf k X) hHe)]
        exact zero_le
    · refine hHXs.trans (closure_minimal ?_ isClosed_cthickening)
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨ht, hx⟩ := hZcyl hy
      exact mem_cthickening_of_dist_le (h y) (tl y) b X.support hx (hhdist E b hb y ht (hXE hx))
    · intro hXim
      refine ⟨hLPFIM hS5 D D k X f Λ δ (Pf k X) hXim hδ
        (hLip.mono (thickening_subset_of_subset δ hXE))
        (hfprop E Λ δ b X.support hXcl hXE hδ hLip hb) ((hLipPF _ _ _ _ _ _).1 hPX), ?_⟩
      exact hLPFIM hS5 (D + 1) D (k + 1) Z h _ _ (Hf k X) (hIPIM D k X Z hXim ((hPC _ _ _ _).1 hZ))
        hr ((hhLip E Λ δ b hδ hLip hb).mono (thickening_subset_of_subset _ hZE))
        (hhprop E Λ δ b Z.support (hsupp_closed _ _ Z) hZE hδ hLip hb) ((hLipPF _ _ _ _ _ _).1 hHX)
    · intro α z ω ε hε hfz hωα
      obtain ⟨fh, fn, L, -, hhGeq, hfns, -, hfnu, hfnd, hfntan⟩ :=
        hSA D D f Λ X.support δ hδ (hLip.mono (thickening_subset_of_subset δ hXE))
      obtain ⟨r, hr0, hev⟩ := hfntan k α z ω ε hε hfz hωα
      have hunif : TendstoUniformlyOn fn f atTop (thickening (δ / 2) X.support) :=
        hfnu.tendstoUniformlyOn.congr_right (hhGeq.mono (thickening_mono (half_le_self hδ.le) _))
      have hlim := (hLipPF _ _ _ _ _ _).1 hPX fn (thickening (δ / 2) X.support) Λ isOpen_thickening
        (self_subset_thickening (half_pos hδ) _) hfns
        (Eventually.of_forall fun n x hx => hfnd n x hx) hunif ω (fun _ => 0)
        (hev.mono fun n hn => ⟨thickening r X.support, isOpen_thickening,
          self_subset_thickening hr0 _, fun x hx => by rw [hn x hx]; rfl⟩)
      have h0 : (fun _ : ℕ => X (0 : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin D))) k)) = fun _ => 0 :=
        funext fun _ => map_zero X.toAlgebraicCurrent
      rw [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · intro X₁ X₂ a a₁ hX₁m hX₁n hX₁E hX₂
      have hX₂s : X₂.support ⊆ X.support ∪ X₁.support :=
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.support_add_subset D k univ isOpen_univ X X₁ X₂ a a₁ hX₂
      have hX₂m : X₂.mass < ∞ := hmass_lin D k X X₁ X₂ a a₁ hXm hX₁m hX₂
      have hX₂n : ∀ (j : ℕ) (W : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (j + 1)), k = j + 1 →
          HEq W X₂ → W.boundary.mass < ∞ := by
        intro j W hj hW
        subst hj
        rw [eq_of_heq hW]
        refine hmass_lin D j X.boundary X₁.boundary X₂.boundary a a₁ (hXn j X rfl HEq.rfl)
          (hX₁n j X₁ rfl HEq.rfl) fun ω => ?_
        rw [CurrentOn.boundary_apply, CurrentOn.boundary_apply,
          CurrentOn.boundary_apply]
        exact hX₂ _
      have hUE : X.support ∪ X₁.support ⊆ E := union_subset hXE hX₁E
      obtain ⟨hP1, -, -, -, Z₁, hZ₁, -, hZ₁cyl, hZ₁c, hH1, -, -⟩ :=
        key k E Λ δ b X₁ hE hδ hLip hb hX₁m hX₁n hX₁E
      obtain ⟨hP2, -, -, -, Z₂, hZ₂, -, -, -, hH2, -, -⟩ :=
        key k E Λ δ b X₂ hE hδ hLip hb hX₂m hX₂n (hX₂s.trans hUE)
      refine ⟨hLPF.2.2 D D k X X₁ X₂ f Λ δ (Pf k X) (Pf k X₁) (Pf k X₂) a a₁ hδ
        (hLip.mono (thickening_subset_of_subset δ hUE))
        (hfprop E Λ δ b _ ((hsupp_closed D k X).union (hsupp_closed D k X₁)) hUE hδ hLip hb) hX₂
        ((hLipPF _ _ _ _ _ _).1 hPX) ((hLipPF _ _ _ _ _ _).1 hP1) ((hLipPF _ _ _ _ _ _).1 hP2), ?_⟩
      have hZlin : ∀ η, Z₂ η = a * Z η + a₁ * Z₁ η := by
        intro η
        obtain ⟨φ, -, hφ⟩ := slice_testForm D k η
        have hφ' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin D)) (v : Fin k → EuclideanSpace ℝ (Fin D)),
            (φ s : EuclideanForm (EuclideanSpace ℝ (Fin D)) k) x v =
              (η : EuclideanForm (EuclideanSpace ℝ (Fin (D + 1))) (k + 1))
                ((EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
                  (Fin.cons s (EuclideanSpace.equiv (Fin D) ℝ x)))
                (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                  (EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
                    (Fin.cons 0 (EuclideanSpace.equiv (Fin D) ℝ (v i)))) :=
          fun s _ x v => hφ s x v
        rw [(hPC _ _ _ _).1 hZ₂ η φ hφ', (hPC _ _ _ _).1 hZ η φ hφ', (hPC _ _ _ _).1 hZ₁ η φ hφ']
        have hi : IntervalIntegrable (fun s => X (φ s)) volume 0 1 :=
          (hZc η φ hφ').intervalIntegrable_of_Icc zero_le_one
        have hi₁ : IntervalIntegrable (fun s => X₁ (φ s)) volume 0 1 :=
          (hZ₁c η φ hφ').intervalIntegrable_of_Icc zero_le_one
        simp only [hX₂]
        rw [intervalIntegral.integral_add (hi.const_mul a) (hi₁.const_mul a₁),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hCE : Z.support ∪ Z₁.support ⊆ {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ E} :=
        union_subset hZE (hZ₁cyl.trans fun y hy => ⟨hy.1, hX₁E hy.2⟩)
      exact hLPF.2.2 (D + 1) D (k + 1) Z Z₁ Z₂ h _ _ (Hf k X) (Hf k X₁) (Hf k X₂) a a₁ hr
        ((hhLip E Λ δ b hδ hLip hb).mono (thickening_subset_of_subset _ hCE))
        (hhprop E Λ δ b _ ((hsupp_closed _ _ Z).union (hsupp_closed _ _ Z₁)) hCE hδ hLip hb) hZlin
        ((hLipPF _ _ _ _ _ _).1 hHX) ((hLipPF _ _ _ _ _ _).1 hH1) ((hLipPF _ _ _ _ _ _).1 hH2)
  · intro j E Λ δ b X hE hδ hLip hb hXm hXbm hXE
    have hXn : ∀ (i : ℕ) (W : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (i + 1)), j + 1 = i + 1 →
        HEq W X → W.boundary.mass < ∞ := by
      intro i W hi hW
      obtain rfl : j = i := Nat.succ.inj hi
      rw [eq_of_heq hW]
      exact hXbm
    have hXbs : X.boundary.support ⊆ X.support := DifferentialGeometry.Analysis.GeometricMeasure.Currents.support_boundary_subset D j univ X
    have hXbn : ∀ (i : ℕ) (W : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin D))) (i + 1)), j = i + 1 →
        HEq W X.boundary → W.boundary.mass < ∞ := by
      intro i W hi hW
      subst hi
      rw [eq_of_heq hW, CurrentOn.boundary_boundary,
        hmass_zero D i 0 fun ω => CurrentOn.zero_apply ω]
      exact ENNReal.zero_lt_top
    obtain ⟨hPX, -, -, -, Z, hZ, -, hZcyl, -, hHX, -, -⟩ :=
      key (j + 1) E Λ δ b X hE hδ hLip hb hXm hXn hXE
    obtain ⟨-, hPXbu, -, -, Z', hZ', -, hZ'cyl, -, hHXb, -, -⟩ :=
      key j E Λ δ b X.boundary hE hδ hLip hb hXbm hXbn (hXbs.trans hXE)
    refine ⟨?_, ?_⟩
    · exact hPXbu _ ((hLipPF _ _ _ _ _ _).2 (hLPF.2.1 D D j X f Λ δ (Pf (j + 1) X) hXm hXbm hδ
        (hLip.mono (thickening_subset_of_subset δ hXE))
        (hfprop E Λ δ b X.support (hsupp_closed D (j + 1) X) hXE hδ hLip hb)
        ((hLipPF _ _ _ _ _ _).1 hPX)))
    · intro ω
      obtain ⟨fn, hn, L₂, hfns, hfnd, hfnu, hfnp, hhn, hhns, hhnd, hhnu, hhnp⟩ :=
        hAPX E Λ δ b X.support (hsupp_closed D (j + 1) X) hXE hδ hLip hb
      have hOo : IsOpen {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Ioo (-1 : ℝ) 2 ∧
          tl y ∈ thickening (δ / 2) X.support} :=
        (isOpen_Ioo.preimage tm.continuous).inter (isOpen_thickening.preimage tl.continuous)
      have hcylO : {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ X.support} ⊆
          {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Ioo (-1 : ℝ) 2 ∧ tl y ∈ thickening (δ / 2) X.support} :=
        fun y hy => ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
          self_subset_thickening (half_pos hδ) _ hy.2⟩
      have hZ'X : Z'.support ⊆ {y : EuclideanSpace ℝ (Fin (D + 1)) | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ X.support} :=
        hZ'cyl.trans fun y hy => ⟨hy.1, hXbs hy.2⟩
      obtain ⟨η₀, hη₀⟩ := hCF D D (j + 1) X.support fn ω hfns hfnp
      obtain ⟨η', hη'⟩ := hCF (D + 1) D (j + 1 + 1)
        {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ X.support} hn (extDerivTestOn univ (j + 1) ω)
          hhns hhnp
      obtain ⟨θ', hθ'⟩ := hCF (D + 1) D (j + 1)
        {y | tm y ∈ Icc (0 : ℝ) 1 ∧ tl y ∈ X.support} hn ω hhns hhnp
      have l1 := (hLipPF _ _ _ _ _ _).1 hPX fn _ Λ isOpen_thickening
        (self_subset_thickening (half_pos hδ) _) hfns
        (Eventually.of_forall fun n x hx => hfnd n x hx) hfnu ω η₀ hη₀
      have l2 := (hLipPF _ _ _ _ _ _).1 hHX hn _ L₂ hOo (hZcyl.trans hcylO) hhns hhnd hhnu
        (extDerivTestOn univ (j + 1) ω) η'
        (hη'.mono fun n ⟨N, hN, hcN, hηN⟩ => ⟨N, hN, hZcyl.trans hcN, hηN⟩)
      have l3 := (hLipPF _ _ _ _ _ _).1 hHXb hn _ L₂ hOo (hZ'X.trans hcylO) hhns hhnd hhnu ω θ'
        (hθ'.mono fun n ⟨N, hN, hcN, hθN⟩ => ⟨N, hN, hZ'X.trans hcN, hθN⟩)
      have heq : (fun n => X ω - X (η₀ n)) =ᶠ[atTop] fun n => Z (η' n) + Z' (θ' n) := by
        filter_upwards [hη₀, hη', hθ', hhnp] with n h0 h1 h2 hp
        have hj0 : (fun x => hn n ((EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
            (Fin.cons 0 (EuclideanSpace.equiv (Fin D) ℝ x)))) = fn n :=
          funext fun x => by rw [hhn, htl_cons, htm_cons, zero_smul, add_zero]
        have hj1 : (fun x => hn n ((EuclideanSpace.equiv (Fin (D + 1)) ℝ).symm
            (Fin.cons 1 (EuclideanSpace.equiv (Fin D) ℝ x)))) = fun x => x :=
          funext fun x => by rw [hhn, htl_cons, htm_cons, one_smul, add_sub_cancel]
        obtain ⟨N₀, hN₀, hXN₀, hη₀N⟩ := h0
        obtain ⟨N₁, hN₁, hcN₁, hη'N⟩ := h1
        obtain ⟨N₂, hN₂, hcN₂, hθN⟩ := h2
        refine hSH.2.1 D D j X Z Z' (hn n) hXm ((hPC _ _ _ _).1 hZ) ((hPC _ _ _ _).1 hZ') (hhns n)
          (by rw [hcyl]; exact hp) ω (η₀ n) ω (η' n) (θ' n)
          ⟨N₀, hN₀, hXN₀, fun x hx => by rw [hj0]; exact hη₀N x hx⟩
          ⟨univ, isOpen_univ, subset_univ _, fun x _ => by
            rw [hj1, fderiv_fun_id]; exact (ContinuousAlternatingMap.ext fun v => rfl)⟩
          ⟨N₁, hN₁, by rw [hcyl]; exact hcN₁, hη'N⟩ ⟨N₂, hN₂, by rw [hcyl]; exact hcN₂, hθN⟩
      rw [CurrentOn.boundary_apply]
      exact tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.sub l1) (l2.add l3) heq

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

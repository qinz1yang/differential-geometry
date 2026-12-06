/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Forms
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.LocalEquality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Mass
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.MassCompactness
public import DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable.Basic
public import DifferentialGeometry.Geometry.TensorField.Alternating.Composition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section
private theorem euclideanCovectorNorm_smul : ∀ (P q : ℕ) (c : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) q), euclideanCovectorNorm (c • α) = |c| * euclideanCovectorNorm α := by
  intro P q c α
  unfold euclideanCovectorNorm
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs
  · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
  · simp
protected theorem apply_eq_zero_of_disjoint_support :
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
private theorem apply_eq_of_eqOn_nhds_support :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (ψ φ : TestFormOn U n)
      (N : Set (EuclideanSpace ℝ (Fin P))), IsOpen N → T.support ⊆ N →
      (∀ x ∈ N, (ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = (φ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) →
      T ψ = T φ := by
  intro P n U T ψ φ N hN hTN hψφ
  have hsupp : tsupport ((ψ - φ : TestFormOn U n) : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ Nᶜ := by
    refine closure_minimal ?_ hN.isClosed_compl
    intro x hx hxN
    apply hx
    rw [Submodule.coe_sub, Pi.sub_apply, hψφ x hxN, sub_self]
  have hzero : T (ψ - φ) = 0 :=
    DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support P n U T (ψ - φ)
      (Set.disjoint_of_subset_left hsupp (Set.disjoint_compl_left_iff_subset.2 hTN))
  have hsub : T.toAlgebraicCurrent (ψ - φ) = T.toAlgebraicCurrent ψ - T.toAlgebraicCurrent φ := map_sub T.toAlgebraicCurrent ψ φ
  change T.toAlgebraicCurrent ψ = T.toAlgebraicCurrent φ
  rw [← sub_eq_zero, ← hsub]
  exact hzero
private theorem support_lemmas :
    (∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (Z : CurrentOn U (m + 1)),
      Z.boundary.support ⊆ Z.support) ∧
    (∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (K : Set (EuclideanSpace ℝ (Fin P)))
      (Zj : ℕ → CurrentOn U n) (Z : CurrentOn U n), IsClosed K →
      (∀ j, (Zj j).support ⊆ K) → WeaklyConvergesOn Zj Z → Z.support ⊆ K) ∧
    (∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (Z₁ Z₂ Z : CurrentOn U n) (a b : ℝ),
      (∀ ω : TestFormOn U n, Z ω = a * Z₁ ω + b * Z₂ ω) →
      Z.support ⊆ Z₁.support ∪ Z₂.support) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P m U Z x hx
    refine ⟨hx.1, fun hxZ => hx.2 ?_⟩
    obtain ⟨W, ⟨⟨hWo, hWc, hWU⟩, hWv⟩, hxW⟩ := Set.mem_sUnion.1 hxZ
    refine Set.mem_sUnion.2 ⟨W, ⟨⟨hWo, hWc, hWU⟩, fun φ hφ => ?_⟩, hxW⟩
    rw [CurrentOn.boundary_apply]
    exact hWv _ ((tsupport_extDeriv_subset _).trans hφ)
  · intro P n U hU K Zj Z hK hZj hconv x hx
    by_contra hxK
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.sdiff hK) x ⟨hx.1, hxK⟩
    have hr : 0 < ε / 2 := half_pos hε
    have hcl : closure (ball x (ε / 2)) ⊆ U \ K := by
      rw [closure_ball x hr.ne']
      exact (closedBall_subset_ball (half_lt_self hε)).trans hball
    refine hx.2 (Set.mem_sUnion.2 ⟨ball x (ε / 2), ⟨⟨isOpen_ball, ?_,
      hcl.trans sdiff_subset⟩, fun ω hω => ?_⟩, mem_ball_self hr⟩)
    · rw [closure_ball x hr.ne']
      exact isCompact_closedBall x _
    · have h0 : ∀ j, Zj j ω = 0 := fun j =>
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support P n U (Zj j) ω
          (Set.disjoint_left.2 fun y hy hyS => (hcl (subset_closure (hω hy))).2 (hZj j hyS))
      have hlim := hconv ω
      simp only [h0] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  · intro P n U hU Z₁ Z₂ Z a b hZ x hx
    by_contra hx12
    have h1 : x ∈ Z₁.zeroRegion := by
      by_contra h
      exact hx12 (Or.inl ⟨hx.1, h⟩)
    have h2 : x ∈ Z₂.zeroRegion := by
      by_contra h
      exact hx12 (Or.inr ⟨hx.1, h⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      ((Z₁.isOpen_zeroRegion.inter Z₂.isOpen_zeroRegion).inter hU) x ⟨⟨h1, h2⟩, hx.1⟩
    have hr : 0 < ε / 2 := half_pos hε
    have hcl : closure (ball x (ε / 2)) ⊆ Z₁.zeroRegion ∩ Z₂.zeroRegion ∩ U := by
      rw [closure_ball x hr.ne']
      exact (closedBall_subset_ball (half_lt_self hε)).trans hball
    refine hx.2 (Set.mem_sUnion.2 ⟨ball x (ε / 2), ⟨⟨isOpen_ball, ?_,
      hcl.trans inter_subset_right⟩, fun ω hω => ?_⟩, mem_ball_self hr⟩)
    · rw [closure_ball x hr.ne']
      exact isCompact_closedBall x _
    · have e1 : Z₁ ω = 0 :=
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support P n U Z₁ ω
          (Set.disjoint_left.2 fun y hy hyS => hyS.2 (hcl (subset_closure (hω hy))).1.1)
      have e2 : Z₂ ω = 0 :=
        DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support P n U Z₂ ω
          (Set.disjoint_left.2 fun y hy hyS => hyS.2 (hcl (subset_closure (hω hy))).1.2)
      rw [hZ ω, e1, e2]
      ring
theorem exists_slice_testForm :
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
theorem sum_sq_all_tuples_eq_factorial_mul :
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
private theorem sum_sq_all_tuples_onb_invariant :
    ∀ (P k : ℕ) (u v : OrthonormalBasis (Fin P) ℝ (EuclideanSpace ℝ (Fin P))) (φ : Covector (EuclideanSpace ℝ (Fin P)) k),
      ∑ I : Fin k → Fin P, (φ (fun i => u (I i))) ^ 2 =
        ∑ I : Fin k → Fin P, (φ (fun i => v (I i))) ^ 2 := by
  intro P k u v
  induction k with
  | zero =>
    intro φ
    exact Fintype.sum_congr _ _ fun I => by
      rw [Subsingleton.elim (fun i => u (I i)) (fun i => v (I i))]
  | succ k ih =>
    intro φ
    have hsplit : ∀ w : OrthonormalBasis (Fin P) ℝ (EuclideanSpace ℝ (Fin P)),
        ∑ I : Fin (k + 1) → Fin P, (φ (fun i => w (I i))) ^ 2 =
          ∑ i : Fin P, ∑ J : Fin k → Fin P, (φ.curryLeft (w i) (fun j => w (J j))) ^ 2 := by
      intro w
      rw [← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin P).sum_comp]
      refine Fintype.sum_congr _ _ fun p => ?_
      rw [ContinuousAlternatingMap.curryLeft_apply_apply]
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;>
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero,
          Matrix.cons_val_succ]
    rw [hsplit u, hsplit v]
    simp_rw [ih]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Fintype.sum_congr _ _ fun J => ?_
    let ℓ : StrongDual ℝ (EuclideanSpace ℝ (Fin P)) :=
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin P)) ℝ (fun j => v (J j))).comp φ.curryLeft
    have hu := u.norm_dual ℓ
    have hv := v.norm_dual ℓ
    simp only [ℓ, ContinuousLinearMap.comp_apply, ContinuousAlternatingMap.apply_apply] at hu hv
    rw [← hu, ← hv]
theorem euclideanCovectorNorm_sq_eq_sum_orthonormalBasis :
    ∀ (P k : ℕ) (u : OrthonormalBasis (Fin P) ℝ (EuclideanSpace ℝ (Fin P))) (φ : Covector (EuclideanSpace ℝ (Fin P)) k),
      euclideanCovectorNorm φ ^ 2 =
        ∑ I : Fin k → Fin P, if StrictMono I then (φ (fun i => u (I i))) ^ 2 else 0 := by
  intro P k u φ
  have key := (sum_sq_all_tuples_eq_factorial_mul P k
      (EuclideanSpace.basisFun (Fin P) ℝ) φ).symm.trans
    ((sum_sq_all_tuples_onb_invariant P k
      (EuclideanSpace.basisFun (Fin P) ℝ) u φ).trans
        (sum_sq_all_tuples_eq_factorial_mul P k u φ))
  rw [euclideanCovectorNorm, Real.sq_sqrt]
  · exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero) key
  · exact Finset.sum_nonneg fun I _ => by split_ifs <;> positivity
private theorem affine_homotopy_contDiff_fderiv :
    ∀ (m m' : ℕ) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) ∧ ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)), fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (EuclideanSpace.single 0 1) = F₁ x - F₀ x ∧ ∀ v : EuclideanSpace ℝ (Fin m), fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ v))) = (1 - s) • fderiv ℝ F₀ x v + s • fderiv ℝ F₁ x v := by
  intro m m' F₀ F₁ hF₀ hF₁
  let tL : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj 0 ∘L (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap
  let tlL : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.pi fun j : Fin m => ContinuousLinearMap.proj j.succ) ∘L
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap
  have hG : (fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) +
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) •
          (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) -
            F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) =
      fun y => F₀ (tlL y) + tL y • (F₁ (tlL y) - F₀ (tlL y)) := rfl
  have htL : ∀ (τ : ℝ) (z : EuclideanSpace ℝ (Fin m)), tL ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons τ (EuclideanSpace.equiv (Fin m) ℝ z))) = τ := fun τ z => rfl
  have htlL : ∀ (τ : ℝ) (z : EuclideanSpace ℝ (Fin m)), tlL ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons τ (EuclideanSpace.equiv (Fin m) ℝ z))) = z := fun τ z => rfl
  have htL₀ : tL (EuclideanSpace.single 0 1) = 1 := by simp [tL]
  have htlL₀ : tlL (EuclideanSpace.single 0 1) = 0 := by
    ext j
    simp [tlL, Fin.succ_ne_zero]
  clear_value tL tlL
  have hD : ∀ y : EuclideanSpace ℝ (Fin (m + 1)), HasFDerivAt (fun y => F₀ (tlL y) + tL y • (F₁ (tlL y) - F₀ (tlL y)))
      ((fderiv ℝ F₀ (tlL y)).comp tlL + (tL y • ((fderiv ℝ F₁ (tlL y)).comp tlL -
        (fderiv ℝ F₀ (tlL y)).comp tlL) + tL.smulRight (F₁ (tlL y) - F₀ (tlL y)))) y := by
    intro y
    have h₀ : HasFDerivAt (fun y => F₀ (tlL y)) ((fderiv ℝ F₀ (tlL y)).comp tlL) y :=
      ((hF₀.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y tlL.hasFDerivAt
    have h₁ : HasFDerivAt (fun y => F₁ (tlL y)) ((fderiv ℝ F₁ (tlL y)).comp tlL) y :=
      ((hF₁.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y tlL.hasFDerivAt
    exact h₀.add (tL.hasFDerivAt.smul (h₁.sub h₀))
  refine ⟨?_, fun s x => ⟨?_, fun v => ?_⟩⟩
  · rw [hG]
    exact (hF₀.comp tlL.contDiff).add
      (tL.contDiff.smul ((hF₁.comp tlL.contDiff).sub (hF₀.comp tlL.contDiff)))
  · rw [hG, (hD _).fderiv, htlL, htL, add_apply, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, htL₀, htlL₀, map_zero, map_zero, sub_zero, smul_zero,
      one_smul, zero_add, zero_add]
  · rw [hG, (hD _).fderiv, htlL, htL, add_apply, add_apply, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, htlL, htL, zero_smul, add_zero, smul_sub, sub_smul,
      one_smul]
    abel
private theorem affine_homotopy_isCompact_preimage_cyl :
    ∀ (m m' : ℕ) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (S : Set (EuclideanSpace ℝ (Fin m))) (s : ℝ), Continuous F₀ → Continuous F₁ → IsClosed S → (∀ x ∈ S, dist (F₁ x) (F₀ x) ≤ s) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ S)) → ∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ S}) := by
  intro m m' F₀ F₁ S s hF₀ hF₁ hS hs hprop K hK
  let tL : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let tlL : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap ∘L
      (ContinuousLinearMap.pi fun j : Fin m => ContinuousLinearMap.proj j.succ) ∘L
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap
  let Φ : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun p =>
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons p.1 (EuclideanSpace.equiv (Fin m) ℝ p.2))
  have hΦ : Continuous Φ :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      (Continuous.finCons (A := fun _ => ℝ) continuous_fst
        ((EuclideanSpace.equiv (Fin m) ℝ).continuous.comp continuous_snd))
  have hQ : IsCompact (Φ '' (Icc (0 : ℝ) 1 ×ˢ (F₀ ⁻¹' cthickening s K ∩ S))) :=
    (isCompact_Icc.prod (hprop _ (hK.cthickening (r := s)))).image hΦ
  refine hQ.of_isClosed_subset ?_ ?_
  · have hG : Continuous fun y => F₀ (tlL y) + tL y • (F₁ (tlL y) - F₀ (tlL y)) :=
      (hF₀.comp tlL.continuous).add (tL.continuous.smul
        ((hF₁.comp tlL.continuous).sub (hF₀.comp tlL.continuous)))
    exact (hK.isClosed.preimage hG).inter
      ((isClosed_Icc.preimage tL.continuous).inter (hS.preimage tlL.continuous))
  · rintro y ⟨hyK, hy01, hyS⟩
    have hGy : F₀ (tlL y) + tL y • (F₁ (tlL y) - F₀ (tlL y)) ∈ K := hyK
    have hτ : tL y ∈ Icc (0 : ℝ) 1 := hy01
    have hx : tlL y ∈ S := hyS
    have hdist : dist (F₀ (tlL y)) (F₀ (tlL y) + tL y • (F₁ (tlL y) - F₀ (tlL y))) ≤ s := by
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hτ.2).trans (hs _ hx)
    have hΦy : Φ (tL y, tlL y) = y := by
      change (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0)
          (EuclideanSpace.equiv (Fin m) ℝ ((EuclideanSpace.equiv (Fin m) ℝ).symm
            (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) = y
      rw [ContinuousLinearEquiv.apply_symm_apply, Fin.cons_self_tail,
        ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨(tL y, tlL y), ⟨hτ, mem_cthickening_of_dist_le _ _ s K hGy hdist, hx⟩, hΦy⟩
theorem exists_compatible_testForm :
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
private theorem horizontal_slices :
    ∀ (m q : ℕ) (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) q),
      ∃ Ψ Ψ' : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q,
        (∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)),
          (Ψ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
            (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) ∧
        ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)),
          (Ψ' s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
            fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (EuclideanSpace.single 0 1)
              (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) := by
  have hCF := exists_compatible_testForm
  intro m q ψ
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun w => Fin.cons 0 w
      map_add' := by
        intro a b; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
      map_smul' := by
        intro c a; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp }
  let ι : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap ∘L
      LinearMap.toContinuousLinearMap L ∘L (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have hιv : ∀ v : EuclideanSpace ℝ (Fin m), ι v = (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ v)) :=
    fun v => rfl
  have hj : ∀ s : ℝ, (fun x : EuclideanSpace ℝ (Fin m) =>
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) =
      fun x => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s 0) + ι x := by
    intro s
    funext x
    rw [hιv]
    apply (EuclideanSpace.equiv (Fin (m + 1)) ℝ).injective
    simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hnorm : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)), ‖x‖ ≤ ‖(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))‖ := by
    intro s x
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    apply Real.sqrt_le_sqrt
    simp only [Real.norm_eq_abs, sq_abs, PiLp.continuousLinearEquiv_symm_apply,
      Fin.cons_zero, Fin.cons_succ, PiLp.continuousLinearEquiv_apply, le_add_iff_nonneg_left]
    positivity
  have hslice : ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) q) (s : ℝ),
      ∃ η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)),
        (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v = (ω : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (fun i => ι (v i)) := by
    intro ω s
    have hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : EuclideanSpace ℝ (Fin m) =>
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) := by
      rw [hj s]
      exact contDiff_const.add ι.contDiff
    have hfd : ∀ x, fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) =>
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) x = ι := by
      intro x
      rw [hj s]
      exact ((ι.hasFDerivAt).const_add _).fderiv
    have hpr : ∀ K : Set (EuclideanSpace ℝ (Fin (m + 1))), IsCompact K → K ⊆ univ →
        IsCompact ((fun x : EuclideanSpace ℝ (Fin m) => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) ⁻¹' K ∩ univ) := by
      intro K hK _
      rw [inter_univ]
      apply Metric.isCompact_of_isClosed_isBounded
      · exact hK.isClosed.preimage hsm.continuous
      · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
        refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin m))) (r := R)).subset ?_
        intro x hx
        have := hR hx
        rw [mem_closedBall, dist_zero_right] at this ⊢
        exact (hnorm s x).trans this
    obtain ⟨η, ζ, N, -, hAN, -, -, hη2, -⟩ := hCF m (m + 1) q univ univ univ _ isOpen_univ
      (subset_univ _) hsm hpr ω
    refine ⟨η, fun x v => ?_⟩
    rw [hη2 x (hAN (mem_univ x)), hfd x]
    rfl
  have hψ' : ∃ ψ' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) q, ∀ y,
      (ψ' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) y =
        fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) y (EuclideanSpace.single 0 1) := by
    refine ⟨⟨fun y => fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) y
        (EuclideanSpace.single 0 1), ⟨⟨?_, ?_⟩, subset_univ _⟩⟩, fun y => rfl⟩
    · exact (ψ.property.1.1.fderiv_right (by simp)).clm_apply contDiff_const
    · exact (ψ.property.1.2.fderiv ℝ).comp_left (g := fun L => L (EuclideanSpace.single 0 1)) rfl
  obtain ⟨ψ', hψ'⟩ := hψ'
  choose Ψ hΨ using fun s => hslice ψ s
  choose Ψ' hΨ' using fun s => hslice ψ' s
  refine ⟨Ψ, Ψ', fun s x v => ?_, fun s x v => ?_⟩
  · rw [hΨ s x v]
    rfl
  · rw [hΨ' s x v, hψ']
    rfl
private theorem slice_covectorNorm_le :
    (∀ (m k : ℕ) (γ : Covector (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) (γ' : Covector (EuclideanSpace ℝ (Fin m)) k),
      (∀ v : Fin k → EuclideanSpace ℝ (Fin m), γ' v = γ (Fin.cons (EuclideanSpace.single 0 1) fun i =>
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
      euclideanCovectorNorm γ' ≤ euclideanCovectorNorm γ) ∧
    (∀ (m q : ℕ) (γ : Covector (EuclideanSpace ℝ (Fin (m + 1))) q) (γ' : Covector (EuclideanSpace ℝ (Fin m)) q),
      (∀ v : Fin q → EuclideanSpace ℝ (Fin m), γ' v = γ (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
      euclideanCovectorNorm γ' ≤ euclideanCovectorNorm γ) ∧
    (∀ (P n : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) n),
      euclideanCovectorNorm α ≤ Real.sqrt ((P : ℝ) ^ n) * ‖α‖) := by
  have hb0 : ∀ m : ℕ, (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) =
      EuclideanSpace.basisFun (Fin (m + 1)) ℝ 0 := by
    intro m; simp [EuclideanSpace.basisFun_apply]
  have hbι : ∀ (m : ℕ) (j : Fin m), (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (EuclideanSpace.basisFun (Fin m) ℝ j))) =
      EuclideanSpace.basisFun (Fin (m + 1)) ℝ j.succ := by
    intro m j
    apply (EuclideanSpace.equiv (Fin (m + 1)) ℝ).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [EuclideanSpace.basisFun_apply]
  have key : ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (g : A → B),
      Function.Injective g → ∀ (F : B → ℝ) (G : A → ℝ), (∀ b, 0 ≤ F b) →
      (∀ a, G a ≤ F (g a)) → ∑ a, G a ≤ ∑ b, F b := by
    intro A B _ _ _ g hg F G hF hG
    calc ∑ a, G a ≤ ∑ a, F (g a) := Finset.sum_le_sum (fun a _ => hG a)
      _ = ∑ b ∈ Finset.univ.image g, F b := (Finset.sum_image (fun a _ b _ h => hg h)).symm
      _ ≤ ∑ b, F b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => hF b)
  refine ⟨?_, ?_, ?_⟩
  · intro m k γ γ' hγ'
    unfold euclideanCovectorNorm
    apply Real.sqrt_le_sqrt
    apply key (fun I : Fin k → Fin m =>
      (Fin.cons 0 (fun i => (I i).succ) : Fin (k + 1) → Fin (m + 1)))
    · intro I I' h
      funext i
      have := congrFun h i.succ
      simpa using this
    · intro J; split_ifs <;> positivity
    · intro I
      by_cases h1 : StrictMono I
      · have h2 : StrictMono (Fin.cons 0 (fun i => (I i).succ) : Fin (k + 1) → Fin (m + 1)) := by
          intro a b hab
          induction a using Fin.cases with
          | zero =>
            induction b using Fin.cases with
            | zero => exact absurd hab (lt_irrefl _)
            | succ j => simp [Fin.succ_pos]
          | succ i =>
            induction b using Fin.cases with
            | zero => exact absurd hab (Fin.not_lt_zero _)
            | succ j =>
              simp only [Fin.cons_succ, Fin.succ_lt_succ_iff] at hab ⊢
              exact h1 hab
        rw [ite_eq_left h1, ite_eq_left h2, hγ']
        apply le_of_eq
        congr 2
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero]
          exact hb0 m
        · simp only [Fin.cons_succ]
          exact hbι m (I i)
      · rw [ite_eq_right h1]
        split_ifs <;> positivity
  · intro m q γ γ' hγ'
    unfold euclideanCovectorNorm
    apply Real.sqrt_le_sqrt
    apply key (fun I : Fin q → Fin m => (fun i => (I i).succ : Fin q → Fin (m + 1)))
    · intro I I' h
      funext i
      have := congrFun h i
      simpa using this
    · intro J; split_ifs <;> positivity
    · intro I
      by_cases h1 : StrictMono I
      · have h2 : StrictMono (fun i => (I i).succ : Fin q → Fin (m + 1)) :=
          fun a b hab => Fin.succ_lt_succ_iff.mpr (h1 hab)
        rw [ite_eq_left h1, ite_eq_left h2, hγ']
        apply le_of_eq
        congr 2
        funext i
        exact hbι m (I i)
      · rw [ite_eq_right h1]
        split_ifs <;> positivity
  · intro P n α
    have hcoef : ∀ I : Fin n → Fin P,
        |α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))| ≤ ‖α‖ := by
      intro I
      have h := ContinuousAlternatingMap.le_opNorm α
        (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
      simp only [OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one,
        Real.norm_eq_abs] at h
      exact h
    rw [euclideanCovectorNorm]
    calc Real.sqrt _ ≤ Real.sqrt ((P : ℝ) ^ n * ‖α‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          calc _ ≤ ∑ _I : Fin n → Fin P, ‖α‖ ^ 2 := by
                apply Finset.sum_le_sum
                intro I _
                split_ifs
                · rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hcoef I) 2
                · positivity
            _ = (P : ℝ) ^ n * ‖α‖ ^ 2 := by simp [Finset.card_univ]
      _ = Real.sqrt ((P : ℝ) ^ n) * ‖α‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
theorem sum_sq_tuples_eq_factorial_mul_norm :
    ∀ (m j : ℕ) (γ : Covector (EuclideanSpace ℝ (Fin m)) j),
      ∑ i : Fin j → Fin m, (γ (fun k => EuclideanSpace.basisFun (Fin m) ℝ (i k))) ^ 2 =
        (j.factorial : ℝ) * euclideanCovectorNorm γ ^ 2 := by
  intro m j γ
  rw [euclideanCovectorNorm_sq_eq_sum_orthonormalBasis m j (EuclideanSpace.basisFun (Fin m) ℝ) γ]
  exact sum_sq_all_tuples_eq_factorial_mul m j (EuclideanSpace.basisFun (Fin m) ℝ) γ
theorem sum_sq_comp_basis_le : ∀ (P Q : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (f : EuclideanSpace ℝ (Fin Q) →ₗ[ℝ] ℝ), ∑ a : Fin P, (f (L (EuclideanSpace.basisFun (Fin P) ℝ a))) ^ 2 ≤ ‖L‖ ^ 2 * ∑ b : Fin Q, (f (EuclideanSpace.basisFun (Fin Q) ℝ b)) ^ 2 := by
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
theorem multilinear_sum_sq_le :
    ∀ (P Q j : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (β : MultilinearMap (RingHom.id ℝ) (fun _ : Fin j => EuclideanSpace ℝ (Fin Q)) ℝ),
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
theorem euclideanCovectorNorm_pullback_le : ∀ (P Q j : ℕ) (L : EuclideanSpace ℝ (Fin P) →L[ℝ] EuclideanSpace ℝ (Fin Q)) (α : Covector (EuclideanSpace ℝ (Fin Q)) j), euclideanCovectorNorm (α.compContinuousLinearMap L) ≤ ‖L‖ ^ j * euclideanCovectorNorm α := by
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
private theorem apply_eq_of_eqOn_nhds_cyl :
    ∀ (m q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q)
      (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (q + 1)),
      (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (q + 1))
        (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (q + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
      ∀ (η η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (q + 1)) (N : Set (EuclideanSpace ℝ (Fin (m + 1)))),
        IsOpen N →
        {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
          (EuclideanSpace.equiv (Fin m) ℝ).symm
            (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N →
        (∀ y ∈ N, (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (q + 1)) y =
          (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (q + 1)) y) →
        Z η = Z η' := by
  intro m q X Z hZ η η' N hN hcyl hηη'
  obtain ⟨φ, -, hφ⟩ := exists_slice_testForm m q η
  obtain ⟨φ', -, hφ'⟩ := exists_slice_testForm m q η'
  rw [hZ η φ fun s _ => hφ s, hZ η' φ' fun s _ => hφ' s]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hj : Continuous fun x : EuclideanSpace ℝ (Fin m) => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)) :=
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      (continuous_const.finCons (EuclideanSpace.equiv (Fin m) ℝ).continuous)
  refine apply_eq_of_eqOn_nhds_support m q univ X (φ s) (φ' s) _
    (hN.preimage hj) (fun x hx => hcyl ?_) fun x hx => ?_
  · simp only [mem_ofPred_eq, ContinuousLinearEquiv.apply_symm_apply, Fin.cons_zero,
      Fin.tail_cons, ContinuousLinearEquiv.symm_apply_apply]
    exact ⟨hs, hx⟩
  · ext v
    rw [hφ, hφ', hηη' _ hx]
private theorem slice_compatible_testForm :
    ∀ (m m' q : ℕ) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')) (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) q)
      (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) q) (N : Set (EuclideanSpace ℝ (Fin (m + 1)))) (s : ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G →
      (∀ y ∈ N, (θ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) y =
        (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) →
      ∃ θs : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q,
        (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (θs : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
          (θ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
            (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) ∧
        ∀ x : EuclideanSpace ℝ (Fin m), (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)) ∈ N →
          (θs : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x =
            (ω ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap
              (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))) x) := by
  intro m m' q G ω θ N s hG hθN
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm : (Fin (m + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))).comp
      ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).finCons
        (EuclideanSpace.equiv (Fin m) ℝ : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → ℝ)))
  let j : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1)) := fun x =>
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))
  have hjd : ∀ x, HasFDerivAt j L x := fun x =>
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.hasFDerivAt.comp x
      ((hasFDerivAt_const s x).finCons (EuclideanSpace.equiv (Fin m) ℝ).hasFDerivAt)
  have hjs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) j := by
    refine contDiff_infty_iff_fderiv.2 ⟨fun x => (hjd x).differentiableAt, ?_⟩
    rw [show fderiv ℝ j = fun _ => L from funext fun x => (hjd x).fderiv]
    exact contDiff_const
  let tl : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m) := fun y =>
    (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))
  have htl : Continuous tl :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp <| continuous_pi fun i : Fin m =>
      (continuous_apply i.succ).comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous
  have htlj : ∀ x, tl (j x) = x := fun x => by
    simp only [tl, j, ContinuousLinearEquiv.apply_symm_apply, Fin.tail_cons,
      ContinuousLinearEquiv.symm_apply_apply]
  have hprop : ∀ K : Set (EuclideanSpace ℝ (Fin (m + 1))), IsCompact K → K ⊆ univ →
      IsCompact (j ⁻¹' K ∩ univ) := fun K hK _ => by
    rw [inter_univ]
    exact (hK.image htl).of_isClosed_subset (hK.isClosed.preimage hjs.continuous)
      fun x hx => ⟨j x, hx, htlj x⟩
  obtain ⟨θs, -, N₀, -, hN₀, -, -, hθsN, -⟩ :=
    exists_compatible_testForm m (m + 1) q univ univ univ j isOpen_univ
      subset_rfl hjs hprop θ
  have hθs : ∀ x, (θs : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x =
      ((θ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) (j x)).compContinuousLinearMap L := fun x => by
    rw [hθsN x (hN₀ (mem_univ x)), (hjd x).fderiv]
  refine ⟨θs, fun x v => by rw [hθs x]; rfl, fun x hx => ?_⟩
  have hGj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => G (j x)) ((fderiv ℝ G (j x)).comp L) x :=
    ((hG.differentiable (by simp)) (j x)).hasFDerivAt.comp x (hjd x)
  rw [hθs x, hGj.fderiv, hθN (j x) hx]
  ext v
  rfl
private theorem extDeriv_compatible : ∀ (P Q j : ℕ) (G : EuclideanSpace ℝ (Fin P) → EuclideanSpace ℝ (Fin Q)) (ω : EuclideanForm (EuclideanSpace ℝ (Fin Q)) j) (θ : EuclideanForm (EuclideanSpace ℝ (Fin P)) j) (N : Set (EuclideanSpace ℝ (Fin P))), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ω → IsOpen N → (∀ x ∈ N, θ x = (ω (G x)).compContinuousLinearMap (fderiv ℝ G x)) → ∀ x ∈ N, extDeriv θ x = ((extDeriv ω) (G x)).compContinuousLinearMap (fderiv ℝ G x) := by
  intro P Q j G ω θ N hG hω hN hθ x hx
  have hloc : θ =ᶠ[𝓝 x] fun y => (ω (G y)).compContinuousLinearMap (fderiv ℝ G y) :=
    Filter.eventually_of_mem (hN.mem_nhds hx) hθ
  exact hloc.extDeriv_eq.trans
    (extDeriv_pullback ((hω.differentiable (by simp)).differentiableAt) hG.contDiffAt (by simp))
private theorem current_of_bound :
    ∀ (P q : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (T₀ : TestFormOn U q →ₗ[ℝ] ℝ) (B : ℝ), 0 ≤ B →
      (∀ (ω : TestFormOn U q) (C : ℝ),
        (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) q) x) ≤ C) →
          |T₀ ω| ≤ B * C) →
      ∃ T : CurrentOn U q, (∀ ω, T ω = T₀ ω) ∧ T.mass ≤ ENNReal.ofReal B := by
  have hSN := slice_covectorNorm_le
  intro P q U T₀ B hB hbd
  have hC3 : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) q,
      euclideanCovectorNorm α ≤ Real.sqrt ((P : ℝ) ^ q) * ‖α‖ :=
    fun α => hSN.2.2 P q α
  set c := Real.sqrt ((P : ℝ) ^ q)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  refine ⟨⟨T₀, ?_⟩, fun ω => rfl, ?_⟩
  · intro ωs hconv
    obtain ⟨K, -, -, hsupp, -, hunif⟩ := hconv
    have h0 := hunif 0
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, B * c * δ < ε := by
      refine ⟨ε / (B * c + 1), by positivity, ?_⟩
      have hpos : 0 < B * c + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hpos]
      nlinarith [mul_nonneg hB hc0]
    rw [Metric.tendstoUniformlyOn_iff] at h0
    filter_upwards [h0 δ hδ] with n hn
    have hpt : ∀ x, euclideanCovectorNorm ((ωs n : EuclideanForm (EuclideanSpace ℝ (Fin P)) q) x) ≤ c * δ := by
      intro x
      by_cases hx : x ∈ K
      · have h1 := hn x hx
        rw [dist_comm, dist_eq_norm] at h1
        have h2 : iteratedFDeriv ℝ 0
            (((0 : TestFormOn U q) : EuclideanForm (EuclideanSpace ℝ (Fin P)) q)) x = 0 := by
          simp
        rw [h2, sub_zero, norm_iteratedFDeriv_zero] at h1
        calc euclideanCovectorNorm ((ωs n : EuclideanForm (EuclideanSpace ℝ (Fin P)) q) x)
            ≤ c * ‖(ωs n : EuclideanForm (EuclideanSpace ℝ (Fin P)) q) x‖ := hC3 _
          _ ≤ c * δ := mul_le_mul_of_nonneg_left h1.le hc0
      · have h3 : (ωs n : EuclideanForm (EuclideanSpace ℝ (Fin P)) q) x = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp n h))
        rw [h3, euclideanCovectorNorm_zero]
        positivity
    have h4 := hbd (ωs n) (c * δ) hpt
    rw [Real.dist_eq, sub_zero]
    calc |T₀ (ωs n)| ≤ B * (c * δ) := h4
      _ = B * c * δ := by ring
      _ < ε := hδε
  · apply sSup_le
    rintro _ ⟨ω, hω, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    have h5 := hbd ω 1 hω.2
    have h6 : T₀ ω ≤ |T₀ ω| := le_abs_self _
    change T₀ ω ≤ B
    linarith
private theorem slice_continuity : (∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), X.mass < ∞ → ∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → ContinuousOn (fun s => X (φ s)) (Icc (0 : ℝ) 1) ∧ ∀ C : ℝ, (∀ y, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) y) ≤ C) → ∀ s ∈ Icc (0 : ℝ) 1, |X (φ s)| ≤ X.mass.toReal * C) ∧ (∀ (m q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q), X.mass < ∞ → ∀ (ω : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) (Ψ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q), Continuous ω → HasCompactSupport ω → (∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (Ψ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v = ω ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Continuous (fun s => X (Ψ s)) ∧ ∀ C : ℝ, (∀ y, euclideanCovectorNorm (ω y) ≤ C) → ∀ s : ℝ, |X (Ψ s)| ≤ X.mass.toReal * C) := by
  have hSN := slice_covectorNorm_le
  have hMB : ∀ (m q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q), X.mass < ∞ →
      ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q) (C : ℝ),
        (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x) ≤ C) →
          |X ω| ≤ X.mass.toReal * C := by
    intro m q X hX ω C hC
    refine abs_apply_le_of_massOn_le m q univ univ X ω X.mass.toReal C
      ENNReal.toReal_nonneg ?_ (subset_univ _) hC
    rw [ENNReal.ofReal_toReal hX.ne]
    exact le_rfl
  have hcont : ∀ (m q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q), X.mass < ∞ →
      ∀ (F : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q) (S : Set ℝ),
        (∀ ε > 0, ∃ δ > 0, ∀ s ∈ S, ∀ s₀ ∈ S, |s - s₀| < δ → ∀ x,
          euclideanCovectorNorm (((F s - F s₀ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q) :
            EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x) ≤ ε) →
        ContinuousOn (fun s => X (F s)) S := by
    intro m q X hX F S hF s₀ hs₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hB : 0 ≤ X.mass.toReal := ENNReal.toReal_nonneg
    have hB1 : 0 < X.mass.toReal + 1 := by linarith
    obtain ⟨δ, hδ, hFδ⟩ := hF (ε / (X.mass.toReal + 1)) (div_pos hε hB1)
    refine ⟨δ, hδ, fun {s} hs hss₀ => ?_⟩
    rw [Real.dist_eq] at hss₀ ⊢
    have hsub : X (F s - F s₀) = X (F s) - X (F s₀) := map_sub X.toAlgebraicCurrent _ _
    rw [← hsub]
    calc |X (F s - F s₀)| ≤ X.mass.toReal * (ε / (X.mass.toReal + 1)) :=
          hMB m q X hX _ _ (hFδ s hs s₀ hs₀ hss₀)
      _ < (X.mass.toReal + 1) * (ε / (X.mass.toReal + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε hB1)
      _ = ε := by field_simp
  have hdist : ∀ (m : ℕ) (s s₀ : ℝ) (x : EuclideanSpace ℝ (Fin m)),
      dist ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
        ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s₀ (EuclideanSpace.equiv (Fin m) ℝ x))) = |s - s₀| := by
    intro m s s₀ x
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_succ]
    simp [Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hfrac : ∀ c ε : ℝ, 0 ≤ c → 0 < ε → c * (ε / (c + 1)) ≤ ε := by
    intro c ε hc hε
    have hc1 : 0 < c + 1 := by linarith
    calc c * (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hε hc1).le
      _ = ε := by field_simp
  refine ⟨?_, ?_⟩
  · intro m k X hX η φ hφ
    have hC1 := hSN.1 m k
    have hC3 := hSN.2.2 (m + 1) (k + 1)
    have hc0 : 0 ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) ^ (k + 1)) := Real.sqrt_nonneg _
    have huc : UniformContinuous (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) :=
      η.property.1.2.uniformContinuous_of_continuous η.property.1.1.continuous
    refine ⟨hcont m k X hX φ (Icc 0 1) fun ε hε => ?_, fun C hC s hs =>
      hMB m k X hX (φ s) C fun x => (hC1 _ _ fun v => hφ s hs x v).trans (hC _)⟩
    obtain ⟨δ, hδ, hηδ⟩ := Metric.uniformContinuous_iff.mp huc
      (ε / (Real.sqrt (((m + 1 : ℕ) : ℝ) ^ (k + 1)) + 1)) (by positivity)
    refine ⟨δ, hδ, fun s hs s₀ hs₀ hss₀ x => ?_⟩
    have h1 := hC1 ((η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
        ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) -
      (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
        ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s₀ (EuclideanSpace.equiv (Fin m) ℝ x))))
      (((φ s - φ s₀ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x) (by
        intro v
        change ((φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) - (φ s₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k)) x v = _
        rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hφ s hs x v, hφ s₀ hs₀ x v]
        rfl)
    refine h1.trans ((hC3 _).trans ((mul_le_mul_of_nonneg_left ?_ hc0).trans (hfrac _ ε hc0 hε)))
    rw [← dist_eq_norm]
    exact (hηδ (by rwa [hdist])).le
  · intro m q X hX ω Ψ hωc hωs hΨ
    have hC2 := hSN.2.1 m q
    have hC3 := hSN.2.2 (m + 1) q
    have hc0 : 0 ≤ Real.sqrt (((m + 1 : ℕ) : ℝ) ^ q) := Real.sqrt_nonneg _
    have huc : UniformContinuous ω := hωs.uniformContinuous_of_continuous hωc
    refine ⟨continuousOn_univ.mp (hcont m q X hX Ψ univ fun ε hε => ?_), fun C hC s =>
      hMB m q X hX (Ψ s) C fun x => (hC2 _ _ fun v => hΨ s x v).trans (hC _)⟩
    obtain ⟨δ, hδ, hωδ⟩ := Metric.uniformContinuous_iff.mp huc
      (ε / (Real.sqrt (((m + 1 : ℕ) : ℝ) ^ q) + 1)) (by positivity)
    refine ⟨δ, hδ, fun s _ s₀ _ hss₀ x => ?_⟩
    have h1 := hC2
      (ω ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) -
        ω ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s₀ (EuclideanSpace.equiv (Fin m) ℝ x))))
      (((Ψ s - Ψ s₀ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q) : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x) (by
        intro v
        change ((Ψ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) - (Ψ s₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) q)) x v = _
        rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, hΨ s x v, hΨ s₀ x v]
        rfl)
    refine h1.trans ((hC3 _).trans ((mul_le_mul_of_nonneg_left ?_ hc0).trans (hfrac _ ε hc0 hε)))
    rw [← dist_eq_norm]
    exact (hωδ (by rwa [hdist])).le
private theorem slice_extDeriv :
    (∀ (m : ℕ) (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) 0) (y : EuclideanSpace ℝ (Fin (m + 1)))
      (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
      ((extDerivTestOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) 0 ψ :
        TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1))
        y (Fin.cons (EuclideanSpace.single 0 1) fun i =>
          (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) =
      fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0) y (EuclideanSpace.single 0 1)
        (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) ∧
    (∀ (m j : ℕ) (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1))
      (φ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j) (s : ℝ),
      (∀ (x : EuclideanSpace ℝ (Fin m)) (w : Fin j → EuclideanSpace ℝ (Fin m)), (φ : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x w =
        (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
          (Fin.cons (EuclideanSpace.single 0 1) fun i =>
            (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (w i))))) →
      ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
        ((extDerivTestOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1) ψ :
          TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1 + 1))
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
          (Fin.cons (EuclideanSpace.single 0 1) fun i =>
            (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) =
        fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
          (EuclideanSpace.single 0 1)
          (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) -
        ((extDerivTestOn (univ : Set (EuclideanSpace ℝ (Fin m))) j φ :
          TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v) := by
  refine ⟨?_, ?_⟩
  · intro m ψ y v
    have hd : DifferentiableAt ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0) y :=
      ψ.property.1.1.differentiable (by simp) y
    change extDeriv (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0) y _ = _
    rw [extDeriv_apply hd, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero]
    rw [fderiv_continuousAlternatingMap_apply_const_apply hd]
    congr 1
  · intro m j ψ φ s hφ x v
    obtain ⟨ι, hιv⟩ : ∃ ι : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)), ∀ w : EuclideanSpace ℝ (Fin m),
        ι w = (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ w)) := by
      let L : (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
        { toFun := fun w => Fin.cons 0 w
          map_add' := by
            intro a b; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
          map_smul' := by
            intro c a; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp }
      exact ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap ∘L
        LinearMap.toContinuousLinearMap L ∘L
          (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap, fun w => rfl⟩
    have hslice : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin m) => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) ι x := by
      have heq : (fun x : EuclideanSpace ℝ (Fin m) => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) =
          fun x => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s 0) + ι x := by
        funext x
        rw [hιv]
        apply (EuclideanSpace.equiv (Fin (m + 1)) ℝ).injective
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
        funext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
      rw [heq]
      exact ι.hasFDerivAt.const_add _
    have hd : DifferentiableAt ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
        ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) :=
      ψ.property.1.1.differentiable (by simp) _
    have hdφ : DifferentiableAt ℝ (φ : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x :=
      φ.property.1.1.differentiable (by simp) x
    have hchain : ∀ w : Fin j → EuclideanSpace ℝ (Fin m),
        fderiv ℝ (fun x' => (φ : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x' w) x =
          (fderiv ℝ (fun z => (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) z
            (Fin.cons (EuclideanSpace.single 0 1) fun i => ι (w i)))
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))).comp ι := by
      intro w
      have hfun : (fun x' => (φ : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x' w) =
          (fun z => (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) z
            (Fin.cons (EuclideanSpace.single 0 1) fun i => ι (w i))) ∘
          (fun x : EuclideanSpace ℝ (Fin m) => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) := by
        funext x'
        simp only [Function.comp_apply, hφ x' w, hιv]
      rw [hfun]
      exact ((hd.continuousAlternatingMap_apply_const _).hasFDerivAt.comp x hslice).fderiv
    change extDeriv (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) _ _ =
      _ - extDeriv (φ : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x v
    rw [extDeriv_apply hd, extDeriv_apply hdφ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
      Fin.tail_cons]
    rw [fderiv_continuousAlternatingMap_apply_const_apply hd, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [hchain, ContinuousLinearMap.comp_apply,
      fderiv_continuousAlternatingMap_apply_const_apply hd,
      fderiv_continuousAlternatingMap_apply_const_apply hd]
    have hrm : Fin.removeNth l.succ (Fin.cons (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))
        (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) :
            Fin (j + 1 + 1) → EuclideanSpace ℝ (Fin (m + 1))) =
        (Fin.cons (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1))) (fun i => ι (Fin.removeNth l v i)) :
          Fin (j + 1) → EuclideanSpace ℝ (Fin (m + 1))) := by
      change (Fin.cons (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (m + 1)))
        (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) :
            Fin (j + 1 + 1) → EuclideanSpace ℝ (Fin (m + 1))) ∘ (l.succ).succAbove = _
      rw [Fin.cons_comp_succ_succAbove]
      congr 1
      funext i
      simp only [Fin.removeNth, hιv]
    rw [hrm, Fin.cons_succ, hιv, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
private theorem horizontal_ftc :
    ∀ (m q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q)
      (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) q) (Ψ Ψ' : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q),
      X.mass < ∞ →
      (∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (Ψ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
        (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
          (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
      (∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (Ψ' s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
        fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
          ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
          (EuclideanSpace.single 0 1)
          (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
      Continuous (fun s => X (Ψ' s)) ∧ (∀ s : ℝ, HasDerivAt (fun t => X (Ψ t)) (X (Ψ' s)) s) ∧
        ∫ s in (0 : ℝ)..1, X (Ψ' s) = X (Ψ 1) - X (Ψ 0) := by
  have hMB := abs_apply_le_of_massOn_le
  have hSN := slice_covectorNorm_le
  have hC := slice_continuity
  intro m q X ψ Ψ Ψ' hX hΨ hΨ'
  have hB0 : 0 ≤ X.mass.toReal := ENNReal.toReal_nonneg
  have hmb : X.massOn univ ≤ ENNReal.ofReal X.mass.toReal := by
    rw [ENNReal.ofReal_toReal hX.ne]
    exact le_rfl
  have hC2 := hSN.2.1 m q
  have hC3 := hSN.2.2 (m + 1) q
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt ((((m + 1 : ℕ)) : ℝ) ^ q) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ Real.sqrt_nonneg _
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : EuclideanSpace ℝ (Fin (m + 1)), e₀ = EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'eq⟩ : ∃ ψ' : EuclideanSpace ℝ (Fin (m + 1)) → Covector (EuclideanSpace ℝ (Fin (m + 1))) q,
      ψ' = fun y => fderiv ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) y e₀ := ⟨_, rfl⟩
  have hψd : Differentiable ℝ (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) :=
    ψ.property.1.1.differentiable (by simp)
  have hψ'c : Continuous ψ' := by
    rw [hψ'eq]
    exact (ψ.property.1.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ's : HasCompactSupport ψ' := by
    rw [hψ'eq]
    exact (ψ.property.1.2.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] Covector (EuclideanSpace ℝ (Fin (m + 1))) q => L e₀) rfl
  have hΨ'2 : ∀ (s : ℝ) (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (Ψ' s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
      ψ' ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
        (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) := by
    intro s x v
    rw [hΨ' s x v, hψ'eq, he₀]
  have hcont := (hC.2 m q X hX ψ' Ψ' hψ'c hψ's hΨ'2).1
  have hpath : ∀ (s τ : ℝ) (x : EuclideanSpace ℝ (Fin m)),
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons (s + τ) (EuclideanSpace.equiv (Fin m) ℝ x)) =
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)) +
        τ • e₀ := by
    intro s τ x
    rw [he₀]
    apply (EuclideanSpace.equiv (Fin (m + 1)) ℝ).injective
    simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t => X (Ψ t)) (X (Ψ' s)) s := by
    intro s
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have huc := hψ's.uniformContinuous_of_continuous hψ'c
    obtain ⟨ε', hε', hε'ε⟩ : ∃ ε' > 0, X.mass.toReal * c * ε' ≤ ε := by
      refine ⟨ε / (X.mass.toReal * c + 1), by positivity, ?_⟩
      have hpos : 0 < X.mass.toReal * c + 1 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith [mul_nonneg hB0 hc0]
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp huc ε' hε'
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    obtain ⟨Θ, hΘdef⟩ : ∃ Θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q, Θ = Ψ (s + h) - Ψ s - h • Ψ' s :=
      ⟨_, rfl⟩
    have hΘx : ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (Θ : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
        (Ψ (s + h) : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v - (Ψ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v -
          h * (Ψ' s : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v := by
      intro x v
      rw [hΘdef]
      rfl
    have hΘ : ∀ x, euclideanCovectorNorm ((Θ : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x) ≤ c * (ε' * |h|) := by
      intro x
      obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ (Fin (m + 1)),
          y = (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)) :=
        ⟨_, rfl⟩
      obtain ⟨f, hfdef⟩ : ∃ f : ℝ → Covector (EuclideanSpace ℝ (Fin (m + 1))) q,
          f = fun τ => (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) (y + τ • e₀) - τ • ψ' y := ⟨_, rfl⟩
      have hf : ∀ τ ∈ Set.uIcc (0 : ℝ) h,
          HasDerivWithinAt f (ψ' (y + τ • e₀) - ψ' y) (Set.uIcc (0 : ℝ) h) τ := by
        intro τ _
        have h1 : HasDerivAt (fun τ : ℝ => y + τ • e₀) e₀ τ := by
          simpa using ((hasDerivAt_id τ).smul_const e₀).const_add y
        have h2 : HasDerivAt (fun τ : ℝ => (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) (y + τ • e₀))
            (ψ' (y + τ • e₀)) τ := by
          rw [hψ'eq]
          exact (hψd _).hasFDerivAt.comp_hasDerivAt τ h1
        have h3 : HasDerivAt (fun τ : ℝ => τ • ψ' y) (ψ' y) τ := by
          simpa using (hasDerivAt_id τ).smul_const (ψ' y)
        rw [hfdef]
        exact (h2.sub h3).hasDerivWithinAt
      have hbound : ∀ τ ∈ Set.uIcc (0 : ℝ) h, ‖ψ' (y + τ • e₀) - ψ' y‖ ≤ ε' := by
        intro τ hτ
        rw [← dist_eq_norm]
        apply le_of_lt
        apply hδ'
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, PiLp.norm_single, norm_one, mul_one,
          Real.norm_eq_abs]
        have : |τ| ≤ |h| := by
          rcases le_total 0 h with h0 | h0
          · rw [Set.uIcc_of_le h0] at hτ
            rw [abs_of_nonneg hτ.1, abs_of_nonneg h0]; exact hτ.2
          · rw [Set.uIcc_of_ge h0] at hτ
            rw [abs_of_nonpos hτ.2, abs_of_nonpos h0]; linarith [hτ.1]
        exact lt_of_le_of_lt this hh
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbound (convex_uIcc 0 h)
        Set.left_mem_uIcc Set.right_mem_uIcc
      rw [sub_zero, Real.norm_eq_abs] at hmv
      have hγ : ∀ v : Fin q → EuclideanSpace ℝ (Fin m), (f h - f 0) (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
          (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) = (Θ : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v := by
        intro v
        rw [hΘx, hΨ, hΨ, hΨ'2, hfdef, hpath, ← hy]
        simp only [zero_smul, add_zero, ContinuousAlternatingMap.sub_apply,
          ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
        ring
      have h4 := hC2 (f h - f 0) ((Θ : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x) (fun v => (hγ v).symm)
      refine h4.trans ((hC3 _).trans ?_)
      rw [← hc]
      exact mul_le_mul_of_nonneg_left hmv hc0
    have h5 := hMB m q univ univ X Θ X.mass.toReal (c * (ε' * |h|)) hB0 hmb (subset_univ _) hΘ
    have hlin : X Θ = X (Ψ (s + h)) - X (Ψ s) - h • X (Ψ' s) := by
      rw [hΘdef]
      have e1 := map_sub X.toAlgebraicCurrent (Ψ (s + h) - Ψ s) (h • Ψ' s)
      have e2 := map_sub X.toAlgebraicCurrent (Ψ (s + h)) (Ψ s)
      have e3 := map_smul X.toAlgebraicCurrent h (Ψ' s)
      exact e1.trans (by rw [e2, e3])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hlin]
    calc |X Θ| ≤ X.mass.toReal * (c * (ε' * |h|)) := h5
      _ = (X.mass.toReal * c * ε') * |h| := by ring
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hε'ε (abs_nonneg h)
  refine ⟨hcont, hderiv, ?_⟩
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s) (hcont.intervalIntegrable 0 1)
private theorem covectorNorm_contract_le :
    ∀ (p k : ℕ) (γ : Covector (EuclideanSpace ℝ (Fin p)) (k + 1)) (w : EuclideanSpace ℝ (Fin p)) (δ : Covector (EuclideanSpace ℝ (Fin p)) k),
      (∀ u : Fin k → EuclideanSpace ℝ (Fin p), δ u = γ (Fin.cons w u)) →
        euclideanCovectorNorm δ ≤ Real.sqrt ((k : ℝ) + 1) * ‖w‖ * euclideanCovectorNorm γ := by
  intro p k γ w δ hδ
  set e := EuclideanSpace.basisFun (Fin p) ℝ with he
  have hexp : ∀ J : Fin k → Fin p, δ (fun i => e (J i)) =
      ∑ b : Fin p, w b * γ (fun i => e ((Fin.cons b J : Fin (k + 1) → Fin p) i)) := by
    intro J
    have hw : ∑ b : Fin p, w b • e b = w := by
      simpa only [he, EuclideanSpace.basisFun_repr] using e.sum_repr w
    have hc : δ (fun i => e (J i)) = γ.curryLeft w (fun i => e (J i)) := hδ _
    rw [hc]
    conv_lhs => rw [← hw]
    rw [map_sum, ContinuousAlternatingMap.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      ContinuousAlternatingMap.curryLeft_apply_apply]
    congr 2
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp only [Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  have hcs : ∀ J : Fin k → Fin p, δ (fun i => e (J i)) ^ 2 ≤
      ‖w‖ ^ 2 * ∑ b : Fin p, γ (fun i => e ((Fin.cons b J : Fin (k + 1) → Fin p) i)) ^ 2 := by
    intro J
    rw [hexp J, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hre : ∑ J : Fin k → Fin p, ∑ b : Fin p,
      γ (fun i => e ((Fin.cons b J : Fin (k + 1) → Fin p) i)) ^ 2 =
        ∑ I : Fin (k + 1) → Fin p, γ (fun i => e (I i)) ^ 2 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← (Fin.consEquiv fun _ => Fin p).sum_comp]
    rfl
  have hsum : (k.factorial : ℝ) * euclideanCovectorNorm δ ^ 2 ≤
      ‖w‖ ^ 2 * (((k + 1).factorial : ℝ) * euclideanCovectorNorm γ ^ 2) := by
    rw [← sum_sq_tuples_eq_factorial_mul_norm p k δ,
      ← sum_sq_tuples_eq_factorial_mul_norm p (k + 1) γ, ← hre, Finset.mul_sum]
    exact Finset.sum_le_sum fun J _ => hcs J
  have hsq : euclideanCovectorNorm δ ^ 2 ≤
      ((k : ℝ) + 1) * ‖w‖ ^ 2 * euclideanCovectorNorm γ ^ 2 := by
    have hpos : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    refine le_of_mul_le_mul_left ?_ hpos
    calc (k.factorial : ℝ) * euclideanCovectorNorm δ ^ 2
        ≤ ‖w‖ ^ 2 * (((k + 1).factorial : ℝ) * euclideanCovectorNorm γ ^ 2) := hsum
      _ = (k.factorial : ℝ) * (((k : ℝ) + 1) * ‖w‖ ^ 2 * euclideanCovectorNorm γ ^ 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        ring
  have hnn : 0 ≤ Real.sqrt ((k : ℝ) + 1) * ‖w‖ * euclideanCovectorNorm γ :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg w)) (euclideanCovectorNorm_nonneg γ)
  refine (pow_le_pow_iff_left₀ (euclideanCovectorNorm_nonneg δ) hnn two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq
private theorem covectorNorm_interior_le : ∀ (m m' k : ℕ) (γ : Covector (EuclideanSpace ℝ (Fin m')) (k + 1)) (w : EuclideanSpace ℝ (Fin m')) (T : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m')) (a : ℝ) (β : Covector (EuclideanSpace ℝ (Fin m)) k), (∀ v : Fin k → EuclideanSpace ℝ (Fin m), β v = a * γ (Fin.cons w (fun i => T (v i)))) → euclideanCovectorNorm β ≤ |a| * Real.sqrt ((k : ℝ) + 1) * ‖w‖ * ‖T‖ ^ k * euclideanCovectorNorm γ := by
  intro m m' k γ w T a β hβ
  have hδ := covectorNorm_contract_le m' k γ w (γ.curryLeft w)
    fun u => ContinuousAlternatingMap.curryLeft_apply_apply γ w u
  have hβδ : β = a • (γ.curryLeft w).compContinuousLinearMap T :=
    ContinuousAlternatingMap.ext fun v => hβ v
  rw [hβδ, euclideanCovectorNorm_smul]
  calc |a| * euclideanCovectorNorm ((γ.curryLeft w).compContinuousLinearMap T)
      ≤ |a| * (‖T‖ ^ k * euclideanCovectorNorm (γ.curryLeft w)) :=
        mul_le_mul_of_nonneg_left
          (euclideanCovectorNorm_pullback_le m m' k T (γ.curryLeft w))
          (abs_nonneg a)
    _ ≤ |a| * (‖T‖ ^ k * (Real.sqrt ((k : ℝ) + 1) * ‖w‖ * euclideanCovectorNorm γ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hδ (pow_nonneg (norm_nonneg T) k)) (abs_nonneg a)
    _ = |a| * Real.sqrt ((k : ℝ) + 1) * ‖w‖ * ‖T‖ ^ k * euclideanCovectorNorm γ := by ring
private theorem affine_estimate :
    ∀ (m m' k : ℕ), ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k)
      (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
      (O : Set (EuclideanSpace ℝ (Fin m))) (s L B : ℝ), 0 ≤ s → 0 ≤ L → 0 ≤ B → X.mass ≤ ENNReal.ofReal B →
      (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
        (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ →
      IsOpen O → X.support ⊆ O → (∀ x ∈ O, dist (F₁ x) (F₀ x) ≤ s) →
      (∀ x ∈ O, ‖fderiv ℝ F₀ x‖ ≤ L) → (∀ x ∈ O, ‖fderiv ℝ F₁ x‖ ≤ L) →
      (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ X.support)) →
      ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (k + 1)) (C : ℝ)
        (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)),
        (∀ y, euclideanCovectorNorm ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) y) ≤ C) →
        (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧
          {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
            (EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧
          ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) x =
            ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1))
              ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
                  (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) +
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) •
                  (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm
                      (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) -
                    F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
                      (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)))))
                x)).compContinuousLinearMap
              (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
                  (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) +
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) •
                  (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm
                      (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) -
                    F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
                      (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)) →
        |Z η'| ≤ c * s * L ^ k * B * C := by
  intro m m' k
  refine ⟨Real.sqrt ((k : ℝ) + 1), Real.sqrt_nonneg _, ?_⟩
  intro X Z F₀ F₁ O s L B hs hL hB hXB hZ hF₀ hF₁ hO hXO hdist hDF₀ hDF₁ hprop ψ C η' hψC hη'
  obtain ⟨N', hN', hAN', hη'N'⟩ := hη'
  have hXcl : IsClosed X.support := isClosed_univ.sdiff X.isOpen_zeroRegion
  obtain ⟨hG, hGd⟩ :=
    affine_homotopy_contDiff_fderiv m m' F₀ F₁ hF₀ hF₁
  have hGprop := affine_homotopy_isCompact_preimage_cyl m m' F₀ F₁
    X.support s hF₀.continuous hF₁.continuous hXcl (fun x hx => hdist x (hXO hx)) hprop
  set G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m') := fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
    F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) +
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) •
        (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm
            (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) -
          F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm
            (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))
  have htail : Continuous (Fin.tail : (Fin (m + 1) → ℝ) → Fin m → ℝ) :=
    continuous_pi fun i => continuous_apply i.succ
  have htl : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      (EuclideanSpace.equiv (Fin m) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (htail.comp (EuclideanSpace.equiv (Fin (m + 1)) ℝ).continuous)
  have htl_cons : ∀ (s₀ : ℝ) (x : EuclideanSpace ℝ (Fin m)), (EuclideanSpace.equiv (Fin m) ℝ).symm
      (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
        (Fin.cons s₀ (EuclideanSpace.equiv (Fin m) ℝ x))))) = x := by
    intro s₀ x
    rw [ContinuousLinearEquiv.apply_symm_apply, Fin.tail_cons,
      ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨η, ζ, N, hN, hAN, hζ, hη, hηN, -⟩ :=
    exists_compatible_testForm (m + 1) m' (k + 1)
      ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => (EuclideanSpace.equiv (Fin m) ℝ).symm
        (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) ⁻¹' O) univ
      {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
        (EuclideanSpace.equiv (Fin m) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support}
      G (hO.preimage htl) (fun y hy => hXO hy.2) hG (fun K hK _ => hGprop K hK) ψ
  obtain ⟨η₁, hη₁⟩ : ∃ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1),
      (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) = η :=
    ⟨⟨η, η.2.1, subset_univ _⟩, rfl⟩
  have hZη : Z η' = Z η₁ :=
    apply_eq_of_eqOn_nhds_cyl m k X Z hZ η' η₁ (N' ∩ N) (hN'.inter hN)
      (subset_inter hAN' hAN) fun y hy => by rw [hη₁, hη'N' y hy.1, hηN y hy.2]
  obtain ⟨φ, -, hφ⟩ := exists_slice_testForm m k η₁
  have hZφ : Z η₁ = ∫ s₀ in (0 : ℝ)..1, X (φ s₀) := hZ η₁ φ fun s₀ _ x v => hφ s₀ x v
  have hC : 0 ≤ C := (euclideanCovectorNorm_nonneg _).trans (hψC 0)
  have hbound : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∀ x, euclideanCovectorNorm
      ((φ s₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x) ≤ Real.sqrt ((k : ℝ) + 1) * s * L ^ k * C := by
    intro s₀ hs₀ x
    have hφx := hφ s₀ x
    obtain ⟨hGe₀, hGι₀⟩ := hGd s₀ x
    have htl₀ := htl_cons s₀ x
    generalize (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
      (Fin.cons s₀ (EuclideanSpace.equiv (Fin m) ℝ x)) = y at hφx hGe₀ hGι₀ htl₀
    rw [hη₁] at hφx
    by_cases hx : x ∈ O
    · have hβ : ∀ v : Fin k → EuclideanSpace ℝ (Fin m), (φ s₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
          ζ y * (ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) (G y) (Fin.cons (F₁ x - F₀ x)
            fun i => ((1 - s₀) • fderiv ℝ F₀ x + s₀ • fderiv ℝ F₁ x) (v i)) := by
        intro v
        rw [hφx, hη y, ContinuousAlternatingMap.smul_apply,
          ContinuousAlternatingMap.compContinuousLinearMap_apply, smul_eq_mul, Fin.comp_cons,
          hGe₀]
        congr 3
        funext i
        exact hGι₀ (v i)
      have hT : ‖(1 - s₀) • fderiv ℝ F₀ x + s₀ • fderiv ℝ F₁ x‖ ≤ L := by
        calc _ ≤ ‖(1 - s₀) • fderiv ℝ F₀ x‖ + ‖s₀ • fderiv ℝ F₁ x‖ := norm_add_le _ _
          _ = (1 - s₀) * ‖fderiv ℝ F₀ x‖ + s₀ * ‖fderiv ℝ F₁ x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs₀.2),
              Real.norm_of_nonneg hs₀.1]
          _ ≤ (1 - s₀) * L + s₀ * L :=
            add_le_add (mul_le_mul_of_nonneg_left (hDF₀ x hx) (sub_nonneg.2 hs₀.2))
              (mul_le_mul_of_nonneg_left (hDF₁ x hx) hs₀.1)
          _ = L := by ring
      have hw : ‖F₁ x - F₀ x‖ ≤ s := by
        rw [← dist_eq_norm]
        exact hdist x hx
      have hζy : |ζ y| ≤ 1 := by
        rw [abs_of_nonneg (hζ y).1]
        exact (hζ y).2
      have hψy := euclideanCovectorNorm_nonneg ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) (G y))
      calc euclideanCovectorNorm ((φ s₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x)
          ≤ |ζ y| * Real.sqrt ((k : ℝ) + 1) * ‖F₁ x - F₀ x‖ *
              ‖(1 - s₀) • fderiv ℝ F₀ x + s₀ • fderiv ℝ F₁ x‖ ^ k *
              euclideanCovectorNorm ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) (G y)) :=
            covectorNorm_interior_le m m' k _ _ _ _ _ hβ
        _ ≤ 1 * Real.sqrt ((k : ℝ) + 1) * s * L ^ k * C := by
            gcongr
            exact hψC (G y)
        _ = Real.sqrt ((k : ℝ) + 1) * s * L ^ k * C := by ring
    · have hy : y ∉ tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) := by
        intro hy
        have hyO : (EuclideanSpace.equiv (Fin m) ℝ).symm
            (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ O := η.2.2 hy
        rw [htl₀] at hyO
        exact hx hyO
      have h0 : (φ s₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x = 0 := by
        ext v
        simp only [hφx, image_eq_zero_of_notMem_tsupport hy, ContinuousAlternatingMap.coe_zero,
          Pi.zero_apply]
      rw [h0, euclideanCovectorNorm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs) (pow_nonneg hL k)) hC
  have hint : ‖∫ s₀ in (0 : ℝ)..1, X (φ s₀)‖ ≤
      B * (Real.sqrt ((k : ℝ) + 1) * s * L ^ k * C) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s₀ hs₀ => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs₀
    rw [Real.norm_eq_abs]
    exact abs_apply_le_of_massOn_le m k univ univ X (φ s₀) B _ hB hXB
      (subset_univ _) (hbound s₀ (Ioc_subset_Icc_self hs₀))
  rw [hZη, hZφ, ← Real.norm_eq_abs]
  calc _ ≤ _ := hint
    _ = Real.sqrt ((k : ℝ) + 1) * s * L ^ k * B * C := by
      rw [sub_zero, abs_one, mul_one]
      ring
private theorem exists_interval_product :
    ∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), X.mass < ∞ →
      ∃ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1),
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
            (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
            (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
              (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          Z η = ∫ s in (0 : ℝ)..1, X (φ s)) ∧
        (∀ Z' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1),
          (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
              (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
              (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
                (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
                  ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                  (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
            Z' η = ∫ s in (0 : ℝ)..1, X (φ s)) → Z' = Z) ∧
        Z.mass ≤ X.mass ∧
        Z.support ⊆ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
          (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈
            X.support} := by
  have hSF := exists_slice_testForm
  have hVS := DifferentialGeometry.Analysis.GeometricMeasure.Currents.apply_eq_zero_of_disjoint_support
  have hCC := current_of_bound
  have hC := slice_continuity
  intro m k X hX
  choose φ hφc hφ using fun η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1) => hSF m k η
  have hB0 : 0 ≤ X.mass.toReal := ENNReal.toReal_nonneg
  have hcongr : ∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
      (ψ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
        (ψ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
          (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
            (Fin.cons (EuclideanSpace.single 0 1) fun i =>
              (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
      ∫ s in (0 : ℝ)..1, X (ψ s) = ∫ s in (0 : ℝ)..1, X (φ η s) := by
    intro η ψ hψ
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have : ψ s = φ η s := by
      apply Subtype.ext; funext x; ext v; rw [hψ s hs x v, hφ η s x v]
    simp only [this]
  have hint : ∀ η, IntervalIntegrable (fun s => X (φ η s)) MeasureTheory.volume 0 1 := by
    intro η
    exact ((hC.1 m k X hX η (φ η) (fun s _ x v => hφ η s x v)).1).intervalIntegrable_of_Icc
      zero_le_one
  let T₀ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun η => ∫ s in (0 : ℝ)..1, X (φ η s)
      map_add' := by
        intro η η'
        have h := hcongr (η + η') (fun s => φ η s + φ η' s) (by
          intro s _ x v
          change ((φ η s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) +
            (φ η' s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k)) x v = _
          rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, hφ η s x v, hφ η' s x v]
          rfl)
        rw [← h]
        have : (fun s => X (φ η s + φ η' s)) = fun s => X (φ η s) + X (φ η' s) := by
          funext s; exact map_add X.toAlgebraicCurrent _ _
        rw [this, intervalIntegral.integral_add (hint η) (hint η')]
      map_smul' := by
        intro c η
        have h := hcongr (c • η) (fun s => c • φ η s) (by
          intro s _ x v
          change (c • (φ η s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k)) x v = _
          rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, hφ η s x v]
          rfl)
        rw [← h]
        have : (fun s => X (c • φ η s)) = fun s => c * X (φ η s) := by
          funext s; exact map_smul X.toAlgebraicCurrent c _
        rw [this, intervalIntegral.integral_const_mul]
        rfl }
  have hT₀ : ∀ η, T₀ η = ∫ s in (0 : ℝ)..1, X (φ η s) := fun η => rfl
  have hbound : ∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (C : ℝ),
      (∀ y, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) y) ≤ C) →
      |T₀ η| ≤ X.mass.toReal * C := by
    intro η C hηC
    have hb := (hC.1 m k X hX η (φ η) (fun s _ x v => hφ η s x v)).2 C hηC
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (C := X.mass.toReal * C) (f := fun s => X (φ η s)) (by
        intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs]
        exact hb s ⟨hs.1.le, hs.2⟩)
    rw [hT₀]
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using this
  obtain ⟨Z, hZ, hZm⟩ := hCC (m + 1) (k + 1) univ T₀ X.mass.toReal hB0 hbound
  refine ⟨Z, ?_, ?_, ?_, ?_⟩
  · intro η ψ hψ
    rw [hZ η, hT₀, hcongr η ψ hψ]
  · intro Z' hZ'
    ext η
    rw [hZ' η (φ η) (fun s _ x v => hφ η s x v), hZ η, hT₀]
  · calc Z.mass ≤ ENNReal.ofReal X.mass.toReal := hZm
      _ = X.mass := ENNReal.ofReal_toReal hX.ne
  · intro y₀ hy₀
    by_contra hcyl
    have hsuppX : IsClosed X.support := by
      have : X.support = (X.zeroRegion)ᶜ := by
        ext y; simp [CurrentOn.support]
      rw [this]; exact X.isOpen_zeroRegion.isClosed_compl
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin (m + 1)) |
        EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
          (EuclideanSpace.equiv (Fin m) ℝ).symm
            (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} := by
      rw [Set.ofPred_and]
      apply IsClosed.inter
      · exact isClosed_Icc.preimage (by fun_prop)
      · exact hsuppX.preimage (by fun_prop)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl y₀ hcyl
    have hvan : Z.VanishesOn (ball y₀ ρ) := by
      intro η hη
      rw [hZ η, hT₀]
      have h0 : ∀ s ∈ Set.uIcc (0 : ℝ) 1, X (φ η s) = 0 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        apply hVS
        rw [Set.disjoint_left]
        intro x hx hxX
        have hsub : tsupport (φ η s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) ⊆
            (fun x : EuclideanSpace ℝ (Fin m) => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) ⁻¹'
              tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) := by
          apply closure_minimal _ ((isClosed_tsupport _).preimage (by fun_prop))
          intro x' hx'
          by_contra hn
          apply hx'
          ext v
          rw [hφ η s x' v, image_eq_zero_of_notMem_tsupport hn]
          rfl
        have h2 := hη (hsub hx)
        apply hball h2
        refine ⟨?_, ?_⟩
        · simp only [ContinuousLinearEquiv.apply_symm_apply, Fin.cons_zero]
          exact hs
        · simp only [ContinuousLinearEquiv.apply_symm_apply, Fin.tail_cons,
            ContinuousLinearEquiv.symm_apply_apply]
          exact hxX
      rw [intervalIntegral.integral_congr h0]
      simp
    have hW : ball y₀ ρ ⊆ Z.zeroRegion := by
      intro y hy
      refine Set.mem_sUnion.mpr ⟨ball y₀ ρ, ⟨⟨isOpen_ball, ?_, subset_univ _⟩, hvan⟩, hy⟩
      exact (isCompact_closedBall y₀ ρ).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    exact hy₀.2 (hW (mem_ball_self hρ))
private theorem interval_product_boundary :
    (∀ (m : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0)
        (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)), X.mass < ∞ →
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1))
            (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0),
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
              (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
                (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1))
                  ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                  (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
            Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
        ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) 0)
          (ψ₀ ψ₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0),
          (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
            (ψ₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
              (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0)
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))
                (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
            (ψ₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
              (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0)
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))
                (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          Z.boundary ψ = X ψ₁ - X ψ₀) ∧
    (∀ (m j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1))
        (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)), X.mass < ∞ →
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ((j + 1) + 1))
            (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)),
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
              (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
                (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) ((j + 1) + 1))
                  ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                  (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
            Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
        ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1))
          (ψ₀ ψ₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1))
          (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j),
          (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
            (ψ₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
              (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))
                (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
            (ψ₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
              (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))
                (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin j → EuclideanSpace ℝ (Fin m)),
            (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x v =
              (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          Z.boundary ψ = X ψ₁ - X ψ₀ - ∫ s in (0 : ℝ)..1, X.boundary (φ s)) ∧
    (∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k)
        (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)), X.mass < ∞ →
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
            (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
              (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
                (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
                  ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                  (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
            Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
        ((∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 →
            HEq Y X → Y.boundary.mass < ∞) →
          Z.boundary.mass < ∞)) := by
  have hSF := exists_slice_testForm
  have hHS := horizontal_slices
  have hC := slice_continuity
  have hD := slice_extDeriv
  have hF := horizontal_ftc
  have key : ∀ {A B C : Prop}, A → B → (A → B → C) → A ∧ B ∧ C :=
    fun a b h => ⟨a, b, h a b⟩
  refine key ?_ ?_ ?_
  · intro m X Z hX hZ ψ ψ₀ ψ₁ h₀ h₁
    obtain ⟨Ψ, Ψ', hΨ, hΨ'⟩ := hHS m 0 ψ
    have hftc := hF m 0 X ψ Ψ Ψ' hX hΨ hΨ'
    have hslice : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
        (Ψ' s : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
          ((extDerivTestOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) 0 ψ :
              TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1))
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
            (Fin.cons (EuclideanSpace.single 0 1) fun i =>
              (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) := by
      intro s _ x v
      rw [hΨ' s x v, hD.1 m ψ _ v]
    have e0 : ψ₀ = Ψ 0 := by
      apply Subtype.ext; funext x; ext v; rw [h₀ x v, hΨ 0 x v]
    have e1 : ψ₁ = Ψ 1 := by
      apply Subtype.ext; funext x; ext v; rw [h₁ x v, hΨ 1 x v]
    rw [CurrentOn.boundary_apply, hZ _ Ψ' hslice, hftc.2.2, e0, e1]
  · intro m j X Z hX hZ ψ ψ₀ ψ₁ φ h₀ h₁ hφ
    obtain ⟨Ψ, Ψ', hΨ, hΨ'⟩ := hHS m (j + 1) ψ
    have hftc := hF m (j + 1) X ψ Ψ Ψ' hX hΨ hΨ'
    let F : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1) :=
      fun s => Ψ' s - extDerivTestOn univ j (φ s)
    have hslice : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
        (F s : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
          ((extDerivTestOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1) ψ :
              TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) :
            EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1 + 1))
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
            (Fin.cons (EuclideanSpace.single 0 1) fun i =>
              (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i)))) := by
      intro s hs x v
      rw [hD.2 m j ψ (φ s) s (fun x w => hφ s hs x w) x v, ← hΨ' s x v]
      rfl
    have hXF : ∀ s, X (F s) = X (Ψ' s) - X.boundary (φ s) := fun s =>
      map_sub X.toAlgebraicCurrent (Ψ' s) (extDerivTestOn univ j (φ s))
    have hcont := (hC.1 m (j + 1) X hX _ F hslice).1
    have hI₁ : IntervalIntegrable (fun s => X (Ψ' s)) volume 0 1 :=
      hftc.1.intervalIntegrable 0 1
    have hI₂ : IntervalIntegrable (fun s => X.boundary (φ s)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
      refine (hftc.1.continuousOn.sub hcont).congr fun s _ => ?_
      simp only [Pi.sub_apply, hXF s]
      ring
    have e0 : ψ₀ = Ψ 0 := by
      apply Subtype.ext; funext x; ext v; rw [h₀ x v, hΨ 0 x v]
    have e1 : ψ₁ = Ψ 1 := by
      apply Subtype.ext; funext x; ext v; rw [h₁ x v, hΨ 1 x v]
    rw [CurrentOn.boundary_apply, hZ _ F hslice]
    simp only [hXF]
    rw [intervalIntegral.integral_sub hI₁ hI₂, hftc.2.2, e0, e1]
  · intro hII hIII m k X Z hX hZ hN
    have hmass : ∀ A : ℝ, (∀ ψ ∈ massAdmissibleOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) k univ,
        Z.boundary ψ ≤ A) → Z.boundary.mass < ∞ := by
      intro A hA
      have hle : Z.boundary.mass ≤ ENNReal.ofReal A := by
        apply sSup_le
        rintro _ ⟨ψ, hψ, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hA ψ hψ)
      exact hle.trans_lt ENNReal.ofReal_lt_top
    cases k with
    | zero =>
      refine hmass (2 * X.mass.toReal) fun ψ hψ => ?_
      obtain ⟨Ψ, Ψ', hΨ, -⟩ := hHS m 0 ψ
      have hb := hII m X Z hX hZ ψ (Ψ 0) (Ψ 1) (hΨ 0) (hΨ 1)
      have hB := (hC.2 m 0 X hX (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0) Ψ
        ψ.2.1.1.continuous ψ.2.1.2 hΨ).2 1 hψ.2
      have h0 := abs_le.mp (hB 0)
      have h1 := abs_le.mp (hB 1)
      rw [hb]
      linarith [h0.1, h1.2]
    | succ j =>
      have hXb : X.boundary.mass < ∞ := hN j X rfl HEq.rfl
      refine hmass (2 * X.mass.toReal + X.boundary.mass.toReal) fun ψ hψ => ?_
      obtain ⟨Ψ, Ψ', hΨ, -⟩ := hHS m (j + 1) ψ
      obtain ⟨φ, -, hφ⟩ := hSF m j ψ
      have hb := hIII m j X Z hX hZ ψ (Ψ 0) (Ψ 1) φ (hΨ 0) (hΨ 1) fun s _ => hφ s
      have hB := (hC.2 m (j + 1) X hX (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) Ψ
        ψ.2.1.1.continuous ψ.2.1.2 hΨ).2 1 hψ.2
      have hB' := (hC.1 m j X.boundary hXb ψ φ fun s _ => hφ s).2 1 hψ.2
      have hI : ‖∫ s in (0 : ℝ)..1, X.boundary (φ s)‖ ≤
          X.boundary.mass.toReal * 1 * |1 - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
        rw [uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs]
        exact hB' s (Ioc_subset_Icc_self hs)
      rw [Real.norm_eq_abs, sub_zero, abs_one, mul_one, mul_one] at hI
      have h0 := abs_le.mp (hB 0)
      have h1 := abs_le.mp (hB 1)
      have h2 := abs_le.mp hI
      rw [hb]
      linarith [h0.1, h1.2, h2.1]
theorem interval_product :
    (∀ (m k : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), X.mass < ∞ →
      ∃ Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1),
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
            (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
            (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
              (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          Z η = ∫ s in (0 : ℝ)..1, X (φ s)) ∧
        (∀ Z' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1),
          (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
              (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
            (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
              (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
                (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
                  ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                  (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                      (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
            Z' η = ∫ s in (0 : ℝ)..1, X (φ s)) → Z' = Z) ∧
        Z.mass ≤ X.mass ∧
        Z.support ⊆ {y : EuclideanSpace ℝ (Fin (m + 1)) |
          EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
            (EuclideanSpace.equiv (Fin m) ℝ).symm
                (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ∧
        (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1))
            (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k),
          (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)),
            (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v =
              (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1))
                ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
                (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                  (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                    (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
          ContinuousOn (fun s => X (φ s)) (Icc (0 : ℝ) 1)) ∧
        ((∀ (j : ℕ) (Y : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), k = j + 1 →
            HEq Y X → Y.boundary.mass < ∞) →
          Z.boundary.mass < ∞)) ∧
    (∀ (m : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0)
        (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)), X.mass < ∞ →
      (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1))
          (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
      ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) 0)
        (ψ₀ ψ₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0),
        (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
          (ψ₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
            (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0)
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))
              (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)),
          (ψ₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v =
            (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) 0)
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))
              (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z.boundary ψ = X ψ₁ - X ψ₀) ∧
    (∀ (m j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1))
        (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)), X.mass < ∞ →
      (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ((j + 1) + 1))
          (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)),
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
            (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) ((j + 1) + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z η = ∫ s in (0 : ℝ)..1, X (φ s)) →
      ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1))
        (ψ₀ ψ₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1))
        (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j),
        (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
          (ψ₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
            (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))
              (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)),
          (ψ₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v =
            (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))
              (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin j → EuclideanSpace ℝ (Fin m)),
          (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x v =
            (ψ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1))
              ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
              (Fin.cons (EuclideanSpace.single 0 1) fun i =>
                (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
                  (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) →
        Z.boundary ψ = X ψ₁ - X ψ₀ - ∫ s in (0 : ℝ)..1, X.boundary (φ s)) := by
  refine ⟨?_, interval_product_boundary.1, interval_product_boundary.2.1⟩
  intro m k X hX
  obtain ⟨Z, hZ, huniq, hmass, hsupp⟩ := exists_interval_product m k X hX
  exact ⟨Z, hZ, huniq, hmass, hsupp,
    fun η φ hφ => (slice_continuity.1 m k X hX η φ hφ).1,
    interval_product_boundary.2.2 m k X Z hX hZ⟩
theorem smooth_homotopy_formula : (∀ (m m' : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin 0 → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) 0) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) 0) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (0 + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) 0) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (0 + 1)) x = ((extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) 0)) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → X η₁ - X η₀ = Z η') ∧ (∀ (m m' j : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) (Z' : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)) (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')), X.mass < ∞ → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) ((j + 1) + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin (j + 1) → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) ((j + 1) + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) j), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin j → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) j) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z' η = ∫ s in (0 : ℝ)..1, X.boundary (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (G ⁻¹' K ∩ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support})) → ∀ (ω : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (j + 1)) (η₀ η₁ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) (j + 1)) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1 + 1)) (θ' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (j + 1)), (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₀ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N, (η₁ : EuclideanForm (EuclideanSpace ℝ (Fin m)) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 1 (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1 + 1)) x = ((extDeriv (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1))) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (θ' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (j + 1)) x = ((ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) (j + 1)) (G x)).compContinuousLinearMap (fderiv ℝ G x)) → X η₁ - X η₀ = Z η' + Z' θ') ∧ (∀ (m m' k : ℕ), ∃ c : ℝ, 0 ≤ c ∧ ∀ (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) k) (Z : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (F₀ F₁ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) (O : Set (EuclideanSpace ℝ (Fin m))) (s L B : ℝ), 0 ≤ s → 0 ≤ L → 0 ≤ B → X.mass ≤ ENNReal.ofReal B → (∀ (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)) (φ : ℝ → TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) k), (∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin k → EuclideanSpace ℝ (Fin m)), (φ s : EuclideanForm (EuclideanSpace ℝ (Fin m)) k) x v = (η : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x))) (Fin.cons (EuclideanSpace.single 0 1) fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) → Z η = ∫ s in (0 : ℝ)..1, X (φ s)) → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₀ → ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁ → IsOpen O → X.support ⊆ O → (∀ x ∈ O, dist (F₁ x) (F₀ x) ≤ s) → (∀ x ∈ O, ‖fderiv ℝ F₀ x‖ ≤ L) → (∀ x ∈ O, ‖fderiv ℝ F₁ x‖ ≤ L) → (∀ K : Set (EuclideanSpace ℝ (Fin m')), IsCompact K → IsCompact (F₀ ⁻¹' K ∩ X.support)) → ∀ (ψ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m'))) (k + 1)) (C : ℝ) (η' : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) (k + 1)), (∀ y, euclideanCovectorNorm ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) y) ≤ C) → (∃ N : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen N ∧ {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧ (EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N ∧ ∀ x ∈ N, (η' : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) (k + 1)) x = ((ψ : EuclideanForm (EuclideanSpace ℝ (Fin m')) (k + 1)) ((fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)).compContinuousLinearMap (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (m + 1)) => F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) + (EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0) • (F₁ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))) - F₀ ((EuclideanSpace.equiv (Fin m) ℝ).symm (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y))))) x)) → |Z η'| ≤ c * s * L ^ k * B * C) := by
  have hcons : ∀ (m : ℕ) (s : ℝ), Continuous fun x : EuclideanSpace ℝ (Fin m) =>
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)) :=
    fun m s => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      (continuous_const.finCons (EuclideanSpace.equiv (Fin m) ℝ).continuous)
  have hcyl : ∀ (m q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q) (s : ℝ),
      s ∈ Icc (0 : ℝ) 1 → ∀ x ∈ X.support,
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)) ∈
          {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
            (EuclideanSpace.equiv (Fin m) ℝ).symm
              (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} := by
    intro m q X s hs x hx
    refine ⟨?_, ?_⟩
    · rw [ContinuousLinearEquiv.apply_symm_apply, Fin.cons_zero]
      exact hs
    · rw [ContinuousLinearEquiv.apply_symm_apply, Fin.tail_cons,
        ContinuousLinearEquiv.symm_apply_apply]
      exact hx
  have hend : ∀ (m m' q : ℕ) (X : CurrentOn (univ : Set (EuclideanSpace ℝ (Fin m))) q)
      (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m')) (ω : EuclideanForm (EuclideanSpace ℝ (Fin m')) q)
      (θ : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin (m + 1)))) q) (N : Set (EuclideanSpace ℝ (Fin (m + 1)))) (s : ℝ)
      (η : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G → IsOpen N → s ∈ Icc (0 : ℝ) 1 →
      {y : EuclideanSpace ℝ (Fin (m + 1)) | EuclideanSpace.equiv (Fin (m + 1)) ℝ y 0 ∈ Icc (0 : ℝ) 1 ∧
        (EuclideanSpace.equiv (Fin m) ℝ).symm
          (Fin.tail (EuclideanSpace.equiv (Fin (m + 1)) ℝ y)) ∈ X.support} ⊆ N →
      (∀ y ∈ N, (θ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q) y =
        (ω (G y)).compContinuousLinearMap (fderiv ℝ G y)) →
      (∃ N : Set (EuclideanSpace ℝ (Fin m)), IsOpen N ∧ X.support ⊆ N ∧ ∀ x ∈ N,
        (η : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x =
          (ω ((fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
            (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))) x)).compContinuousLinearMap
            (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin m) => G ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))) x)) →
      ∃ θs : TestFormOn (univ : Set (EuclideanSpace ℝ (Fin m))) q,
        (∀ (x : EuclideanSpace ℝ (Fin m)) (v : Fin q → EuclideanSpace ℝ (Fin m)), (θs : EuclideanForm (EuclideanSpace ℝ (Fin m)) q) x v =
          (θ : EuclideanForm (EuclideanSpace ℝ (Fin (m + 1))) q)
            ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons s (EuclideanSpace.equiv (Fin m) ℝ x)))
            (fun i => (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm
              (Fin.cons 0 (EuclideanSpace.equiv (Fin m) ℝ (v i))))) ∧
        X θs = X η := by
    rintro m m' q X G ω θ N s η hG hN hs hAN hθ ⟨N₀, hN₀, hXN₀, hη⟩
    obtain ⟨θs, hθs, hθsN⟩ := slice_compatible_testForm m m' q G ω θ N s hG hθ
    exact ⟨θs, hθs, apply_eq_of_eqOn_nhds_support m q univ X θs η _
      (hN₀.inter (hN.preimage (hcons m s)))
      (fun x hx => ⟨hXN₀ hx, hAN (hcyl m q X s hs x hx)⟩)
      fun x hx => (hθsN x hx.2).trans (hη x hx.1).symm⟩
  refine ⟨?_, ?_, affine_estimate⟩
  · rintro m m' X Z G hX hZ hG hprop ω η₀ η₁ η' h₀ h₁ ⟨N', hN', hAN', h'⟩
    obtain ⟨θ, _, N, hN, hAN, -, -, hθ, -⟩ :=
      exists_compatible_testForm (m + 1) m' 0 univ univ _ G isOpen_univ
        (subset_univ _) hG (fun K hK _ => hprop K hK) ω
    have hdθ := extDeriv_compatible (m + 1) m' 0 G ω θ N hG ω.property.1.1 hN hθ
    have hZθ : Z.boundary θ = Z η' := by
      rw [CurrentOn.boundary_apply]
      exact apply_eq_of_eqOn_nhds_cyl m 0 X Z hZ _ η' (N ∩ N') (hN.inter hN')
        (subset_inter hAN hAN') fun y hy => (hdθ y hy.1).trans (h' y hy.2).symm
    obtain ⟨θ₀, hθ₀, hX₀⟩ := hend m m' 0 X G ω θ N 0 η₀ hG hN
      (left_mem_Icc.2 zero_le_one) hAN hθ h₀
    obtain ⟨θ₁, hθ₁, hX₁⟩ := hend m m' 0 X G ω θ N 1 η₁ hG hN
      (right_mem_Icc.2 zero_le_one) hAN hθ h₁
    rw [← hX₀, ← hX₁, ← hZθ]
    exact (interval_product.2.1 m X Z hX hZ θ θ₀ θ₁ hθ₀ hθ₁).symm
  · rintro m m' j X Z Z' G hX hZ hZ' hG hprop ω η₀ η₁ η' θ' h₀ h₁ ⟨N', hN', hAN', h'⟩
      ⟨N'', hN'', hAN'', hθ'⟩
    obtain ⟨θ, _, N, hN, hAN, -, -, hθ, -⟩ :=
      exists_compatible_testForm (m + 1) m' (j + 1) univ univ _ G isOpen_univ
        (subset_univ _) hG (fun K hK _ => hprop K hK) ω
    have hdθ := extDeriv_compatible (m + 1) m' (j + 1) G ω θ N hG
      ω.property.1.1 hN hθ
    have hZθ : Z.boundary θ = Z η' := by
      rw [CurrentOn.boundary_apply]
      exact apply_eq_of_eqOn_nhds_cyl m (j + 1) X Z hZ _ η' (N ∩ N')
        (hN.inter hN') (subset_inter hAN hAN') fun y hy => (hdθ y hy.1).trans (h' y hy.2).symm
    obtain ⟨θ₀, hθ₀, hX₀⟩ := hend m m' (j + 1) X G ω θ N 0 η₀ hG hN
      (left_mem_Icc.2 zero_le_one) hAN hθ h₀
    obtain ⟨θ₁, hθ₁, hX₁⟩ := hend m m' (j + 1) X G ω θ N 1 η₁ hG hN
      (right_mem_Icc.2 zero_le_one) hAN hθ h₁
    obtain ⟨φ, -, hφ⟩ := exists_slice_testForm m j θ
    have hZ'θ : Z' θ = ∫ s in (0 : ℝ)..1, X.boundary (φ s) := hZ' θ φ fun s _ x v => hφ s x v
    have hspt : X.boundary.support ⊆ X.support := support_lemmas.1 m j univ X
    have hZ'θ' : Z' θ = Z' θ' :=
      apply_eq_of_eqOn_nhds_cyl m j X.boundary Z' hZ' θ θ' (N ∩ N'')
        (hN.inter hN'') (fun y hy => ⟨hAN ⟨hy.1, hspt hy.2⟩, hAN'' ⟨hy.1, hspt hy.2⟩⟩)
        fun y hy => (hθ y hy.1).trans (hθ' y hy.2).symm
    have hb := interval_product.2.2 m j X Z hX hZ θ θ₀ θ₁ φ hθ₀ hθ₁
      fun s _ x v => hφ s x v
    rw [← hX₀, ← hX₁, ← hZθ, ← hZ'θ', hZ'θ, hb, sub_add_cancel]

theorem support_boundary_subset :
    ∀ (P m : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))) (Z : CurrentOn U (m + 1)),
      Z.boundary.support ⊆ Z.support :=
  support_lemmas.1

theorem support_weak_limit_subset :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (K : Set (EuclideanSpace ℝ (Fin P)))
      (Zj : ℕ → CurrentOn U n) (Z : CurrentOn U n), IsClosed K →
      (∀ j, (Zj j).support ⊆ K) → WeaklyConvergesOn Zj Z → Z.support ⊆ K :=
  support_lemmas.2.1

theorem support_add_subset :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (Z₁ Z₂ Z : CurrentOn U n) (a b : ℝ),
      (∀ ω : TestFormOn U n, Z ω = a * Z₁ ω + b * Z₂ ω) →
      Z.support ⊆ Z₁.support ∪ Z₂.support :=
  support_lemmas.2.2

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

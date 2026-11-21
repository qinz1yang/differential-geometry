/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import DifferentialGeometry.Topology.Covering.CyclicSheetLabels
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchPreimage
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ClosedBranchCaseOneSource
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamTubePages

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [TopologicalSpace E] [T2Space E]

open Classical in
theorem exists_branch_sections_of_compact_source_sheets
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : hD.branchPreimage c = J)
    (a₀ : hD.branchPreimage c) {I : Type*}
    (A : I → Bool → Set (EuclideanSpace ℝ (Fin 2))) (W : I → Set E)
    (hAc : ∀ i b, IsCompact (A i b)) (hAdom : ∀ i b, A i b ⊆ D.domain)
    (hAi : ∀ i b, InjOn D (A i b)) (hAA : ∀ i, Disjoint (A i false) (A i true))
    (hpre : ∀ i, ∀ x ∈ D.domain, ι (D x) ∈ W i → x ∈ A i false ∪ A i true)
    (hcore : ∀ i b, ∀ y ∈ hD.singularSet.branchCarrier c,
      ι y ∈ W i → y ∈ D '' (A i b ∩ J)) :
    ∃ s : I → Bool → (hD.singularSet.branchComplex c).space → hD.branchPreimage c,
      (∀ i b, ContinuousOn (s i b)
        {y | ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i}) ∧
      (∀ i b (y : (hD.singularSet.branchComplex c).space),
      ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i →
        ((s i b y : hD.branchPreimage c) : EuclideanSpace ℝ (Fin 2)) ∈ A i b ∧
          hD.branchProjection c (s i b y) = y) ∧
      (∀ i (y : (hD.singularSet.branchComplex c).space),
      ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i →
        s i false y ≠ s i true y) ∧
      ∀ i (y : (hD.singularSet.branchComplex c).space),
        ι ((hD.singularSet.branchPieceIn c).map y) ∈ W i →
        ∀ x : hD.branchPreimage c, hD.branchProjection c x = y →
          x = s i false y ∨ x = s i true y := by
  let P := hD.singularSet.branchPieceIn c
  let f := ι ∘ D
  let F : (hD.singularSet.branchComplex c).space → E := fun y => ι (P.map y)
  have hFc : Continuous F := hιc.comp P.continuousOn.domRestrict
  have hfi : ∀ i b, InjOn f (A i b) := fun i b x hx y hy hxy => hAi i b hx hy (hι hxy)
  have hf : ∀ i b, ContinuousOn f (A i b) :=
    fun i b => hιc.comp_continuousOn (D.continuousOn.mono (hAdom i b))
  have hsurj : ∀ i b y, F y ∈ W i → F y ∈ f '' A i b := by
    intro i b y hy
    obtain ⟨x, hx, hxy⟩ := hcore i b (P.map y) (P.bijOn.mapsTo y.2) hy
    exact ⟨x, hx.1, congrArg ι hxy⟩
  have hinvmem : ∀ i b y, F y ∈ W i → Function.invFunOn f (A i b) (F y) ∈ hD.branchPreimage c := by
    intro i b y hy
    obtain ⟨x, hx, hxy⟩ := hcore i b (P.map y) (P.bijOn.mapsTo y.2) hy
    have hinv : Function.invFunOn f (A i b) (F y) = x := by
      have heq : f x = F y := congrArg ι hxy
      rw [← heq]
      exact (hfi i b).leftInvOn_invFunOn hx.1
    rw [hinv, hJ]
    exact hx.2
  let s : I → Bool → (hD.singularSet.branchComplex c).space → hD.branchPreimage c :=
    fun i b y => if hy : F y ∈ W i then
      ⟨Function.invFunOn f (A i b) (F y), hinvmem i b y hy⟩ else a₀
  have hsval : ∀ i b y, F y ∈ W i →
      (s i b y : EuclideanSpace ℝ (Fin 2)) = Function.invFunOn f (A i b) (F y) :=
    fun i b y hy => by simp only [s, dite_eq_left hy]
  have hsA : ∀ i b y, F y ∈ W i → (s i b y : EuclideanSpace ℝ (Fin 2)) ∈ A i b := by
    intro i b y hy
    rw [hsval i b y hy]
    exact Function.invFunOn_mem (hsurj i b y hy)
  have hsD : ∀ i b y, F y ∈ W i → D (s i b y : EuclideanSpace ℝ (Fin 2)) = P.map y := by
    intro i b y hy
    apply hι
    rw [hsval i b y hy]
    exact Function.invFunOn_eq (hsurj i b y hy)
  have hpD : ∀ x : hD.branchPreimage c,
      P.map (hD.branchProjection c x) = D (x : EuclideanSpace ℝ (Fin 2)) :=
    fun x => hD.branchPieceIn_map_branchCoordinate c x.2
  have hssec : ∀ i b y, F y ∈ W i → hD.branchProjection c (s i b y) = y := by
    intro i b y hy
    apply Subtype.ext
    exact P.bijOn.injOn (hD.branchProjection c (s i b y)).2 y.2
      ((hpD _).trans (hsD i b y hy))
  refine ⟨s, ?_, fun i b y hy => ⟨hsA i b y hy, hssec i b y hy⟩, ?_, ?_⟩
  · intro i b
    have hinvc : ContinuousOn (Function.invFunOn f (A i b)) (f '' A i b) :=
      continuousOn_invFunOn_of_isCompact_of_forall_eq (hAc i b) (hf i b) (Subset.refl _)
        (fun x hx y hy hxy _ => hfi i b hx hy hxy)
    have hvalc : ContinuousOn (fun y => (s i b y : EuclideanSpace ℝ (Fin 2)))
        {y | F y ∈ W i} :=
      (hinvc.comp hFc.continuousOn (fun y hy => hsurj i b y hy)).congr
        (fun y hy => hsval i b y hy)
    exact continuousOn_iff_continuous_domRestrict.mpr (hvalc.domRestrict.subtype_mk _)
  · intro i y hy heq
    exact disjoint_left.mp (hAA i) (hsA i false y hy)
      (congrArg Subtype.val heq ▸ hsA i true y hy)
  · intro i y hy x hxy
    have hDx : D (x : EuclideanSpace ℝ (Fin 2)) = P.map y := by
      rw [← hpD x, hxy]
    have hFx : f (x : EuclideanSpace ℝ (Fin 2)) = F y := congrArg ι hDx
    have hxW : ι (D x) ∈ W i := by
      change f (x : EuclideanSpace ℝ (Fin 2)) ∈ W i
      rw [hFx]
      exact hy
    rcases hpre i x x.2.1 hxW with hx | hx
    · exact Or.inl (Subtype.ext (hAi i false hx (hsA i false y hy)
        (hDx.trans (hsD i false y hy).symm)))
    · exact Or.inr (Subtype.ext (hAi i true hx (hsA i true y hy)
        (hDx.trans (hsD i true y hy).symm)))

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {D : SingularTwoCell M} {BdM B : Set M}
  {E : Type*} [TopologicalSpace E] [T2Space E]

open Classical in
theorem exists_source_sheet_labels_on_cyclic_cells
    (hD : NormalSingularCellData D BdM B) {c : hD.singularSet.Branch}
    {ι : M → E} (hιc : Continuous ι) (hι : Function.Injective ι)
    {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsPLSphere 1 J)
    (hpreJ : hD.branchPreimage c = J) (a₀ : hD.branchPreimage c)
    {m : ℕ} (H : ℕ → Set E) (A : ℕ → Bool → Set (EuclideanSpace ℝ (Fin 2)))
    (hH : ∀ k ≤ m, IsClosed (H k))
    (hcover : ι '' hD.singularSet.branchCarrier c ⊆ ⋃ k ≤ m, H k)
    (hAc : ∀ k b, IsCompact (A k b)) (hAdom : ∀ k b, A k b ⊆ D.domain)
    (hAi : ∀ k b, InjOn D (A k b)) (hAA : ∀ k, Disjoint (A k false) (A k true))
    (hpre : ∀ k, ∀ x ∈ D.domain, ι (D x) ∈ H k → x ∈ A k false ∪ A k true)
    (hcore : ∀ k b, ∀ y ∈ hD.singularSet.branchCarrier c,
      ι y ∈ H k → y ∈ D '' (A k b ∩ J))
    (y : ℕ → E) (hy : ∀ k < m, y k ∈ ι '' hD.singularSet.branchCarrier c)
    (hadj : ∀ k < m,
      (ι '' hD.singularSet.branchCarrier c) ∩ (H k ∩ H (k + 1)) = {y k})
    {z : E} (hz : z ∈ ι '' hD.singularSet.branchCarrier c)
    (hseam : (ι '' hD.singularSet.branchCarrier c) ∩ (H 0 ∩ H m) = {z})
    (hfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) → Disjoint (H j) (H k))
    (b₀ : Bool) :
    ∃ b : ℕ → Bool, b 0 = b₀ ∧
      (∀ k < m, ∀ u : Bool, ∃ a ∈ J,
        a ∈ A k (Bool.xor u (b k)) ∧ a ∈ A (k + 1) (Bool.xor u (b (k + 1))) ∧
          ι (D a) = y k) ∧
      ∀ u : Bool, ∃ a ∈ J,
        a ∈ A m (Bool.xor u (b m)) ∧ a ∈ A 0 (Bool.xor (!u) (b 0)) ∧ ι (D a) = z := by
  let P := hD.singularSet.branchPieceIn c
  let F : P.complex.space → E := fun x => ι (P.map x)
  have hFc : Continuous F := hιc.comp P.continuousOn.domRestrict
  have hFi : Function.Injective F := fun x y h =>
    Subtype.ext (P.bijOn.injOn x.2 y.2 (hι h))
  have hFG : ∀ x, F x ∈ ι '' hD.singularSet.branchCarrier c :=
    fun x => ⟨P.map x, P.bijOn.mapsTo x.2, rfl⟩
  have hsurj : ∀ x ∈ ι '' hD.singularSet.branchCarrier c, ∃ q, F q = x := by
    rintro x ⟨v, hv, rfl⟩
    obtain ⟨q, hq, hqv⟩ := P.bijOn.surjOn hv
    exact ⟨⟨q, hq⟩, congrArg ι hqv⟩
  obtain ⟨z', hz'⟩ := hsurj z hz
  have hqexist : ∀ k : ℕ, ∃ q : P.complex.space, k < m → F q = y k := by
    intro k
    by_cases hk : k < m
    · obtain ⟨q, hq⟩ := hsurj (y k) (hy k hk)
      exact ⟨q, fun _ => hq⟩
    · exact ⟨z', fun h => (hk h).elim⟩
  choose q hq using hqexist
  let Ck : ℕ → Set P.complex.space := fun k => F ⁻¹' H k
  obtain ⟨s, hsc, hss, hsne, hsfib⟩ :=
    hD.exists_branch_sections_of_compact_source_sheets hιc hι hpreJ a₀ A H hAc hAdom
      hAi hAA hpre hcore
  have hCcover : ⋃ k ≤ m, Ck k = univ := by
    ext x
    constructor
    · exact fun _ => mem_univ _
    · intro _
      obtain ⟨k, hk, hx⟩ := mem_iUnion₂.mp (hcover (hFG x))
      exact mem_iUnion₂.mpr ⟨k, hk, hx⟩
  have hqmem : ∀ k < m, q k ∈ Ck k ∩ Ck (k + 1) := by
    intro k hk
    have h := (hadj k hk).symm.subset (mem_singleton (y k))
    change F (q k) ∈ H k ∩ H (k + 1)
    rw [hq k hk]
    exact h.2
  have hcadj : ∀ k < m, Ck k ∩ Ck (k + 1) ⊆ {q k} := by
    intro k hk x hx
    apply hFi
    exact (hadj k hk).subset ⟨hFG x, hx⟩ |>.trans (hq k hk).symm
  have hcz : z' ∈ Ck 0 ∩ Ck m := by
    change F z' ∈ H 0 ∩ H m
    rw [hz']
    exact (hseam.symm.subset (mem_singleton z)).2
  have hcseam : Ck 0 ∩ Ck m ⊆ {z'} := by
    intro x hx
    apply hFi
    exact (hseam.subset ⟨hFG x, hx⟩).trans hz'.symm
  have hcfar : ∀ j k, j + 1 < k → k ≤ m → (j ≠ 0 ∨ k ≠ m) →
      Disjoint (Ck j) (Ck k) :=
    fun j k hjk hk hjm => disjoint_left.mpr fun x hxj hxk =>
      disjoint_left.mp (hfar j k hjk hk hjm) hxj hxk
  obtain ⟨b, hb0, hb, hbc⟩ := Covering.exists_cyclic_two_section_labels
    (hD.not_exists_rightInverse_branchProjection_of_isPLSphere_one c hJ hpreJ) Ck s
    (fun k hk => (hH k hk).preimage hFc) hCcover
    (fun k _ u => hsc k u) (fun k _ u x hx => (hss k u x hx).2)
    (fun k _ x hx => hsne k x hx) (fun k _ x hx => hsfib k x hx)
    q hqmem hcadj hcfar hcz hcseam b₀
  have hpD : ∀ x : hD.branchPreimage c, P.map (hD.branchProjection c x) = D x :=
    fun x => hD.branchPieceIn_map_branchCoordinate c x.2
  refine ⟨b, hb0, ?_, ?_⟩
  · intro k hk u
    let a := s k (Bool.xor u (b k)) (q k)
    have haJ : (a : EuclideanSpace ℝ (Fin 2)) ∈ J := hpreJ ▸ a.2
    have hae := hb k hk u (hqmem k hk)
    refine ⟨a, haJ, (hss k _ _ (hqmem k hk).1).1, ?_, ?_⟩
    · rw [show a = s (k + 1) (Bool.xor u (b (k + 1))) (q k) from hae]
      exact (hss (k + 1) _ _ (hqmem k hk).2).1
    · rw [← hpD a, (hss k _ _ (hqmem k hk).1).2]
      exact hq k hk
  · intro u
    let a := s m (Bool.xor u (b m)) z'
    have haJ : (a : EuclideanSpace ℝ (Fin 2)) ∈ J := hpreJ ▸ a.2
    refine ⟨a, haJ, (hss m _ _ hcz.2).1, ?_, ?_⟩
    · rw [show a = s 0 (Bool.xor (!u) (b 0)) z' from hbc u]
      exact (hss 0 _ _ hcz.1).1
    · rw [← hpD a, (hss m _ _ hcz.2).2]
      exact hz'

end DifferentialGeometry.Topology.PiecewiseLinear.NormalSingularCellData

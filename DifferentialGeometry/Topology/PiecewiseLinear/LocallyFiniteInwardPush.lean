/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushComposition
public import DifferentialGeometry.Topology.PiecewiseLinear.InwardPushStages
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePLTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush

@[expose] public section

section LocallyFiniteBoundaryExhaustion
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem isCombinatorialManifoldWithBoundary_bot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : ℕ) :
    IsCombinatorialManifoldWithBoundary m (⊥ : Geometry.SimplicialComplex ℝ E) := by
  cases m with
  | zero => exact fun _ hv => False.elim hv
  | succ k => exact fun _ hv => False.elim hv

section Empty

variable {n m : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [Nonempty X]

theorem isLocallyFinitePolyhedralManifoldWithBoundary_empty :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := n) m (∅ : Set X) := by
  refine (isPolyhedralManifoldWithBoundary_of_pieceIn
    (PLPieceIn.empty (n := n) (X := X) (EuclideanSpace ℝ (Fin 0))) ?_).isLocallyFinite
  exact isCombinatorialManifoldWithBoundary_bot m

theorem isLocallyFinitePolyhedralManifoldWithBoundary_sdiff_interior_of_isOpen {K : Set X}
    (hK : IsOpen K) :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := n) m (K \ interior K) := by
  rw [hK.interior_eq, Set.sdiff_self]
  exact isLocallyFinitePolyhedralManifoldWithBoundary_empty

end Empty

section Tower

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {U : Set X}

theorem LocallyFinitePieceTower.subset_interior_union_compl (T : LocallyFinitePieceTower n X U)
    (i : ℕ) : T.N i ⊆ interior (T.N (i + 1) ∪ Uᶜ) := by
  intro x hx
  obtain ⟨V, hV, hVN⟩ :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (T.subset_nhdsWithin i x hx)
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset hV fun y hy => ?_
  by_cases hyU : y ∈ U
  · exact Or.inl (hVN ⟨hy, hyU⟩)
  · exact Or.inr hyU

end Tower

section Frontier

variable {m : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

namespace IsPolyhedralManifoldWithBoundary

theorem isLocallyFinite_sdiff_interior {K : Set X}
    (hK : IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) :
    IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) m (K \ interior K) := by
  have hcl : IsClosed K := hK.isCompact.isClosed
  rw [← hcl.frontier_eq]
  exact hK.isPolyhedralManifold_frontier.isPolyhedralManifoldWithBoundary.isLocallyFinite

end IsPolyhedralManifoldWithBoundary

namespace IsLocallyFinitePolyhedralManifoldWithBoundary

omit [T2Space X] in
theorem exists_isOpen_inter_eq_of_isCompact {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) {C : Set X}
    (hC : IsCompact C) (hCK : C ⊆ K) :
    ∃ O : Set X, IsOpen O ∧ C ⊆ O ∧ ∃ P : Set X,
      IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P ∧ P ⊆ K ∧ O ∩ K = O ∩ P := by
  obtain ⟨T, hT⟩ := hK
  obtain ⟨j, hj⟩ := T.exists_core_of_isCompact hC hCK
  refine ⟨interior (T.N (j + 1) ∪ Kᶜ), isOpen_interior, ?_, T.N (j + 1),
    ⟨T.piece (j + 1), hT (j + 1)⟩, T.subset (j + 1), ?_⟩
  · intro x hx
    exact T.subset_interior_union_compl j (T.core_space_subset j (hj hx))
  · refine Subset.antisymm (fun y hy => ⟨hy.1, ?_⟩) fun y hy => ⟨hy.1, T.subset (j + 1) hy.2⟩
    rcases interior_subset hy.1 with h | h
    · exact h
    · exact absurd hy.2 h

theorem exists_isOpen_inter_sdiff_interior_eq_of_isCompact {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) {C : Set X}
    (hC : IsCompact C) (hCK : C ⊆ K) :
    ∃ O : Set X, IsOpen O ∧ C ⊆ O ∧ ∃ S : Set X, IsPolyhedralManifold (n := m + 1) m S ∧
      O ∩ (K \ interior K) = O ∩ S := by
  obtain ⟨O, hO, hCO, P, hP, -, hOP⟩ := hK.exists_isOpen_inter_eq_of_isCompact hC hCK
  refine ⟨O, hO, hCO, frontier P, hP.isPolyhedralManifold_frontier, ?_⟩
  have hint := inter_interior_eq_of_inter_eq hO hOP
  have hKP : ∀ y ∈ O, (y ∈ K ↔ y ∈ P) := fun y hy =>
    ⟨fun hyK => (hOP.subset ⟨hy, hyK⟩).2, fun hyP => (hOP.symm.subset ⟨hy, hyP⟩).2⟩
  have hIP : ∀ y ∈ O, (y ∈ interior K ↔ y ∈ interior P) := fun y hy =>
    ⟨fun hyK => (hint.subset ⟨hy, hyK⟩).2, fun hyP => (hint.symm.subset ⟨hy, hyP⟩).2⟩
  rw [hP.isCompact.isClosed.frontier_eq]
  ext y
  simp only [mem_inter_iff, Set.mem_sdiff]
  constructor
  · rintro ⟨hyO, hyK, hyni⟩
    exact ⟨hyO, (hKP y hyO).mp hyK, fun hyi => hyni ((hIP y hyO).mpr hyi)⟩
  · rintro ⟨hyO, hyP, hyni⟩
    exact ⟨hyO, (hKP y hyO).mpr hyP, fun hyi => hyni ((hIP y hyO).mp hyi)⟩

theorem exists_isCompact_exhaustion_sdiff_interior {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) :
    ∃ A : ℕ → Set X, Monotone A ∧ (∀ i, IsCompact (A i)) ∧ ⋃ i, A i = K \ interior K ∧
      (∀ i, ∀ x ∈ A i, A (i + 1) ∈ 𝓝[K \ interior K] x) ∧
        ∀ i, ∃ O : Set X, IsOpen O ∧ A i ⊆ O ∧ ∃ S : Set X,
          IsPolyhedralManifold (n := m + 1) m S ∧ A i ⊆ S ∧
            O ∩ (K \ interior K) = O ∩ S := by
  obtain ⟨T, -⟩ := id hK
  refine ⟨fun i => T.N i \ interior K, fun i j hij => Set.sdiff_subset_sdiff_left (T.monotone hij),
    fun i => (T.isCompact i).diff isOpen_interior, ?_, ?_, ?_⟩
  · ext y
    simp only [mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨i, hy, hyi⟩
      exact ⟨T.subset i hy, hyi⟩
    · rintro ⟨hy, hyi⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (T.iUnion_eq.symm ▸ hy)
      exact ⟨i, hi, hyi⟩
  · intro i x hx
    have h1 : T.N (i + 1) ∈ 𝓝[K \ interior K] x :=
      nhdsWithin_mono x Set.sdiff_subset (T.subset_nhdsWithin i x hx.1)
    refine Filter.mem_of_superset (Filter.inter_mem h1 self_mem_nhdsWithin) ?_
    rintro y ⟨hy, -, hyi⟩
    exact ⟨hy, hyi⟩
  · intro i
    obtain ⟨O, hO, hAO, S, hS, hOS⟩ :=
      hK.exists_isOpen_inter_sdiff_interior_eq_of_isCompact
        ((T.isCompact i).diff isOpen_interior) fun y hy => T.subset i hy.1
    exact ⟨O, hO, hAO, S, hS, fun y hy => (hOS.subset ⟨hAO hy, T.subset i hy.1, hy.2⟩).2, hOS⟩

end IsLocallyFinitePolyhedralManifoldWithBoundary

end Frontier

section Witness

theorem exists_isLocallyFinitePolyhedralManifoldWithBoundary_boundary_nonempty :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K ∧
        (K \ interior K).Nonempty ∧
          IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 2 (K \ interior K) := by
  obtain ⟨K, hK, hfr⟩ := exists_isPolyhedralManifoldWithBoundary_frontier_nonempty
  have hcl : IsClosed K := hK.isCompact.isClosed
  refine ⟨K, hK.isLocallyFinite, ?_, hK.isLocallyFinite_sdiff_interior (m := 2)⟩
  rw [← hcl.frontier_eq]
  exact hfr

end Witness

end DifferentialGeometry.Topology.PiecewiseLinear
end LocallyFiniteBoundaryExhaustion

section StageInwardPushFrame
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section LocalModel

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isOpen_inter_eq_frontier_of_isCompact
    {K : Set X} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K)
    {A C : Set X} (hA : IsCompact A) (hC : IsCompact C) (hAK : A ⊆ K \ interior K)
    (hCK : C ⊆ interior K) :
    ∃ O : Set X, IsOpen O ∧ A ⊆ O ∧ C ⊆ O ∧ ∃ P : Set X,
      IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P ∧ P ⊆ K ∧ O ∩ K = O ∩ P ∧
        A ⊆ frontier P ∧ C ⊆ interior P ∧ frontier P ∩ O ⊆ K \ interior K := by
  obtain ⟨O, hO, hACO, P, hP, hPK, hOP⟩ :=
    hK.exists_isOpen_inter_eq_of_isCompact (hA.union hC)
      (union_subset (hAK.trans Set.sdiff_subset) (hCK.trans interior_subset))
  have hAO : A ⊆ O := subset_union_left.trans hACO
  have hCO : C ⊆ O := subset_union_right.trans hACO
  have hint : O ∩ interior K = O ∩ interior P :=
    inter_interior_eq_of_inter_eq hO hOP
  have hPcl : IsClosed P := hP.isCompact.isClosed
  refine ⟨O, hO, hAO, hCO, P, hP, hPK, hOP, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have hxP : x ∈ P := (hOP.subset ⟨hAO hx, (hAK hx).1⟩).2
    rw [hPcl.frontier_eq]
    exact ⟨hxP, fun hxi => (hAK hx).2 (hint.symm.subset ⟨hAO hx, hxi⟩).2⟩
  · exact (hint.subset ⟨hCO hx, hCK hx⟩).2
  · rw [hPcl.frontier_eq] at hx
    refine ⟨(hOP.symm.subset ⟨hx.2, hx.1.1⟩).2, fun hxi => hx.1.2 ?_⟩
    exact (hint.subset ⟨hx.2, hxi⟩).2

omit [T2Space X] in
theorem isPLOn_of_isPLOn_local_of_eqOn_id {K P O S : Set X} {f : X → X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) (hO : IsOpen O)
    (hOP : O ∩ K = O ∩ P) (hS : IsClosed S) (hSO : S ⊆ O)
    (hf : IsPLOn (m + 1) (m + 1) f P) (hid : EqOn f id (K \ S)) :
    IsPLOn (m + 1) (m + 1) f K := by
  refine isPLOn_of_forall_exists_isOpen_inter_eq fun x hx => ?_
  by_cases hxO : x ∈ O
  · exact ⟨O, hO, hxO, P, hOP, hf x (hOP.subset ⟨hxO, hx⟩).2⟩
  · refine ⟨univ, isOpen_univ, mem_univ x, K, rfl, ?_⟩
    have hxS : x ∉ S := fun hmem => hxO (hSO hmem)
    refine piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
      (hK.isPLOn_id x hx) ?_ hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hS.isOpen_compl.mem_nhds hxS)] with z hz hzS
    exact hid ⟨hz, hzS⟩

end LocalModel

section Transport

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPiece.isPLOn_transport {Y : Set X} (T : PLPiece n X Y)
    {F : EuclideanSpace ℝ (Fin T.ambientDim) → EuclideanSpace ℝ (Fin T.ambientDim)}
    (hF : IsPiecewiseAffineOn F T.piece.complex.space)
    (hFmap : MapsTo F T.piece.complex.space T.piece.complex.space) :
    IsPLOn n n
      (fun x => T.piece.map (F (Function.invFunOn T.piece.map T.piece.complex.space x))) Y := by
  refine T.piece.isPLOn_of_eqOn_comp_invFunOn (w := fun y => T.piece.map (F y)) ?_ fun _ _ => rfl
  exact T.piece.isPLOn_comp hF hFmap

end Transport

section Height

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPolyhedron_nonneg_piecewiseAffineOn_pos {B A U : Set E} (hB : IsPolyhedron B)
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ Z : Set E, IsPolyhedron Z ∧ B \ U ⊆ interior Z ∧
      ∃ g : E → ℝ, IsPiecewiseAffineOn g univ ∧ (∀ y : E, 0 ≤ g y) ∧
        (∀ y ∈ A, 0 < g y) ∧ ∀ y ∈ Z, g y = 0 := by
  obtain ⟨Z, hZ, hsub, hZA⟩ :=
    exists_isPolyhedron_neighborhood (hB.isCompact.diff hU) hA.isClosed.isOpen_compl
      fun y hy hyA => hy.2 (hAU hyA)
  obtain ⟨g, hgpl, hg0, hgzero⟩ := hZ.exists_nonneg_piecewiseAffine_zero_set
  refine ⟨Z, hZ, hsub, g, hgpl, hg0, fun y hy => ?_, fun y hy => (hgzero y).mpr hy⟩
  exact lt_of_le_of_ne (hg0 y) fun hzero => hZA ((hgzero y).mp hzero.symm) hy

end Height

end DifferentialGeometry.Topology.PiecewiseLinear
end StageInwardPushFrame

section TaperedInwardPush
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section CollarZero

variable {E : Type*}

theorem collarOutwardMap_eq_self_of_eq_zero {g : E → ℝ} (a : ℝ) {x : E × ℝ} (hg : g x.1 = 0)
    (hx : 0 ≤ x.2) : collarOutwardMap g a x = x := by
  refine Prod.ext rfl ?_
  change max 0 (min x.2 (max (x.2 - g x.1) (2 * x.2 - a))) = x.2
  rw [hg, sub_zero, min_eq_left (le_max_left _ _), max_eq_right hx]

end CollarZero

section Bottom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B W : Set E} {ρ : E × ℝ → E}

theorem IsPLHomeomorphOn.mem_bottom_iff_snd_eq_zero
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hbottom : ∀ x ∈ B, ρ (x, 0) = x)
    {z : E × ℝ} (hz : z ∈ B ×ˢ Icc (0 : ℝ) 1) : ρ z ∈ B ↔ z.2 = 0 := by
  constructor
  · intro hB
    have heq : z = (ρ z, 0) :=
      hρ.bijOn.injOn hz ⟨hB, le_rfl, zero_le_one⟩ (hbottom _ hB).symm
    exact congrArg Prod.snd heq
  · intro hzero
    have heq : z = (z.1, 0) := Prod.ext rfl hzero
    rw [heq, hbottom _ hz.1]
    exact hz.1
end Bottom

section Taper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B W R : Set E} {ρ : E × ℝ → E}

theorem IsPLHomeomorphOn.exists_pos_forall_le_of_disjoint
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hR : IsPolyhedron R)
    (hBR : Disjoint B R) (hbottom : ∀ x ∈ B, ρ (x, 0) = x) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → a ≤ t := by
  classical
  let U := B ×ˢ Icc (0 : ℝ) 1
  let τ := Function.invFunOn ρ U
  have hτ : MapsTo τ W U := hρ.symm.bijOn.mapsTo
  have hleft : LeftInvOn τ ρ U := hρ.bijOn.invOn_invFunOn.1
  have hright : RightInvOn τ ρ W := hρ.bijOn.invOn_invFunOn.2
  have hheight : ∀ x ∈ W ∩ R, 0 < (τ x).2 := by
    intro x hx
    have hne : (τ x).2 ≠ 0 := by
      intro hzero
      have hxB : x ∈ B := by
        rw [← hright hx.1]
        exact (hρ.mem_bottom_iff_snd_eq_zero hbottom (hτ hx.1)).mpr hzero
      exact Set.disjoint_left.mp hBR hxB hx.2
    exact lt_of_le_of_ne (hτ hx.1).2.1 hne.symm
  obtain ⟨r, hr, hrheight⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ W ∩ R, r ≤ (τ x).2 := by
    by_cases hne : (W ∩ R).Nonempty
    · obtain ⟨x, hx, hmin⟩ := (hW.isCompact.inter_right hR.isClosed).exists_isMinOn hne
        (hρ.isPiecewiseAffineOn_invFunOn.continuousOn.snd.mono inter_subset_left)
      exact ⟨(τ x).2, hheight x hx, fun y hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
  refine ⟨min r 1, lt_min hr zero_lt_one, min_le_right _ _, ?_⟩
  intro y hy t ht hmem
  have hzU : ((y, t) : E × ℝ) ∈ U := ⟨hy, ht⟩
  have hxW : ρ (y, t) ∈ W := hρ.bijOn.mapsTo hzU
  have hle := hrheight (ρ (y, t)) ⟨hxW, hmem⟩
  rw [hleft hzU] at hle
  exact (min_le_left _ _).trans hle

theorem IsPLHomeomorphOn.exists_piecewiseAffineOn_inward_leftInvOn_of_taper
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hR : IsPolyhedron R)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) {g : E → ℝ} (hgpl : IsPiecewiseAffineOn g univ)
    (hgpos : ∀ y : E, 0 ≤ g y) {a : ℝ} (ha : 0 < a) (haone : a ≤ 1)
    (hseam : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → g y = 0 ∨ a ≤ t) :
    ∃ f f' : E → E, IsPiecewiseAffineOn f (W ∪ R) ∧ InjOn f (W ∪ R) ∧
      MapsTo f (W ∪ R) (W ∪ R) ∧ (∀ x ∈ W ∪ R, f x ∈ B → x ∈ B ∧ g x = 0) ∧
      EqOn f id R ∧ (∀ y ∈ B, g y = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f (ρ (y, t)) = ρ (y, t)) ∧
      (∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
        f (ρ (y, t)) = ρ (y, s) ∧ t ≤ s ∧ s ≤ t + g y) ∧
      IsPiecewiseAffineOn f' (W ∪ R) ∧ MapsTo f' (W ∪ R) (W ∪ R) ∧ EqOn f' id R ∧
      LeftInvOn f' f (W ∪ R) := by
  classical
  let U := B ×ˢ Icc (0 : ℝ) 1
  let τ := Function.invFunOn ρ U
  have hτ : MapsTo τ W U := hρ.symm.bijOn.mapsTo
  have hleft : LeftInvOn τ ρ U := hρ.bijOn.invOn_invFunOn.1
  have hright : RightInvOn τ ρ W := hρ.bijOn.invOn_invFunOn.2
  have hBW : B ⊆ W := fun x hx =>
    hbottom x hx ▸ hρ.bijOn.mapsTo ⟨hx, le_rfl, zero_le_one⟩
  set H := collarInwardMap g a with hHdef
  set H' := collarOutwardMap g a
  have hHfst : ∀ z : E × ℝ, (H z).1 = z.1 := by
    intro z
    simp only [hHdef, collarInwardMap_fst]
  have hHU : MapsTo H U U := collarInwardMap_mapsTo_prod_Icc g haone B
  have hH'U : MapsTo H' U U := collarOutwardMap_mapsTo_prod_Icc g a B
  set Q : E → E := ρ ∘ H ∘ τ
  set Q' : E → E := ρ ∘ H' ∘ τ
  have hQW : MapsTo Q W W := hρ.bijOn.mapsTo.comp (hHU.comp hτ)
  have hQ'W : MapsTo Q' W W := hρ.bijOn.mapsTo.comp (hH'U.comp hτ)
  have hQpl : IsPiecewiseAffineOn Q W := by
    have hHτ : IsPiecewiseAffineOn (H ∘ τ) W := by
      have hcomp := (isPiecewiseAffineOn_collarInwardMap hgpl a).comp
        hρ.isPiecewiseAffineOn_invFunOn
      simpa only [preimage_univ, inter_univ] using hcomp
    have hcomp := hρ.isPiecewiseAffineOn.comp hHτ
    have hinter : W ∩ (H ∘ τ) ⁻¹' U = W := inter_eq_left.mpr (hHU.comp hτ)
    rwa [hinter] at hcomp
  have hQ'pl : IsPiecewiseAffineOn Q' W := by
    have hHτ : IsPiecewiseAffineOn (H' ∘ τ) W := by
      have hcomp := (isPiecewiseAffineOn_collarOutwardMap hgpl a).comp
        hρ.isPiecewiseAffineOn_invFunOn
      simpa only [preimage_univ, inter_univ] using hcomp
    have hcomp := hρ.isPiecewiseAffineOn.comp hHτ
    have hinter : W ∩ (H' ∘ τ) ⁻¹' U = W := inter_eq_left.mpr (hH'U.comp hτ)
    rwa [hinter] at hcomp
  have hQinj : InjOn Q W := by
    intro x hx y hy hxy
    apply hρ.symm.bijOn.injOn hx hy
    exact collarInwardMap_injective g a
      (hρ.bijOn.injOn (hHU (hτ hx)) (hHU (hτ hy)) hxy)
  have hQzero : ∀ x ∈ W, g (τ x).1 = 0 → Q x = x := by
    intro x hx hg0
    change ρ (collarInwardMap g a (τ x)) = x
    rw [collarInwardMap_eq_self_of_eq_zero a hg0]
    exact hright hx
  have hQ'zero : ∀ x ∈ W, g (τ x).1 = 0 → Q' x = x := by
    intro x hx hg0
    change ρ (collarOutwardMap g a (τ x)) = x
    rw [collarOutwardMap_eq_self_of_eq_zero a hg0 (hτ hx).2.1]
    exact hright hx
  have hQfixed : ∀ x ∈ W, a ≤ (τ x).2 → Q x = x := by
    intro x hx ht
    change ρ (collarInwardMap g a (τ x)) = x
    rw [collarInwardMap_eq_self_of_le g ht]
    exact hright hx
  have hQ'fixed : ∀ x ∈ W, a ≤ (τ x).2 → Q' x = x := by
    intro x hx ht
    change ρ (collarOutwardMap g a (τ x)) = x
    rw [collarOutwardMap_eq_self_of_le g ht (hτ hx).2.1]
    exact hright hx
  have hseamW : ∀ x ∈ W ∩ R, g (τ x).1 = 0 ∨ a ≤ (τ x).2 := by
    intro x hx
    have hz := hτ hx.1
    have hmem : ρ ((τ x).1, (τ x).2) ∈ R := by
      change ρ (τ x) ∈ R
      rw [hright hx.1]
      exact hx.2
    exact hseam _ hz.1 _ hz.2 hmem
  have hQR : EqOn Q id (W ∩ R) := by
    intro x hx
    rcases hseamW x hx with h0 | hle
    · exact hQzero x hx.1 h0
    · exact hQfixed x hx.1 hle
  have hQ'R : EqOn Q' id (W ∩ R) := by
    intro x hx
    rcases hseamW x hx with h0 | hle
    · exact hQ'zero x hx.1 h0
    · exact hQ'fixed x hx.1 hle
  have hQpreR : ∀ x ∈ W, Q x ∈ R → Q x = x := by
    intro x hx hRmem
    have heq : τ (Q x) = H (τ x) := hleft (hHU (hτ hx))
    rcases hseamW (Q x) ⟨hQW hx, hRmem⟩ with h0 | hhigh
    · rw [heq, hHfst (τ x)] at h0
      exact hQzero x hx h0
    · rw [heq] at hhigh
      refine hQfixed x hx ?_
      by_contra hlt
      exact (not_lt_of_ge hhigh) (collarInwardMap_snd_lt_of_lt g (lt_of_not_ge hlt))
  have hQnotB : ∀ x ∈ W, Q x ∈ B → x ∈ B ∧ g x = 0 := by
    intro x hx hmem
    have hz : (H (τ x)).2 = 0 :=
      (hρ.mem_bottom_iff_snd_eq_zero hbottom (hHU (hτ hx))).mp hmem
    obtain ⟨ht, hgz⟩ :=
      (collarInwardMap_snd_eq_zero_iff ha (hgpos (τ x).1) (hτ hx).2.1).mp hz
    have hxB : x ∈ B := by
      rw [← hright hx]
      exact (hρ.mem_bottom_iff_snd_eq_zero hbottom (hτ hx)).mpr ht
    have hx1 : (τ x).1 = x := by
      have h0 := hbottom (τ x).1 (hτ hx).1
      have h1 : ((τ x).1, (0 : ℝ)) = τ x := Prod.ext rfl ht.symm
      rw [h1, hright hx] at h0
      exact h0.symm
    exact ⟨hxB, by rw [← hx1]; exact hgz⟩
  have hQfix0 : ∀ y ∈ B, g y = 0 → ∀ t ∈ Icc (0 : ℝ) 1, Q (ρ (y, t)) = ρ (y, t) := by
    intro y hy hg0 t ht
    have hzU : ((y, t) : E × ℝ) ∈ U := ⟨hy, ht⟩
    refine hQzero (ρ (y, t)) (hρ.bijOn.mapsTo hzU) ?_
    rw [hleft hzU]
    exact hg0
  have hQfiber : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      Q (ρ (y, t)) = ρ (y, s) ∧ t ≤ s ∧ s ≤ t + g y := by
    intro y hy t ht
    have hzU : (y, t) ∈ U := ⟨hy, ht⟩
    refine ⟨(H (y, t)).2, (hHU hzU).2, ?_, le_collarInwardMap_snd g a (y, t), ?_⟩
    · change ρ (H (τ (ρ (y, t)))) = ρ (y, (H (y, t)).2)
      rw [hleft hzU]
      exact congrArg ρ (Prod.ext (hHfst (y, t)) rfl)
    · change max t (min (t + g y) ((t + a) / 2)) ≤ t + g y
      exact max_le (by linarith [hgpos y]) (min_le_left _ _)
  have hQQ' : ∀ x ∈ W, Q' (Q x) = x := by
    intro x hx
    have heq : τ (Q x) = H (τ x) := hleft (hHU (hτ hx))
    change ρ (collarOutwardMap g a (τ (Q x))) = x
    rw [heq,
      collarOutwardMap_collarInwardMap g a (x := τ x) (hgpos (τ x).1) (hτ hx).2.1]
    exact hright hx
  let f := W.piecewise Q id
  let f' := W.piecewise Q' id
  have hfW : EqOn f Q W := W.piecewise_eqOn Q id
  have hf'W : EqOn f' Q' W := W.piecewise_eqOn Q' id
  have hfR : EqOn f id R := by
    intro x hx
    by_cases hxW : x ∈ W
    · rw [hfW hxW]
      exact hQR ⟨hxW, hx⟩
    · exact piecewise_eq_of_notMem W Q id hxW
  have hf'R : EqOn f' id R := by
    intro x hx
    by_cases hxW : x ∈ W
    · rw [hf'W hxW]
      exact hQ'R ⟨hxW, hx⟩
    · exact piecewise_eq_of_notMem W Q' id hxW
  have hfpl : IsPiecewiseAffineOn f (W ∪ R) :=
    hQpl.piecewise_of_isClosed hR.isPLHomeomorphOn_id.isPiecewiseAffineOn
      hW.isClosed hR.isClosed hQR
  have hf'pl : IsPiecewiseAffineOn f' (W ∪ R) :=
    hQ'pl.piecewise_of_isClosed hR.isPLHomeomorphOn_id.isPiecewiseAffineOn
      hW.isClosed hR.isClosed hQ'R
  have hfinj : InjOn f (W ∪ R) := by
    intro x hx y hy hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hfW hx, hfW hy] at hxy
      exact hQinj hx hy hxy
    · rw [hfW hx, hfR hy] at hxy
      exact (hQpreR x hx (hxy.symm ▸ hy)).symm.trans hxy
    · rw [hfR hx, hfW hy] at hxy
      exact hxy.trans (hQpreR y hy (hxy ▸ hx))
    · simpa only [hfR hx, hfR hy, id_eq] using hxy
  have hfmap : MapsTo f (W ∪ R) (W ∪ R) := by
    intro x hx
    rcases hx with hx | hx
    · rw [hfW hx]
      exact Or.inl (hQW hx)
    · rw [hfR hx]
      exact Or.inr hx
  have hf'map : MapsTo f' (W ∪ R) (W ∪ R) := by
    intro x hx
    rcases hx with hx | hx
    · rw [hf'W hx]
      exact Or.inl (hQ'W hx)
    · rw [hf'R hx]
      exact Or.inr hx
  refine ⟨f, f', hfpl, hfinj, hfmap, ?_, hfR, ?_, ?_, hf'pl, hf'map, hf'R, ?_⟩
  · intro x hx hmem
    by_cases hxW : x ∈ W
    · rw [hfW hxW] at hmem
      exact hQnotB x hxW hmem
    · rcases hx with hx | hx
      · exact absurd hx hxW
      · rw [hfR hx] at hmem
        simp only [id_eq] at hmem
        exact absurd (hBW hmem) hxW
  · intro y hy hg0 t ht
    have hxW : ρ (y, t) ∈ W := hρ.bijOn.mapsTo ⟨hy, ht⟩
    rw [hfW hxW]
    exact hQfix0 y hy hg0 t ht
  · intro y hy t ht
    have hxW : ρ (y, t) ∈ W := hρ.bijOn.mapsTo ⟨hy, ht⟩
    obtain ⟨s, hs, hQeq, hts, hsle⟩ := hQfiber y hy t ht
    refine ⟨s, hs, ?_, hts, hsle⟩
    rw [hfW hxW]
    exact hQeq
  · intro x hx
    rcases hx with hx | hx
    · rw [hfW hx, hf'W (hQW hx)]
      exact hQQ' x hx
    · by_cases hxW : x ∈ W
      · rw [hfW hxW, hf'W (hQW hxW)]
        exact hQQ' x hxW
      · have hfix : f x = x := hfR hx
        rw [hfix]
        exact hf'R hx

theorem IsPLHomeomorphOn.exists_piecewiseAffineOn_inward_leftInvOn_taper_dist_lt
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hR : IsPolyhedron R)
    (hBc : IsCompact B) (hbottom : ∀ x ∈ B, ρ (x, 0) = x) {g : E → ℝ}
    (hgpl : IsPiecewiseAffineOn g univ) (hgpos : ∀ y : E, 0 ≤ g y) {a : ℝ} (ha : 0 < a)
    (haone : a ≤ 1) (hseam : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → g y = 0 ∨ a ≤ t)
    {Z : Type*} [MetricSpace Z] {h : E → Z} (hh : ContinuousOn h W) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f' : E → E, IsPiecewiseAffineOn f (W ∪ R) ∧ InjOn f (W ∪ R) ∧
      MapsTo f (W ∪ R) (W ∪ R) ∧ (∀ x ∈ W ∪ R, f x ∈ B → x ∈ B ∧ g x = 0) ∧
      EqOn f id R ∧ (∀ y ∈ B, g y = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f (ρ (y, t)) = ρ (y, t)) ∧
      IsPiecewiseAffineOn f' (W ∪ R) ∧ MapsTo f' (W ∪ R) (W ∪ R) ∧ EqOn f' id R ∧
      LeftInvOn f' f (W ∪ R) ∧ ∀ x ∈ W ∪ R, dist (h (f x)) (h x) < ε := by
  classical
  let U := B ×ˢ Icc (0 : ℝ) 1
  have hUc : IsCompact U := hBc.prod isCompact_Icc
  have hhρ : ContinuousOn (fun z => h (ρ z)) U :=
    hh.comp hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn.mapsTo
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hUc.uniformContinuousOn_of_continuous hhρ) ε hε
  have hhalf : (0 : ℝ) < δ / 2 := by linarith
  have hzero : ∀ y : E, min (g y) (δ / 2) = 0 ↔ g y = 0 := by
    intro y
    constructor
    · intro hmin
      rcases min_cases (g y) (δ / 2) with ⟨heq, -⟩ | ⟨heq, -⟩
      · rw [heq] at hmin
        exact hmin
      · rw [heq] at hmin
        exact absurd hmin hhalf.ne'
    · intro hgy
      rw [hgy, min_eq_left hhalf.le]
  have hscalepos : ∀ y : E, 0 ≤ min (g y) (δ / 2) := fun y => le_min (hgpos y) hhalf.le
  have hscalepl : IsPiecewiseAffineOn (fun y : E => min (g y) (δ / 2)) univ :=
    hgpl.min (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (δ / 2)) isOpen_univ)
  have hseam' : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R →
      min (g y) (δ / 2) = 0 ∨ a ≤ t := by
    intro y hy t ht hmem
    rcases hseam y hy t ht hmem with h0 | hle
    · exact Or.inl ((hzero y).mpr h0)
    · exact Or.inr hle
  obtain ⟨f, f', hfpl, hfinj, hfmap, hfB, hfR, hfix0, hfiber, hf'pl, hf'map, hf'R, hinv⟩ :=
    hρ.exists_piecewiseAffineOn_inward_leftInvOn_of_taper hW hR hbottom hscalepl hscalepos
      ha haone hseam'
  refine ⟨f, f', hfpl, hfinj, hfmap, ?_, hfR, ?_, hf'pl, hf'map, hf'R, hinv, ?_⟩
  · intro x hx hmem
    obtain ⟨hxB, hminz⟩ := hfB x hx hmem
    exact ⟨hxB, (hzero x).mp hminz⟩
  · intro y hy hg0 t ht
    exact hfix0 y hy ((hzero y).mpr hg0) t ht
  · intro x hx
    rcases hx with hx | hx
    · obtain ⟨z, hzU, rfl⟩ := hρ.bijOn.surjOn hx
      obtain ⟨y, t⟩ := z
      obtain ⟨s, hs, hfeq, hts, hsle⟩ := hfiber y hzU.1 t hzU.2
      have hdist : dist ((y, s) : E × ℝ) (y, t) < δ := by
        rw [Prod.dist_eq]
        refine max_lt (by simpa using hδ) ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        calc s - t ≤ min (g y) (δ / 2) := by linarith
          _ ≤ δ / 2 := min_le_right _ _
          _ < δ := by linarith
      rw [hfeq]
      exact hclose (y, s) ⟨hzU.1, hs⟩ (y, t) hzU hdist
    · rw [hfR hx]
      simpa using hε

end Taper

end DifferentialGeometry.Topology.PiecewiseLinear
end TaperedInwardPush

section TaperedInwardPushFixing
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Fixing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {B W R D : Set E} {ρ : E × ℝ → E}

theorem IsPLHomeomorphOn.exists_pos_forall_le_seam_union
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hD : IsPolyhedron D)
    (hBD : Disjoint B D) (hbottom : ∀ x ∈ B, ρ (x, 0) = x) {g : E → ℝ} {a : ℝ} (ha : 0 < a)
    (haone : a ≤ 1)
    (hseam : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → g y = 0 ∨ a ≤ t) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧
      ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R ∪ D → g y = 0 ∨ b ≤ t := by
  obtain ⟨c, hc, -, hcle⟩ := hρ.exists_pos_forall_le_of_disjoint hW hD hBD hbottom
  refine ⟨min a c, lt_min ha hc, (min_le_left _ _).trans haone, ?_⟩
  intro y hy t ht hmem
  rcases hmem with hmem | hmem
  · rcases hseam y hy t ht hmem with h0 | hle
    · exact Or.inl h0
    · exact Or.inr ((min_le_left _ _).trans hle)
  · exact Or.inr ((min_le_right _ _).trans (hcle y hy t ht hmem))

theorem IsPLHomeomorphOn.exists_piecewiseAffineOn_inward_leftInvOn_taper_fixing_dist_lt
    (hρ : IsPLHomeomorphOn ρ (B ×ˢ Icc (0 : ℝ) 1) W) (hW : IsPolyhedron W) (hR : IsPolyhedron R)
    (hD : IsPolyhedron D) (hBD : Disjoint B D) (hDWR : D ⊆ W ∪ R) (hBc : IsCompact B)
    (hbottom : ∀ x ∈ B, ρ (x, 0) = x) {g : E → ℝ} (hgpl : IsPiecewiseAffineOn g univ)
    (hgpos : ∀ y : E, 0 ≤ g y) {a : ℝ} (ha : 0 < a) (haone : a ≤ 1)
    (hseam : ∀ y ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R → g y = 0 ∨ a ≤ t)
    {Z : Type*} [MetricSpace Z] {h : E → Z} (hh : ContinuousOn h W) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f' : E → E, IsPiecewiseAffineOn f (W ∪ R) ∧ InjOn f (W ∪ R) ∧
      MapsTo f (W ∪ R) (W ∪ R) ∧ (∀ x ∈ W ∪ R, f x ∈ B → x ∈ B ∧ g x = 0) ∧
      EqOn f id R ∧ EqOn f id D ∧
      (∀ y ∈ B, g y = 0 → ∀ t ∈ Icc (0 : ℝ) 1, f (ρ (y, t)) = ρ (y, t)) ∧
      IsPiecewiseAffineOn f' (W ∪ R) ∧ MapsTo f' (W ∪ R) (W ∪ R) ∧ EqOn f' id R ∧
      EqOn f' id D ∧ LeftInvOn f' f (W ∪ R) ∧ ∀ x ∈ W ∪ R, dist (h (f x)) (h x) < ε := by
  obtain ⟨b, hb, hbone, hbseam⟩ :=
    hρ.exists_pos_forall_le_seam_union hW hD hBD hbottom ha haone hseam
  have hunion : W ∪ (R ∪ D) = W ∪ R := by
    rw [← union_assoc]
    exact union_eq_left.mpr hDWR
  obtain ⟨f, f', hfpl, hfinj, hfmap, hfB, hfRD, hfix0, hf'pl, hf'map, hf'RD, hinv, hdist⟩ :=
    hρ.exists_piecewiseAffineOn_inward_leftInvOn_taper_dist_lt hW (hR.union hD) hBc hbottom
      hgpl hgpos hb hbone hbseam hh hε
  rw [hunion] at hfpl hfinj hfmap hfB hf'pl hf'map hinv hdist
  exact ⟨f, f', hfpl, hfinj, hfmap, hfB, fun x hx => hfRD (mem_union_left D hx),
    fun x hx => hfRD (mem_union_right R hx), hfix0, hf'pl, hf'map,
    fun x hx => hf'RD (mem_union_left D hx), fun x hx => hf'RD (mem_union_right R hx),
    hinv, hdist⟩

end Fixing

end DifferentialGeometry.Topology.PiecewiseLinear
end TaperedInwardPushFixing

section InwardPush
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_inwardPush_dist_lt
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {A C U : Set E} (hA : IsCompact A)
    (hAB : A ⊆ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space) (hC : IsCompact C)
    (hCK : C ⊆ K.space)
    (hCB : ∀ x ∈ C, x ∉ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space)
    (hU : IsOpen U) (hAU : A ⊆ U) {Y : Type*} [MetricSpace Y] {h : E → Y}
    (hh : ContinuousOn h K.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ f f' : E → E, ∃ S : Set E, IsCompact S ∧ S ⊆ K.space ∧ S ⊆ U ∧
      IsPiecewiseAffineOn f K.space ∧ InjOn f K.space ∧ MapsTo f K.space K.space ∧
      (∀ x ∈ K.space, f x ∈ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space → f x = x) ∧
      (∀ x ∈ A, f x ∉ (@boundaryComplex E _ _ (Classical.decEq _) 3 K).space) ∧
      EqOn f id C ∧ EqOn f id (K.space \ S) ∧ IsPiecewiseAffineOn f' K.space ∧
      MapsTo f' K.space K.space ∧ EqOn f' id C ∧ EqOn f' id (K.space \ S) ∧
      LeftInvOn f' f K.space ∧ ∀ x ∈ K.space, dist (h (f x)) (h x) < ε := by
  classical
  let B := boundaryComplex 3 K
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hB := (isCombinatorialManifold_boundaryComplex K hK).isCombinatorialManifoldWithBoundary
  obtain ⟨W, ρ, R, hWpoly, hWK, hρ, hbottom, -, -, hRfinite, -, hRspace, -, -⟩ :=
    hK.exists_isPLHomeomorphOn_surface_prod_Icc K B hB Subset.rfl (a := 0) (b := 1) (by norm_num)
  let _ : Finite R.faces := hRfinite.to_subtype
  have hRpoly : IsPolyhedron R.space := isPolyhedron_space R
  have hBpoly : IsPolyhedron B.space := isPolyhedron_space B
  have hBW : B.space ⊆ W := fun x hx =>
    hbottom x hx ▸ hρ.bijOn.mapsTo ⟨hx, le_rfl, zero_le_one⟩
  have hRK : R.space ⊆ K.space := by
    rw [hRspace]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hcover : W ∪ R.space = K.space := by
    refine Subset.antisymm (union_subset hWK hRK) fun x hx => ?_
    by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · exact Or.inr (hRspace.symm ▸ subset_closure ⟨hx, hxW⟩)
  have hnhds := hρ.mem_nhdsSetWithin_boundaryComplex K hK (by norm_num) hWK hbottom
  obtain ⟨O, hO, hBO, hOW⟩ := mem_nhdsSetWithin.mp hnhds
  have hKR : K.space \ W ⊆ Oᶜ := by
    rintro x ⟨hxK, hxW⟩ hxO
    exact hxW (hOW ⟨hxO, hxK⟩)
  have hRO : R.space ⊆ Oᶜ := by
    rw [hRspace]
    exact closure_minimal hKR hO.isClosed_compl
  have hBR : Disjoint B.space R.space :=
    Set.disjoint_left.mpr fun x hxB hxR => hRO hxR (hBO hxB)
  obtain ⟨a₁, ha₁, -, ha₁le⟩ := hρ.exists_pos_forall_le_of_disjoint hWpoly hRpoly hBR hbottom
  obtain ⟨Z, hZpoly, hZsub, g, hgpl, hg0, hgA, hgZ⟩ :=
    exists_isPolyhedron_nonneg_piecewiseAffineOn_pos hBpoly hA hU hAU
  set B' := B.space \ interior Z with hB'def
  have hB'B : B' ⊆ B.space := fun y hy => hy.1
  have hB'c : IsCompact B' := hBpoly.isCompact.diff isOpen_interior
  have hB'U : B' ⊆ U := by
    intro y hy
    by_contra hyU
    exact hy.2 (hZsub ⟨hy.1, hyU⟩)
  obtain ⟨V, hVopen, hV⟩ :=
    continuousOn_iff'.mp hρ.isPiecewiseAffineOn.continuousOn U hU
  set Λ := (B' ×ˢ Icc (0 : ℝ) 1) \ V with hΛdef
  have hΛc : IsCompact Λ := (hB'c.prod isCompact_Icc).diff hVopen
  have hΛpos : ∀ z ∈ Λ, 0 < z.2 := by
    intro z hz
    rcases lt_or_eq_of_le hz.1.2.1 with hlt | heq
    · exact hlt
    · exfalso
      have hzeta : ((z.1, z.2) : E × ℝ) = z := rfl
      have hz0 : ρ z = z.1 := by
        conv_lhs => rw [← hzeta, ← heq]
        exact hbottom z.1 (hB'B hz.1.1)
      have hmem : z ∈ ρ ⁻¹' U ∩ (B.space ×ˢ Icc (0 : ℝ) 1) :=
        ⟨by simpa only [mem_preimage, hz0] using hB'U hz.1.1, hB'B hz.1.1, hz.1.2⟩
      rw [hV] at hmem
      exact hz.2 hmem.1
  obtain ⟨a₀, ha₀, ha₀le⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ z ∈ Λ, a₀ ≤ z.2 := by
    rcases Λ.eq_empty_or_nonempty with hempty | hne
    · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
      rw [hempty] at hz
      exact hz.elim
    · obtain ⟨z₀, hz₀, hmin⟩ := hΛc.exists_isMinOn hne continuous_snd.continuousOn
      exact ⟨z₀.2, hΛpos z₀ hz₀, fun z hz => hmin hz⟩
  set a := min a₁ (min (a₀ / 2) 1) with hadef
  have ha : 0 < a := lt_min ha₁ (lt_min (by linarith) zero_lt_one)
  have haone : a ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have haa₁ : a ≤ a₁ := min_le_left _ _
  have haa₀ : a < a₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hsmall : ∀ y ∈ B', ∀ t ∈ Icc (0 : ℝ) a, ρ (y, t) ∈ U := by
    intro y hy t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans haone⟩
    have hnotΛ : ((y, t) : E × ℝ) ∉ Λ := by
      intro hmem
      have h2 : a₀ ≤ t := ha₀le _ hmem
      linarith [ht.2]
    have hmemV : ((y, t) : E × ℝ) ∈ V := by
      by_contra hV'
      exact hnotΛ ⟨⟨hy, htI⟩, hV'⟩
    have hmem : ((y, t) : E × ℝ) ∈ V ∩ (B.space ×ˢ Icc (0 : ℝ) 1) :=
      ⟨hmemV, hB'B hy, htI⟩
    rw [← hV] at hmem
    exact hmem.1
  set S := ρ '' (B' ×ˢ Icc (0 : ℝ) a) with hSdef
  have hSprod : B' ×ˢ Icc (0 : ℝ) a ⊆ B.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hB'B hz.1, hz.2.1, hz.2.2.trans haone⟩
  have hSc : IsCompact S :=
    (hB'c.prod isCompact_Icc).image_of_continuousOn
      (hρ.isPiecewiseAffineOn.continuousOn.mono hSprod)
  have hSU : S ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsmall z.1 hz.1 z.2 hz.2
  have hSK : S ⊆ K.space := by
    rintro _ ⟨z, hz, rfl⟩
    exact hWK (hρ.bijOn.mapsTo (hSprod hz))
  obtain ⟨D₀, hD₀poly, hCD₀, hD₀B⟩ :=
    exists_isPolyhedron_neighborhood hC hBpoly.isClosed.isOpen_compl hCB
  have hDsub : B.space ×ˢ Icc a 1 ⊆ B.space ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz => ⟨hz.1, le_trans ha.le hz.2.1, hz.2.2⟩
  set Dup := ρ '' (B.space ×ˢ Icc a 1) with hDupdef
  have hDuppoly : IsPolyhedron Dup :=
    (hBpoly.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      (hρ.isPiecewiseAffineOn.mono_of_isPolyhedron
        (hBpoly.prod isHPolytope_Icc.isPolyhedron) hDsub)
      (hρ.bijOn.injOn.mono hDsub)
  set D := D₀ ∩ K.space ∪ Dup with hDdef
  have hDpoly : IsPolyhedron D := (hD₀poly.inter (isPolyhedron_space K)).union hDuppoly
  have hBD : Disjoint B.space D := by
    refine Set.disjoint_left.mpr fun y hy hyD => ?_
    rcases hyD with ⟨hy₀, -⟩ | ⟨z, hz, hzy⟩
    · exact hD₀B hy₀ hy
    · rw [← hzy] at hy
      have h0 := (hρ.mem_bottom_iff_snd_eq_zero hbottom (hDsub hz)).mp hy
      have h1 : a ≤ z.2 := hz.2.1
      linarith
  have hDWR : D ⊆ W ∪ R.space := by
    rw [hcover]
    rintro y (⟨-, hy⟩ | ⟨z, hz, rfl⟩)
    · exact hy
    · exact hWK (hρ.bijOn.mapsTo (hDsub hz))
  have hseam : ∀ y ∈ B.space, ∀ t ∈ Icc (0 : ℝ) 1, ρ (y, t) ∈ R.space → g y = 0 ∨ a ≤ t :=
    fun y hy t ht hmem => Or.inr (haa₁.trans (ha₁le y hy t ht hmem))
  obtain ⟨f, f', hfpl, hfinj, hfmap, hfB, hfR, hfD, hfix0, hf'pl, hf'map, hf'R, hf'D, hinv,
      hdist⟩ :=
    hρ.exists_piecewiseAffineOn_inward_leftInvOn_taper_fixing_dist_lt hWpoly hRpoly hDpoly
      hBD hDWR hBpoly.isCompact hbottom hgpl hg0 ha haone hseam (hh.mono hWK) hε
  rw [hcover] at hfpl hfinj hfmap hfB hf'pl hf'map hinv hdist
  have hfBfix : ∀ x ∈ K.space, f x ∈ B.space → f x = x := by
    intro x hx hmem
    obtain ⟨hxB, hgx⟩ := hfB x hx hmem
    have hfx := hfix0 x hxB hgx 0 ⟨le_rfl, zero_le_one⟩
    rwa [hbottom x hxB] at hfx
  have hfA : ∀ x ∈ A, f x ∉ B.space := by
    intro x hx hmem
    obtain ⟨-, hgx⟩ := hfB x (hWK (hBW (hAB hx))) hmem
    exact (hgA x hx).ne' hgx
  have hfC : EqOn f id C := fun x hx => hfD (Or.inl ⟨interior_subset (hCD₀ hx), hCK hx⟩)
  have hf'C : EqOn f' id C := fun x hx => hf'D (Or.inl ⟨interior_subset (hCD₀ hx), hCK hx⟩)
  have hfS : EqOn f id (K.space \ S) := by
    intro x hx
    have hxWR : x ∈ W ∪ R.space := by rw [hcover]; exact hx.1
    rcases hxWR with hxW | hxR
    · have hτx : Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) x ∈ B.space ×ˢ Icc (0 : ℝ) 1 :=
        hρ.symm.bijOn.mapsTo hxW
      have hrx : ρ (Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) x) = x :=
        hρ.bijOn.invOn_invFunOn.2 hxW
      set z := Function.invFunOn ρ (B.space ×ˢ Icc (0 : ℝ) 1) x with hzdef
      have hzeta : ((z.1, z.2) : E × ℝ) = z := rfl
      by_cases hg : g z.1 = 0
      · have hfx := hfix0 z.1 hτx.1 hg z.2 hτx.2
        rw [hzeta, hrx] at hfx
        exact hfx
      · have hZmem : z.1 ∉ Z := fun hmem => hg (hgZ _ hmem)
        have hB'mem : z.1 ∈ B' := ⟨hτx.1, fun hmem => hZmem (interior_subset hmem)⟩
        by_cases hta : z.2 ≤ a
        · exact absurd ⟨z, ⟨hB'mem, hτx.2.1, hta⟩, hrx⟩ hx.2
        · exact hfD (Or.inr ⟨z, ⟨hτx.1, le_of_not_ge hta, hτx.2.2⟩, hrx⟩)
    · exact hfR hxR
  have hf'S : EqOn f' id (K.space \ S) := by
    intro x hx
    have h1 : f x = x := hfS hx
    have h2 := hinv hx.1
    rwa [h1] at h2
  exact ⟨f, f', S, hSc, hSK, hSU, hfpl, hfinj, hfmap, hfBfix, hfA, hfC, hfS, hf'pl, hf'map,
    hf'C, hf'S, hinv, hdist⟩

end Complex

end DifferentialGeometry.Topology.PiecewiseLinear
end InwardPush

section StageInwardPush
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end Complex

section Manifold

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isPLOn_stage_inward_dist_lt
    {K : Set M₁} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K) {A C : Set M₁}
    (hA : IsCompact A) (hC : IsCompact C) (hAK : A ⊆ K \ interior K) (hCK : C ⊆ interior K)
    {h : M₁ → M₂} (hh : ContinuousOn h K) {δ : M₁ → ℝ} (hδ : ContinuousOn δ K)
    (hδpos : ∀ x ∈ K, 0 < δ x) :
    ∃ p q : M₁ → M₁, IsPLOn 3 3 p K ∧ InjOn p K ∧ MapsTo p K K ∧
      (∀ x ∈ K, p x ∈ interior K ∨ p x = x) ∧ (∀ x ∈ A, p x ∈ interior K) ∧ EqOn p id C ∧
      IsPLOn 3 3 q K ∧ MapsTo q K K ∧ EqOn q id C ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < δ x := by
  classical
  obtain ⟨O, hO, hAO, hCO, P, hP, hPK, hOP, hAfr, hCint, -⟩ :=
    hK.exists_isOpen_inter_eq_frontier_of_isCompact hA hC hAK hCK
  obtain ⟨T, hT⟩ := id hP
  have _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hbij : BijOn T.piece.map T.piece.complex.space P := T.piece.bijOn
  have hinvmap : MapsTo (Function.invFunOn T.piece.map T.piece.complex.space) P
      T.piece.complex.space := fun _ hy => hbij.surjOn.mapsTo_invFunOn hy
  have hleft : LeftInvOn (Function.invFunOn T.piece.map T.piece.complex.space) T.piece.map
      T.piece.complex.space := hbij.invOn_invFunOn.1
  have hright : RightInvOn (Function.invFunOn T.piece.map T.piece.complex.space) T.piece.map P :=
    hbij.invOn_invFunOn.2
  have hPcompact : IsCompact P := hP.isCompact
  have hPcl : IsClosed P := hPcompact.isClosed
  have hfrP : frontier P ⊆ P := by
    rw [hPcl.frontier_eq]
    exact sdiff_subset
  have hmapK : MapsTo T.piece.map T.piece.complex.space K := hbij.mapsTo.mono_right hPK
  obtain ⟨U, hUopen, hU⟩ := continuousOn_iff'.mp T.piece.continuousOn O hO
  set A' := T.piece.complex.space ∩ T.piece.map ⁻¹' A with hA'def
  set C' := T.piece.complex.space ∩ T.piece.map ⁻¹' C with hC'def
  have hA'c : IsCompact A' :=
    IsCompact.of_isClosed_subset (isPolyhedron_space T.piece.complex).isCompact
      (T.piece.continuousOn.preimage_isClosed_of_isClosed
        (isPolyhedron_space T.piece.complex).isClosed hA.isClosed) inter_subset_left
  have hC'c : IsCompact C' :=
    IsCompact.of_isClosed_subset (isPolyhedron_space T.piece.complex).isCompact
      (T.piece.continuousOn.preimage_isClosed_of_isClosed
        (isPolyhedron_space T.piece.complex).isClosed hC.isClosed) inter_subset_left
  have hA'B : A' ⊆ (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space := by
    intro z hz
    by_contra hmem
    have hint : T.piece.map z ∈ interior P :=
      (T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hz.1).mpr hmem
    exact (hAK hz.2).2 (interior_mono hPK hint)
  have hC'B : ∀ z ∈ C',
      z ∉ (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space := fun z hz =>
    (T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT hz.1).mp (hCint hz.2)
  have hA'U : A' ⊆ U := by
    intro z hz
    have hmem : z ∈ T.piece.map ⁻¹' O ∩ T.piece.complex.space := ⟨hAO hz.2, hz.1⟩
    rw [hU] at hmem
    exact hmem.1
  obtain ⟨ε, hε, hεle⟩ :=
    exists_pos_forall_le_of_continuousOn hPcompact (hδ.mono hPK) fun x hx => hδpos x (hPK hx)
  obtain ⟨f, f', S, hSc, hSK, hSU, hfpl, hfinj, hfmap, hfBfix, hfA, hfC, hfS, hf'pl, hf'map,
      hf'C, hf'S, hfinv, hfdist⟩ :=
    IsCombinatorialManifoldWithBoundary.exists_piecewiseAffineOn_inwardPush_dist_lt
      T.piece.complex hT hA'c hA'B hC'c inter_subset_left hC'B hUopen hA'U
      (hh.comp T.piece.continuousOn hmapK) hε
  have hSPc : IsCompact (T.piece.map '' S) :=
    hSc.image_of_continuousOn (T.piece.continuousOn.mono hSK)
  have hSPO : T.piece.map '' S ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    have hmem : z ∈ U ∩ T.piece.complex.space := ⟨hSU hz, hSK hz⟩
    rw [← hU] at hmem
    exact hmem.1
  set p : M₁ → M₁ :=
    P.piecewise (fun x => T.piece.map (f (Function.invFunOn T.piece.map
      T.piece.complex.space x))) id with hpdef
  set q : M₁ → M₁ :=
    P.piecewise (fun x => T.piece.map (f' (Function.invFunOn T.piece.map
      T.piece.complex.space x))) id with hqdef
  have hpP : ∀ x ∈ P,
      p x = T.piece.map (f (Function.invFunOn T.piece.map T.piece.complex.space x)) :=
    fun x hx => P.piecewise_eqOn _ _ hx
  have hqP : ∀ x ∈ P,
      q x = T.piece.map (f' (Function.invFunOn T.piece.map T.piece.complex.space x)) :=
    fun x hx => P.piecewise_eqOn _ _ hx
  have hpout : ∀ x ∉ P, p x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hqout : ∀ x ∉ P, q x = x := fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx
  have hplP : IsPLOn 3 3 p P := by
    intro x hx
    exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
      (T.isPLOn_transport hfpl hfmap x hx) (fun y hy => hpP y hy) hx
  have hqlP : IsPLOn 3 3 q P := by
    intro x hx
    exact piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
      (T.isPLOn_transport hf'pl hf'map x hx) (fun y hy => hqP y hy) hx
  have hpid : EqOn p id (K \ T.piece.map '' S) := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      have hfix : f (Function.invFunOn T.piece.map T.piece.complex.space x) =
          Function.invFunOn T.piece.map T.piece.complex.space x :=
        hfS ⟨hinvmap hxP, fun hmem => hx.2 ⟨_, hmem, hright hxP⟩⟩
      rw [hfix]
      exact hright hxP
    · exact hpout x hxP
  have hqid : EqOn q id (K \ T.piece.map '' S) := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [hqP x hxP]
      have hfix : f' (Function.invFunOn T.piece.map T.piece.complex.space x) =
          Function.invFunOn T.piece.map T.piece.complex.space x :=
        hf'S ⟨hinvmap hxP, fun hmem => hx.2 ⟨_, hmem, hright hxP⟩⟩
      rw [hfix]
      exact hright hxP
    · exact hqout x hxP
  refine ⟨p, q, isPLOn_of_isPLOn_local_of_eqOn_id hK hO hOP hSPc.isClosed hSPO hplP hpid, ?_,
    ?_, ?_, ?_, ?_, isPLOn_of_isPLOn_local_of_eqOn_id hK hO hOP hSPc.isClosed hSPO hqlP hqid,
    ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
    · rw [hpP x hxP, hpP y hyP] at hxy
      have h1 := hbij.injOn (hfmap (hinvmap hxP)) (hfmap (hinvmap hyP)) hxy
      have h2 := hfinj (hinvmap hxP) (hinvmap hyP) h1
      rw [← hright hxP, ← hright hyP, h2]
    · exfalso
      rw [hpP x hxP, hpout y hyP] at hxy
      exact hyP (by rw [← hxy]; exact hbij.mapsTo (hfmap (hinvmap hxP)))
    · exfalso
      rw [hpP y hyP, hpout x hxP] at hxy
      exact hxP (by rw [hxy]; exact hbij.mapsTo (hfmap (hinvmap hyP)))
    · rwa [hpout x hxP, hpout y hyP] at hxy
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      exact hPK (hbij.mapsTo (hfmap (hinvmap hxP)))
    · rw [hpout x hxP]
      exact hx
  · intro x hx
    by_cases hxP : x ∈ P
    · by_cases hmem : f (Function.invFunOn T.piece.map T.piece.complex.space x) ∈
          (@boundaryComplex _ _ _ (Classical.decEq _) 3 T.piece.complex).space
      · refine Or.inr ?_
        rw [hpP x hxP, hfBfix _ (hinvmap hxP) hmem]
        exact hright hxP
      · refine Or.inl ?_
        rw [hpP x hxP]
        exact interior_mono hPK
          ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT
            (hfmap (hinvmap hxP))).mpr hmem)
    · exact Or.inr (hpout x hxP)
  · intro x hx
    have hxP : x ∈ P := hfrP (hAfr hx)
    have hxA' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ A' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hpP x hxP]
    exact interior_mono hPK
      ((T.piece.mem_interior_iff_not_mem_boundaryComplex_space hT
        (hfmap (hinvmap hxP))).mpr (hfA _ hxA'))
  · intro x hx
    have hxP : x ∈ P := interior_subset (hCint hx)
    have hxC' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ C' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hpP x hxP]
    have hfix : f (Function.invFunOn T.piece.map T.piece.complex.space x) =
        Function.invFunOn T.piece.map T.piece.complex.space x := hfC hxC'
    rw [hfix]
    exact hright hxP
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hqP x hxP]
      exact hPK (hbij.mapsTo (hf'map (hinvmap hxP)))
    · rw [hqout x hxP]
      exact hx
  · intro x hx
    have hxP : x ∈ P := interior_subset (hCint hx)
    have hxC' : Function.invFunOn T.piece.map T.piece.complex.space x ∈ C' :=
      ⟨hinvmap hxP, by rw [mem_preimage, hright hxP]; exact hx⟩
    rw [hqP x hxP]
    have hfix : f' (Function.invFunOn T.piece.map T.piece.complex.space x) =
        Function.invFunOn T.piece.map T.piece.complex.space x := hf'C hxC'
    rw [hfix]
    exact hright hxP
  · intro x hx
    by_cases hxP : x ∈ P
    · have hfx : T.piece.map (f (Function.invFunOn T.piece.map T.piece.complex.space x)) ∈ P :=
        hbij.mapsTo (hfmap (hinvmap hxP))
      rw [hpP x hxP, hqP _ hfx, hleft (hfmap (hinvmap hxP)), hfinv (hinvmap hxP)]
      exact hright hxP
    · rw [hpout x hxP, hqout x hxP]
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [hpP x hxP]
      have hd := hfdist _ (hinvmap hxP)
      simp only [Function.comp_apply] at hd
      rw [hright hxP] at hd
      exact hd.trans_le (hεle x hxP)
    · rw [hpout x hxP]
      simpa using hδpos x hx

end Manifold

end DifferentialGeometry.Topology.PiecewiseLinear
end StageInwardPush

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isPLOn_injOn_leftInvOn_dist_lt
    {K : Set M₁} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K)
    {h : M₁ → M₂} (hh : ContinuousOn h K) {ψ : M₁ → ℝ} (hψ : ContinuousOn ψ K)
    (hψpos : ∀ x ∈ K, 0 < ψ x) :
    ∃ p q : M₁ → M₁, ∃ W : Set M₁, IsOpen W ∧ W ⊆ interior K ∧ MapsTo p K W ∧
      IsPLOn 3 3 p K ∧ InjOn p K ∧ IsPLOn 3 3 q W ∧ MapsTo q W K ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < ψ x := by
  classical
  have : LocallyCompactSpace M₁ :=
    ChartedSpace.locallyCompactSpace (H := EuclideanSpace ℝ (Fin 3)) (M := M₁)
  have : Nonempty ((M₁ → M₁) × (M₁ → M₁) × Set M₁ × Set M₁) := ⟨(id, id, ∅, ∅)⟩
  obtain ⟨T, -⟩ := id hK
  obtain ⟨N, hN0, hNsucc⟩ :
      ∃ N : ℕ → Set M₁, N 0 = ∅ ∧ ∀ j, N (j + 1) = T.N j :=
    ⟨fun i => Nat.rec ∅ (fun j _ => T.N j) i, rfl, fun _ => rfl⟩
  have hNc : ∀ i, IsCompact (N i) := by
    intro i
    cases i with
    | zero => rw [hN0]; exact isCompact_empty
    | succ j => rw [hNsucc]; exact T.isCompact j
  have hNK : ∀ i, N i ⊆ K := by
    intro i
    cases i with
    | zero => rw [hN0]; exact empty_subset _
    | succ j => rw [hNsucc]; exact T.subset j
  have hNmono : Monotone N := by
    refine monotone_nat_of_le_succ fun i => ?_
    cases i with
    | zero => rw [hN0]; exact empty_subset _
    | succ j => rw [hNsucc, hNsucc]; exact T.monotone (Nat.le_succ j)
  have hNcover : ∀ x ∈ K, ∃ i, x ∈ N i := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (T.iUnion_eq.symm ▸ hx)
    exact ⟨j + 1, by rw [hNsucc]; exact hj⟩
  have hNnhds : ∀ i, ∀ x ∈ N i, N (i + 1) ∈ 𝓝[K] x := by
    intro i x hx
    cases i with
    | zero => rw [hN0] at hx; exact absurd hx (notMem_empty x)
    | succ j =>
      rw [hNsucc] at hx
      rw [hNsucc]
      exact T.subset_nhdsWithin j x hx
  obtain ⟨Inv, hInv⟩ :
      ∃ Inv : ℕ → ((M₁ → M₁) × (M₁ → M₁) × Set M₁ × Set M₁) → Prop, ∀ i d, Inv i d ↔
        IsPLOn 3 3 d.1 K ∧ InjOn d.1 K ∧ MapsTo d.1 K K ∧ IsPLOn 3 3 d.2.1 K ∧
          MapsTo d.2.1 K K ∧ LeftInvOn d.2.1 d.1 K ∧ IsCompact d.2.2.1 ∧
          d.2.2.1 ⊆ interior K ∧ MapsTo d.1 (N i) (interior d.2.2.1) ∧ IsCompact d.2.2.2 ∧
          d.2.2.2 ⊆ interior K ∧ d.2.2.1 ⊆ d.2.2.2 ∧
          (∀ x ∈ K, dist (h (d.1 x)) (h x) ≤ (1 - (1 / 2 : ℝ) ^ i) * ψ x) ∧
          ∀ x ∈ K, ψ (d.1 x) ≤ (2 - (1 / 2 : ℝ) ^ i) * ψ x :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hbase : Inv 0 ((id, id, ∅, ∅) : (M₁ → M₁) × (M₁ → M₁) × Set M₁ × Set M₁) := by
    refine (hInv 0 _).mpr ⟨hK.isPLOn_id, injOn_id K, mapsTo_id K, hK.isPLOn_id, mapsTo_id K,
      fun _ _ => rfl, isCompact_empty, empty_subset _, ?_, isCompact_empty, empty_subset _,
      Subset.rfl, fun x _ => ?_, fun x _ => ?_⟩
    · rw [hN0]
      intro x hx
      exact absurd hx (notMem_empty x)
    · change dist (h x) (h x) ≤ (1 - (1 / 2 : ℝ) ^ 0) * ψ x
      rw [dist_self, pow_zero]
      norm_num
    · change ψ x ≤ (2 - (1 / 2 : ℝ) ^ 0) * ψ x
      rw [pow_zero]
      norm_num
  have hstep : ∀ (i : ℕ) (d : (M₁ → M₁) × (M₁ → M₁) × Set M₁ × Set M₁), Inv i d →
      ∃ d', Inv (i + 1) d' ∧ (∀ x ∈ K, d.1 x ∈ d.2.2.2 → d'.1 x = d.1 x) ∧
        (∀ y ∈ d.2.2.2, d'.2.1 y = d.2.1 y) ∧ d.2.2.2 ⊆ d'.2.2.2 := by
    intro i d hd
    obtain ⟨hPpl, hPinj, hPmap, hQpl, hQmap, hQP, -, -, -, hCc, hCint, -, hdist, hpsi⟩ :=
      (hInv i d).mp hd
    have hr0 : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
    have hrsucc : (1 / 2 : ℝ) ^ (i + 1) = (1 / 2 : ℝ) ^ i / 2 := by rw [pow_succ]; ring
    have hPcont : ContinuousOn d.1 (N (i + 1)) := hPpl.continuousOn.mono (hNK (i + 1))
    have hAc : IsCompact (d.1 '' N (i + 1) \ interior K) :=
      ((hNc (i + 1)).image_of_continuousOn hPcont).diff isOpen_interior
    have hAK : d.1 '' N (i + 1) \ interior K ⊆ K \ interior K := by
      rintro x ⟨⟨y, hy, rfl⟩, hxint⟩
      exact ⟨hPmap (hNK (i + 1) hy), hxint⟩
    obtain ⟨p, q, hppl, hpinj, hpmap, hpdich, hpA, hpC, hqpl, hqmap, hqC, hqp, hpdist⟩ :=
      hK.exists_isPLOn_stage_inward_dist_lt hAc hCc hAK hCint
        (h := fun x => (h x, ψ x)) (hh.prodMk hψ)
        (δ := fun w => (1 / 2 : ℝ) ^ i / 4 * ψ w) (continuousOn_const.mul hψ)
        (fun x hx => mul_pos (by positivity) (hψpos x hx))
    have hP'int : (p ∘ d.1) '' N (i + 1) ⊆ interior K := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hmem : d.1 x ∈ interior K
      · rcases hpdich (d.1 x) (hPmap (hNK (i + 1) hx)) with hc | hc
        · exact hc
        · rw [Function.comp_apply, hc]
          exact hmem
      · exact hpA (d.1 x) ⟨⟨x, hx, rfl⟩, hmem⟩
    have hP'cont : ContinuousOn (p ∘ d.1) (N (i + 1)) :=
      hppl.continuousOn.comp hPcont (hPmap.mono (hNK (i + 1)) Subset.rfl)
    obtain ⟨L, hLc, hLnb, hLK⟩ :=
      exists_compact_between ((hNc (i + 1)).image_of_continuousOn hP'cont) isOpen_interior hP'int
    refine ⟨(p ∘ d.1, d.2.1 ∘ q, L, d.2.2.2 ∪ L), (hInv (i + 1) _).mpr
      ⟨hppl.comp_of_mapsTo hPpl hPmap, hpinj.comp hPinj hPmap, hpmap.comp hPmap,
        hQpl.comp_of_mapsTo hqpl hqmap, hQmap.comp hqmap, ?_, hLc, hLK,
        fun x hx => hLnb ⟨x, hx, rfl⟩, hCc.union hLc, union_subset hCint hLK,
        subset_union_right, ?_, ?_⟩,
      fun x _ hmem => hpC hmem, fun y hmem => congrArg d.2.1 (hqC hmem), subset_union_left⟩
    · intro x hx
      change d.2.1 (q (p (d.1 x))) = x
      rw [hqp (hPmap hx), hQP hx]
    · intro x hx
      change dist (h (p (d.1 x))) (h x) ≤ (1 - (1 / 2 : ℝ) ^ (i + 1)) * ψ x
      have hxK : d.1 x ∈ K := hPmap hx
      have hψx : 0 < ψ x := hψpos x hx
      have hpr : dist ((h (p (d.1 x)), ψ (p (d.1 x))) : M₂ × ℝ) (h (d.1 x), ψ (d.1 x)) <
          (1 / 2 : ℝ) ^ i / 4 * ψ (d.1 x) := hpdist (d.1 x) hxK
      have hprod : dist (h (p (d.1 x))) (h (d.1 x)) ≤
          dist ((h (p (d.1 x)), ψ (p (d.1 x))) : M₂ × ℝ) (h (d.1 x), ψ (d.1 x)) := by
        rw [Prod.dist_eq]
        exact le_max_left _ _
      have h1 : dist (h (p (d.1 x))) (h (d.1 x)) < (1 / 2 : ℝ) ^ i / 4 * ψ (d.1 x) :=
        lt_of_le_of_lt hprod hpr
      have h2 : dist (h (d.1 x)) (h x) ≤ (1 - (1 / 2 : ℝ) ^ i) * ψ x := hdist x hx
      have h3 : ψ (d.1 x) ≤ (2 - (1 / 2 : ℝ) ^ i) * ψ x := hpsi x hx
      have h4 : (1 / 2 : ℝ) ^ i / 4 * ψ (d.1 x) ≤
          (1 / 2 : ℝ) ^ i / 4 * ((2 - (1 / 2 : ℝ) ^ i) * ψ x) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : dist (h (p (d.1 x))) (h x) ≤
          dist (h (p (d.1 x))) (h (d.1 x)) + dist (h (d.1 x)) (h x) := dist_triangle _ _ _
      rw [hrsucc]
      nlinarith [mul_nonneg (mul_nonneg hr0.le hr0.le) hψx.le]
    · intro x hx
      change ψ (p (d.1 x)) ≤ (2 - (1 / 2 : ℝ) ^ (i + 1)) * ψ x
      have hxK : d.1 x ∈ K := hPmap hx
      have hψx : 0 < ψ x := hψpos x hx
      have hpr : dist ((h (p (d.1 x)), ψ (p (d.1 x))) : M₂ × ℝ) (h (d.1 x), ψ (d.1 x)) <
          (1 / 2 : ℝ) ^ i / 4 * ψ (d.1 x) := hpdist (d.1 x) hxK
      have hprod : dist (ψ (p (d.1 x))) (ψ (d.1 x)) ≤
          dist ((h (p (d.1 x)), ψ (p (d.1 x))) : M₂ × ℝ) (h (d.1 x), ψ (d.1 x)) := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      have h1 : ψ (p (d.1 x)) - ψ (d.1 x) < (1 / 2 : ℝ) ^ i / 4 * ψ (d.1 x) := by
        have habs := le_abs_self (ψ (p (d.1 x)) - ψ (d.1 x))
        rw [← Real.dist_eq] at habs
        linarith [lt_of_le_of_lt hprod hpr]
      have h3 : ψ (d.1 x) ≤ (2 - (1 / 2 : ℝ) ^ i) * ψ x := hpsi x hx
      have h4 : (1 + (1 / 2 : ℝ) ^ i / 4) * ψ (d.1 x) ≤
          (1 + (1 / 2 : ℝ) ^ i / 4) * ((2 - (1 / 2 : ℝ) ^ i) * ψ x) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      rw [hrsucc]
      nlinarith [mul_nonneg (mul_nonneg hr0.le hr0.le) hψx.le]
  choose! next hnextInv hnextP hnextQ hnextC using hstep
  obtain ⟨F, hF0, hFsucc⟩ :
      ∃ F : ℕ → (M₁ → M₁) × (M₁ → M₁) × Set M₁ × Set M₁,
        F 0 = (id, id, ∅, ∅) ∧ ∀ j, F (j + 1) = next j (F j) :=
    ⟨fun i => Nat.rec (id, id, ∅, ∅) (fun j dj => next j dj) i, rfl, fun _ => rfl⟩
  have hFinv : ∀ i, Inv i (F i) := by
    intro i
    induction i with
    | zero => rw [hF0]; exact hbase
    | succ j ih =>
      rw [hFsucc j]
      exact hnextInv j (F j) ih
  have hall := fun i => (hInv i (F i)).mp (hFinv i)
  have hLC : ∀ i, (F i).2.2.1 ⊆ (F i).2.2.2 := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hx, -⟩ := hall i
    exact hx
  have hPN : ∀ i, MapsTo (F i).1 (N i) (interior (F i).2.2.1) := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, -, hx, -⟩ := hall i
    exact hx
  have hCmono : ∀ i j, i ≤ j → (F i).2.2.2 ⊆ (F j).2.2.2 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Subset.rfl
    | succ k hk ih =>
      refine ih.trans ?_
      have hgrow := hnextC k (F k) (hFinv k)
      rwa [← hFsucc k] at hgrow
  have hPstab : ∀ i j, i ≤ j → EqOn (F j).1 (F i).1 (N i) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih =>
      intro x hx
      have hfix : (F (k + 1)).1 x = (F k).1 x := by
        have hmem : (F k).1 x ∈ (F k).2.2.2 := by
          rw [ih hx]
          exact hCmono i k hk (hLC i (interior_subset (hPN i hx)))
        have hlink := hnextP k (F k) (hFinv k) x (hNK i hx) hmem
        rwa [← hFsucc k] at hlink
      rw [hfix]
      exact ih hx
  have hQstab : ∀ i j, i ≤ j →
      EqOn (F j).2.1 (F i).2.1 (interior (F i).2.2.1) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ k hk ih =>
      intro y hy
      have hmem : y ∈ (F k).2.2.2 := hCmono i k hk (hLC i (interior_subset hy))
      have hlink := hnextQ k (F k) (hFinv k) y hmem
      rw [hFsucc k, hlink]
      exact ih hy
  have hGK : ∀ i, interior (F i).2.2.1 ⊆ K := by
    intro i
    obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hall i
    exact interior_subset.trans (hx.trans interior_subset)
  refine exists_isPLOn_injOn_leftInvOn_dist_lt_of_stage_family (N := N)
    (G := fun i => interior (F i).2.2.1) (P := fun i => (F i).1) (Q := fun i => (F i).2.1)
    hNmono hNK hNcover hNnhds (fun _ => isOpen_interior) ?_ hPN ?_ ?_ ?_ ?_ ?_ ?_ hPstab hQstab
  · intro i
    obtain ⟨-, -, -, -, -, -, -, hx, -⟩ := hall i
    exact interior_subset.trans hx
  · exact fun i => (hall i).1
  · exact fun i => (hall i).2.1
  · intro i
    obtain ⟨-, -, -, hx, -⟩ := hall i
    exact hx.mono_of_isOpen isOpen_interior (hGK i)
  · intro i
    obtain ⟨-, -, -, -, hx, -⟩ := hall i
    exact hx.mono_left (hGK i)
  · intro i
    obtain ⟨-, -, -, -, -, hx, -⟩ := hall i
    exact hx
  · intro i x hx
    have hxK : x ∈ K := hNK i hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hd, -⟩ := hall i
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ i := by positivity
    nlinarith [hd x hxK, mul_pos hpos (hψpos x hxK)]

end DifferentialGeometry.Topology.PiecewiseLinear

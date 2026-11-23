/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralBallTopology
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

@[expose] public section

section LocallyFiniteCollar

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem IsCombinatorialManifold.not_subsingleton_space {m : ℕ}
    {L : Geometry.SimplicialComplex ℝ E} (hL : IsCombinatorialManifold (m + 1) L)
    (hne : L.space.Nonempty) : ¬ L.space.Subsingleton := by
  intro hsub
  obtain ⟨q, hq⟩ := hne
  obtain ⟨s, hs, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hq
  obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
  have hvspace : v ∈ L.space :=
    L.convexHull_subset_space hs (subset_convexHull ℝ _ hv)
  have hvface : ({v} : Finset E) ∈ L.faces :=
    L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  obtain ⟨z, hz⟩ := (hL v hvface).nonempty
  obtain ⟨t, ht, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
  obtain ⟨htne, hvt, htins⟩ := (SimplicialComplex.mem_geometricLink_singleton L v t).mp ht
  obtain ⟨w, hw⟩ := htne
  have hwspace : w ∈ L.space :=
    L.convexHull_subset_space htins (subset_convexHull ℝ _ (Finset.mem_insert_of_mem hw))
  exact hvt (by rw [hsub hvspace hwspace]; exact hw)

open Classical in
theorem IsCombinatorialManifold.exists_mem_ne_of_mem_nhds {m : ℕ}
    {L : Geometry.SimplicialComplex ℝ E} (hL : IsCombinatorialManifold (m + 1) L) {z : E}
    (hz : z ∈ L.space) {U : Set E} (hU : U ∈ 𝓝 z) : ∃ y ∈ U ∩ L.space, y ≠ z := by
  obtain ⟨u, hune, hseg⟩ : ∃ u : E, u ≠ z ∧ segment ℝ z u ⊆ L.space := by
    obtain ⟨s, hs, hzs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hz
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    by_cases hvz : v = z
    · have hvface : ({v} : Finset E) ∈ L.faces :=
        L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      obtain ⟨p, hp⟩ := (hL v hvface).nonempty
      obtain ⟨t, ht, -⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hp
      obtain ⟨htne, hvt, htins⟩ := (SimplicialComplex.mem_geometricLink_singleton L v t).mp ht
      obtain ⟨w, hw⟩ := htne
      have hwv : w ≠ v := fun hwv => hvt (hwv ▸ hw)
      refine ⟨w, by rw [← hvz]; exact hwv, subset_trans ?_ (L.convexHull_subset_space htins)⟩
      refine (convex_convexHull ℝ _).segment_subset ?_ (subset_convexHull ℝ _ (by simp [hw]))
      rw [← hvz]
      exact subset_convexHull ℝ _ (by simp)
    · refine ⟨v, hvz, subset_trans ?_ (L.convexHull_subset_space hs)⟩
      exact (convex_convexHull ℝ _).segment_subset hzs (subset_convexHull ℝ _ hv)
  have hcont : Continuous fun a : ℝ => z + a • (u - z) := by
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hpre : (fun a : ℝ => z + a • (u - z)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  have hapos : 0 < min (ε / 2) 1 := lt_min (by positivity) one_pos
  have haU : z + min (ε / 2) 1 • (u - z) ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hapos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨z + min (ε / 2) 1 • (u - z), ⟨haU, hseg ?_⟩, ?_⟩
  · rw [segment_eq_image']
    exact ⟨min (ε / 2) 1, ⟨hapos.le, min_le_right _ _⟩, rfl⟩
  · intro heq
    rcases smul_eq_zero.mp (add_eq_left.mp heq) with hzero | hzero
    · exact hapos.ne' hzero
    · exact hune (by rwa [sub_eq_zero] at hzero)

end Link

section LocalManifold

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

protected theorem IsPolyhedralManifold.not_subsingleton {k : ℕ} {S : Set X}
    (hS : IsPolyhedralManifold (n := n) (k + 1) S) (hne : S.Nonempty) : ¬ S.Subsingleton := by
  intro hsub
  obtain ⟨T, hT⟩ := hS
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, hz, -⟩ := T.piece.bijOn.surjOn hy
  refine hT.not_subsingleton_space ⟨z, hz⟩ ?_
  intro u hu v hv
  exact T.piece.bijOn.injOn hu hv (hsub (T.piece.bijOn.mapsTo hu) (T.piece.bijOn.mapsTo hv))

theorem IsPolyhedralManifold.exists_mem_ne_of_mem_nhds {k : ℕ} {S : Set X}
    (hS : IsPolyhedralManifold (n := n) (k + 1) S) {x : X} (hx : x ∈ S) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U ∩ S, y ≠ x := by
  obtain ⟨T, hT⟩ := hS
  obtain ⟨z, hz, hzx⟩ := T.piece.bijOn.surjOn hx
  have hUz : U ∈ 𝓝 (T.piece.map z) := by rw [hzx]; exact hU
  have hpre : T.piece.map ⁻¹' U ∈ 𝓝[T.piece.complex.space] z :=
    (T.piece.continuousOn.continuousWithinAt hz).preimage_mem_nhdsWithin hUz
  obtain ⟨V, hV, hzV, hVsub⟩ := mem_nhdsWithin.mp hpre
  obtain ⟨y, hy, hyz⟩ := hT.exists_mem_ne_of_mem_nhds hz (hV.mem_nhds hzV)
  refine ⟨T.piece.map y, ⟨hVsub ⟨hy.1, hy.2⟩, T.piece.bijOn.mapsTo hy.2⟩, ?_⟩
  intro heq
  exact hyz (T.piece.bijOn.injOn hy.2 hz (heq.trans hzx.symm))

def IsLocallyPolyhedralManifold (m : ℕ) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ P : Set X,
    IsPolyhedralManifold (n := n) m P ∧ O ∩ S = O ∩ P

theorem IsPolyhedralManifold.isLocallyPolyhedralManifold {m : ℕ} {S : Set X}
    (hS : IsPolyhedralManifold (n := n) m S) : IsLocallyPolyhedralManifold (n := n) m S :=
  fun x _ => ⟨univ, isOpen_univ, mem_univ x, S, hS, rfl⟩

theorem IsLocallyPolyhedralManifold.not_isolated {k : ℕ} {S : Set X}
    (hS : IsLocallyPolyhedralManifold (n := n) (k + 1) S) {x : X} (hx : x ∈ S) {U : Set X}
    (hU : U ∈ 𝓝 x) : ∃ y ∈ U ∩ S, y ≠ x := by
  obtain ⟨O, hO, hxO, P, hP, heq⟩ := hS x hx
  have hxP : x ∈ P := (heq.subset ⟨hxO, hx⟩).2
  obtain ⟨y, hy, hyx⟩ :=
    hP.exists_mem_ne_of_mem_nhds hxP (Filter.inter_mem hU (hO.mem_nhds hxO))
  exact ⟨y, ⟨hy.1.1, (heq.symm.subset ⟨hy.1.2, hy.2⟩).2⟩, hyx⟩

end LocalManifold

section RelativeBoundary

theorem inter_frontier_eq_sdiff_interior {Y : Type*} [TopologicalSpace Y] (K : Set Y) :
    K ∩ frontier K = K \ interior K := by
  ext y
  constructor
  · rintro ⟨hy, -, hyi⟩
    exact ⟨hy, hyi⟩
  · rintro ⟨hy, hyi⟩
    exact ⟨hy, subset_closure hy, hyi⟩

theorem inter_interior_eq_of_inter_eq {Y : Type*} [TopologicalSpace Y] {O A B : Set Y}
    (hO : IsOpen O) (h : O ∩ A = O ∩ B) : O ∩ interior A = O ∩ interior B := by
  have key : ∀ C D : Set Y, O ∩ C = O ∩ D → O ∩ interior C ⊆ O ∩ interior D := by
    intro C D hCD
    refine subset_inter inter_subset_left (interior_maximal ?_ (hO.inter isOpen_interior))
    intro y hy
    have hyC : y ∈ O ∩ C := ⟨hy.1, interior_subset hy.2⟩
    rw [hCD] at hyC
    exact hyC.2
  exact Subset.antisymm (key A B h) (key B A h.symm)

end RelativeBoundary

section Frontier

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

open Classical in
theorem IsPolyhedralManifoldWithBoundary.isPolyhedralManifold_frontier {P : Set X}
    (hP : IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P) :
    IsPolyhedralManifold (n := m + 1) m (frontier P) := by
  classical
  obtain ⟨T, hT⟩ := hP
  let _ : DecidableEq (EuclideanSpace ℝ (Fin T.ambientDim)) := Classical.decEq _
  have _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  rw [T.piece.frontier_eq_image_boundaryComplex hT]
  refine isPolyhedralManifold_of_pieceIn
    (T.piece.restrict (boundaryComplex (m + 1) T.piece.complex)
      (boundaryComplex_faces_subset (m + 1) T.piece.complex)) ?_
  simpa only [PLPieceIn.restrict_complex] using
    isCombinatorialManifold_boundaryComplex T.piece.complex hT

omit [T2Space X] in
theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isOpen_inter_eq {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) {x : X}
    (hx : x ∈ K) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ P : Set X,
      IsPolyhedralManifoldWithBoundary (n := m + 1) (m + 1) P ∧ P ⊆ K ∧
        O ∩ K = O ∩ P := by
  obtain ⟨T, hT⟩ := hK
  have hxU : x ∈ ⋃ i, T.N i := by rw [T.iUnion_eq]; exact hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp (T.subset_nhdsWithin i x hi)
  refine ⟨O, hO, hxO, T.N (i + 1), ⟨T.piece (i + 1), hT (i + 1)⟩, T.subset (i + 1), ?_⟩
  exact Subset.antisymm (fun y hy => ⟨hy.1, hOsub hy⟩)
    (fun y hy => ⟨hy.1, T.subset (i + 1) hy.2⟩)

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.exists_isOpen_inter_sdiff_interior_eq
    {K : Set X} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K)
    {x : X} (hx : x ∈ K) :
    ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∃ S : Set X, IsPolyhedralManifold (n := m + 1) m S ∧
      O ∩ (K \ interior K) = O ∩ S := by
  obtain ⟨O, hO, hxO, P, hP, -, hOP⟩ := hK.exists_isOpen_inter_eq hx
  refine ⟨O, hO, hxO, frontier P, hP.isPolyhedralManifold_frontier, ?_⟩
  have hint := inter_interior_eq_of_inter_eq hO hOP
  have hKP : ∀ y ∈ O, (y ∈ K ↔ y ∈ P) := fun y hy =>
    ⟨fun hyK => (hOP.subset ⟨hy, hyK⟩).2, fun hyP => (hOP.symm.subset ⟨hy, hyP⟩).2⟩
  have hIP : ∀ y ∈ O, (y ∈ interior K ↔ y ∈ interior P) := fun y hy =>
    ⟨fun hyK => (hint.subset ⟨hy, hyK⟩).2, fun hyP => (hint.symm.subset ⟨hy, hyP⟩).2⟩
  rw [hP.isCompact.isClosed.frontier_eq]
  ext y
  simp only [mem_inter_iff, mem_sdiff]
  constructor
  · rintro ⟨hyO, hyK, hyni⟩
    exact ⟨hyO, (hKP y hyO).mp hyK, fun hyi => hyni ((hIP y hyO).mpr hyi)⟩
  · rintro ⟨hyO, hyP, hyni⟩
    exact ⟨hyO, (hKP y hyO).mpr hyP, fun hyi => hyni ((hIP y hyO).mp hyi)⟩

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.isLocallyPolyhedralManifold_sdiff_interior
    {K : Set X} (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) :
    IsLocallyPolyhedralManifold (n := m + 1) m (K \ interior K) :=
  fun _ hx => hK.exists_isOpen_inter_sdiff_interior_eq hx.1

end Frontier

section Witnesses

theorem exists_isLocallyFinitePolyhedralManifoldWithBoundary_sdiff_interior_nonempty :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K ∧ (frontier K).Nonempty ∧
        (K \ interior K).Nonempty ∧ frontier K = K \ interior K ∧
        IsPolyhedralManifold (n := 3) 2 (frontier K) ∧
        IsLocallyPolyhedralManifold (n := 3) 2 (K \ interior K) := by
  obtain ⟨K, hK, hfr⟩ := exists_isPolyhedralManifoldWithBoundary_frontier_nonempty
  have hcl : IsClosed K := hK.isCompact.isClosed
  have hlf := hK.isLocallyFinite
  refine ⟨K, hlf, hfr, ?_, hcl.frontier_eq, hK.isPolyhedralManifold_frontier (m := 2),
    hlf.isLocallyPolyhedralManifold_sdiff_interior (m := 2)⟩
  rw [← hcl.frontier_eq]
  exact hfr

theorem exists_isLocallyFinitePolyhedralManifoldWithBoundary_frontier_point :
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      IsLocallyFinitePolyhedralManifoldWithBoundary (n := 3) 3 K ∧ (frontier K).Nonempty ∧
        Disjoint (frontier K) K ∧ K \ interior K = ∅ ∧
        ¬ IsPolyhedralManifold (n := 3) 2 (frontier K) ∧
        ¬ IsLocallyPolyhedralManifold (n := 3) 2 (frontier K) := by
  have hint : interior ({0} : Set (EuclideanSpace ℝ (Fin 3))) = ∅ := interior_singleton 0
  have hfr : frontier (({0} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ) = {0} := by
    rw [frontier_compl, isClosed_singleton.frontier_eq, hint, sdiff_empty]
  refine ⟨({0} : Set (EuclideanSpace ℝ (Fin 3)))ᶜ,
    isLocallyFinitePolyhedralManifoldWithBoundary_of_isOpen (m := 2) isOpen_compl_singleton,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr]
    exact singleton_nonempty 0
  · rw [hfr]
    exact disjoint_compl_right
  · rw [isOpen_compl_singleton.interior_eq, sdiff_self]
  · rw [hfr]
    intro h
    exact h.not_subsingleton (singleton_nonempty 0) subsingleton_singleton
  · rw [hfr]
    intro h
    obtain ⟨y, hy, hyne⟩ := h.not_isolated (x := 0) rfl (U := univ) Filter.univ_mem
    exact hyne hy.2

end Witnesses

end DifferentialGeometry.Topology.PiecewiseLinear
end LocallyFiniteCollar

section LocallyFiniteLocalModel

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section LocalModel

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

theorem isPLWithinAt_congr_of_isOpen_inter_eq {f : M → N} {K P O : Set M} {x : M}
    (hO : IsOpen O) (hx : x ∈ O) (hKP : O ∩ K = O ∩ P) :
    IsPLWithinAt n m f K x ↔ IsPLWithinAt n m f P x := by
  refine piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_set ?_
  filter_upwards [hO.mem_nhds hx] with z hz
  apply propext
  exact ⟨fun hzK => (hKP.subset ⟨hz, hzK⟩).2, fun hzP => (hKP.symm.subset ⟨hz, hzP⟩).2⟩

theorem isPLOn_of_forall_exists_isOpen_inter_eq {f : M → N} {K : Set M}
    (hloc : ∀ x ∈ K, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ P : Set M, O ∩ K = O ∩ P ∧
      IsPLWithinAt n m f P x) : IsPLOn n m f K := by
  intro x hx
  obtain ⟨O, hO, hxO, P, hOP, hf⟩ := hloc x hx
  exact (isPLWithinAt_congr_of_isOpen_inter_eq hO hxO hOP).mpr hf

end LocalModel

section Identity

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem PLPiece.isPLOn_id {Y : Set X} (T : PLPiece n X Y) : IsPLOn n n (id : X → X) Y := by
  classical
  have _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  have hid : IsPiecewiseAffineOn (id : EuclideanSpace ℝ (Fin T.ambientDim) →
      EuclideanSpace ℝ (Fin T.ambientDim)) T.piece.complex.space :=
    (isPolyhedron_space T.piece.complex).isPLHomeomorphOn_id.isPiecewiseAffineOn
  have hw : IsPLOn T.ambientDim n (T.piece.map ∘ id) T.piece.complex.space :=
    T.piece.isPLOn_comp hid (mapsTo_id _)
  refine T.piece.isPLOn_of_eqOn_comp_invFunOn hw fun y hy => ?_
  exact (T.piece.bijOn.invOn_invFunOn.2 hy).symm

theorem IsPolyhedralManifoldWithBoundary.isPLOn_id {m : ℕ} {P : Set X}
    (hP : IsPolyhedralManifoldWithBoundary (n := n) m P) : IsPLOn n n (id : X → X) P := by
  obtain ⟨T, -⟩ := hP
  exact T.isPLOn_id

end Identity

section LocallyFinite

variable {m : ℕ} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) X]

theorem IsLocallyFinitePolyhedralManifoldWithBoundary.isPLOn_id {K : Set X}
    (hK : IsLocallyFinitePolyhedralManifoldWithBoundary (n := m + 1) (m + 1) K) :
    IsPLOn (m + 1) (m + 1) (id : X → X) K := by
  refine isPLOn_of_forall_exists_isOpen_inter_eq fun x hx => ?_
  obtain ⟨O, hO, hxO, P, hP, -, hOP⟩ := hK.exists_isOpen_inter_eq hx
  exact ⟨O, hO, hxO, P, hOP, hP.isPLOn_id x (hOP.subset ⟨hxO, hx⟩).2⟩

end LocallyFinite

end DifferentialGeometry.Topology.PiecewiseLinear
end LocallyFiniteLocalModel

section LocallyFiniteSeparatingNeighborhoods

open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isOpen_inter_subset_interior_of_locallyFinite {X ι : Type*} [MetricSpace X]
    {A : ι → Set X} (hA : ∀ i, IsClosed (A i)) (hloc : LocallyFinite A) {Z : Set X}
    (hAZ : ∀ i j, i ≠ j → A i ∩ A j ⊆ interior Z) {G : ι → Set X} (hG : ∀ i, IsOpen (G i))
    (hAG : ∀ i, A i ⊆ G i) :
    ∃ W : ι → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, A i ⊆ W i) ∧ (∀ i, W i ⊆ G i) ∧
      ∀ i j, i ≠ j → W i ∩ W j ⊆ interior Z := by
  classical
  let E : ι → Set X := fun i => A i \ interior Z
  have hEc : ∀ i, IsClosed (E i) := fun i => (hA i).sdiff isOpen_interior
  have hEloc : LocallyFinite E := hloc.subset fun i => sdiff_subset
  let F : ι → Set X := fun i => ⋃ j : {j // j ≠ i}, E j
  have hFc : ∀ i, IsClosed (F i) := fun i =>
    (hEloc.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hEc j
  have hEF : ∀ i j, j ≠ i → E j ⊆ F i := fun i j hji =>
    subset_iUnion (fun j : {j // j ≠ i} => E j) ⟨j, hji⟩
  have hdisj : ∀ i, Disjoint (E i) (F i) := by
    intro i
    rw [Set.disjoint_left]
    intro x hxi hxF
    obtain ⟨⟨j, hji⟩, hxj⟩ := mem_iUnion.mp hxF
    exact hxi.2 (hAZ i j hji.symm ⟨hxi.1, hxj.1⟩)
  let O : ι → Set X := fun i =>
    if (E i).Nonempty then
      (if (F i).Nonempty then {x | infDist x (E i) < infDist x (F i)} else univ)
    else ∅
  have hOo : ∀ i, IsOpen (O i) := by
    intro i
    simp only [O]
    split_ifs
    · exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)
    · exact isOpen_univ
    · exact isOpen_empty
  have hEO : ∀ i, E i ⊆ O i := by
    intro i x hx
    have hne : (E i).Nonempty := ⟨x, hx⟩
    simp only [O, ite_eq_left hne]
    split_ifs with hF
    · change infDist x (E i) < infDist x (F i)
      rw [infDist_zero_of_mem hx]
      apply (infDist_pos_iff_notMem_closure hF).mp
      rw [(hFc i).closure_eq]
      exact Set.disjoint_left.mp (hdisj i) hx
    · exact mem_univ x
  have hOO : ∀ i j, i ≠ j → ∀ x, x ∈ O i → x ∉ O j := by
    intro i j hij x hi hj
    by_cases hEi : (E i).Nonempty
    · by_cases hEj : (E j).Nonempty
      · have hFi : (F i).Nonempty := hEj.mono (hEF i j hij.symm)
        have hFj : (F j).Nonempty := hEi.mono (hEF j i hij)
        simp only [O, ite_eq_left hEi, ite_eq_left hFi] at hi
        simp only [O, ite_eq_left hEj, ite_eq_left hFj] at hj
        have h1 : infDist x (F i) ≤ infDist x (E j) :=
          infDist_le_infDist_of_subset (hEF i j hij.symm) hEj
        have h2 : infDist x (F j) ≤ infDist x (E i) :=
          infDist_le_infDist_of_subset (hEF j i hij) hEi
        have hi' : infDist x (E i) < infDist x (F i) := hi
        have hj' : infDist x (E j) < infDist x (F j) := hj
        linarith
      · simp only [O, ite_eq_right hEj] at hj
        exact hj
    · simp only [O, ite_eq_right hEi] at hi
      exact hi
  refine ⟨fun i => (O i ∪ interior Z) ∩ G i,
    fun i => ((hOo i).union isOpen_interior).inter (hG i), fun i x hx => ⟨?_, hAG i hx⟩,
    fun i => inter_subset_right, ?_⟩
  · by_cases hxZ : x ∈ interior Z
    · exact Or.inr hxZ
    · exact Or.inl (hEO i ⟨hx, hxZ⟩)
  · rintro i j hij x ⟨⟨hi | hi, -⟩, ⟨hj | hj, -⟩⟩
    · exact absurd hj (hOO i j hij x hi)
    · exact hj
    · exact hi
    · exact hi

end DifferentialGeometry.Topology.PiecewiseLinear
end LocallyFiniteSeparatingNeighborhoods

section LocallyFiniteSeparationScales

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_separation_scales_of_locallyFinite {X ι : Type*} [MetricSpace X]
    {A : ι → Set X} (hA : ∀ i, IsCompact (A i)) (hlf : LocallyFinite A)
    {cap : ι → ℝ} (hcap : ∀ i, 0 < cap i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i j, Disjoint (A i) (A j) → ∀ x ∈ A i, ∀ y ∈ A j,
        ε i + ε j < dist x y := by
  classical
  let F : ι → Set X := fun i => ⋃ j : {j // Disjoint (A i) (A j)}, A j
  have hFc : ∀ i, IsClosed (F i) := fun i =>
    (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => (hA j).isClosed
  have hAF : ∀ i, Disjoint (A i) (F i) := by
    intro i
    refine Set.disjoint_left.mpr ?_
    intro x hx hxF
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxF
    exact Set.disjoint_left.mp j.2 hx hj
  have hsep : ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A i, ∀ y ∈ F i, r < dist x y := by
    intro i
    obtain ⟨r, hr, hdist⟩ := Metric.exists_pos_forall_lt_edist (hA i) (hFc i) (hAF i)
    refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
    have hd := hdist x hx y hy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hd
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg).mp hd
  choose r hr hdist using hsep
  refine ⟨fun i => min (cap i / 2) (r i / 3), fun i =>
    lt_min (by linarith [hcap i]) (by linarith [hr i]), fun i => ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt (by linarith [hcap i])
  · intro i j hij x hx y hy
    have hxy := hdist i x hx y (mem_iUnion.mpr ⟨⟨j, hij⟩, hy⟩)
    have hyx := hdist j y hy x (mem_iUnion.mpr ⟨⟨i, hij.symm⟩, hx⟩)
    rw [dist_comm y x] at hyx
    have hi := min_le_right (cap i / 2) (r i / 3)
    have hj := min_le_right (cap j / 2) (r j / 3)
    linarith [hr i]

theorem exists_separation_scales_of_locallyFinite_on {X ι : Type*} [MetricSpace X]
    {Ω : Set X} {A : ι → Set X} (hA : ∀ i, IsCompact (A i))
    (hAΩ : ∀ i, A i ⊆ Ω)
    (hlf : LocallyFinite fun i => (Subtype.val : Ω → X) ⁻¹' A i)
    {cap : ι → ℝ} (hcap : ∀ i, 0 < cap i) :
    ∃ ε : ι → ℝ, (∀ i, 0 < ε i) ∧ (∀ i, ε i < cap i) ∧
      ∀ i j, Disjoint (A i) (A j) → ∀ x ∈ A i, ∀ y ∈ A j,
        ε i + ε j < dist x y := by
  have hcompact : ∀ i, IsCompact ((Subtype.val : Ω → X) ⁻¹' A i) := by
    intro i
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' (hA i)
      (by simpa only [Subtype.range_coe] using hAΩ i)
  obtain ⟨ε, hε, hεcap, hsep⟩ := exists_separation_scales_of_locallyFinite hcompact hlf hcap
  refine ⟨ε, hε, hεcap, ?_⟩
  intro i j hij x hx y hy
  exact hsep i j (hij.preimage Subtype.val) ⟨x, hAΩ i hx⟩ hx ⟨y, hAΩ j hy⟩ hy

end DifferentialGeometry.Topology.PiecewiseLinear
end LocallyFiniteSeparationScales

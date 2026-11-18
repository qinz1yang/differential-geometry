module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open Set

universe u

section

variable {X : Type*} [TopologicalSpace X]

theorem connectedComponentIn_inter_connectedComponentIn {A B : Set X} (hBA : B ⊆ A)
    (x : X) :
    connectedComponentIn (connectedComponentIn A x ∩ B) x = connectedComponentIn B x := by
  apply le_antisymm (connectedComponentIn_mono x inter_subset_right)
  by_cases hx : x ∈ B
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
    exact subset_inter (connectedComponentIn_mono x hBA) (connectedComponentIn_subset B x)
  · rw [connectedComponentIn_eq_empty hx]
    exact empty_subset _

theorem image_connectedComponentIn_preimage_connectedComponentIn {A B : Set X}
    (hBA : B ⊆ A) {x : X} (hx : x ∈ B) :
    Subtype.val '' connectedComponentIn
      (Subtype.val ⁻¹' B : Set (connectedComponentIn A x))
      ⟨x, mem_connectedComponentIn (hBA hx)⟩ = connectedComponentIn B x := by
  let C := connectedComponentIn A x
  let y : C := ⟨x, mem_connectedComponentIn (hBA hx)⟩
  change Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' B : Set C) y = _
  have hsub : connectedComponentIn B x ⊆ C := connectedComponentIn_mono x hBA
  have himage : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn B x : Set C) =
      connectedComponentIn B x := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hsub]
  apply le_antisymm
  · apply isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
      |>.subset_connectedComponentIn
        (mem_image_of_mem Subtype.val (mem_connectedComponentIn hx))
    rintro z ⟨w, hw, rfl⟩
    exact (connectedComponentIn_subset (Subtype.val ⁻¹' B : Set C) y) hw
  · rw [← himage]
    apply image_mono
    have hp : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn B x : Set C) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himage.symm ▸ isPreconnected_connectedComponentIn)
    exact hp.subset_connectedComponentIn (mem_connectedComponentIn hx)
      (preimage_mono (connectedComponentIn_subset B x))

end

noncomputable section

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {U : Set X} {x : X} (hx : x ∈ U)

def connectedComponentHomeomorphConnectedComponentIn :
    connectedComponent (⟨x, hx⟩ : U) ≃ₜ connectedComponentIn U x :=
  (Topology.IsEmbedding.subtypeVal.homeomorphImage
    (connectedComponent (⟨x, hx⟩ : U))).trans
      (Homeomorph.setCongr (connectedComponentIn_eq_image hx).symm)

end DifferentialGeometry.Topology

theorem closure_connectedComponentIn_inter {X : Type*} [TopologicalSpace X]
    (U : Set X) (x : X) : closure (connectedComponentIn U x) ∩ U = connectedComponentIn U x := by
  by_cases hx : x ∈ U
  · rw [connectedComponentIn_eq_image hx]
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      have hmem : (⟨y, hyU⟩ : U) ∈ closure (connectedComponent (⟨x, hx⟩ : U)) := by
        rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
        exact hy
      rw [isClosed_connectedComponent.closure_eq] at hmem
      exact ⟨⟨y, hyU⟩, hmem, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨subset_closure (mem_image_of_mem Subtype.val hy), y.property⟩
  · rw [connectedComponentIn_eq_empty hx, closure_empty, empty_inter]

theorem IsPreconnected.subset_connectedComponentIn_pair
    {X : Type*} [TopologicalSpace X] {U A B : Set X} {p q : X}
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hp : ((A ∪ B) ∩ _root_.connectedComponentIn U p).Nonempty)
    (hq : ((A ∪ B) ∩ _root_.connectedComponentIn U q).Nonempty)
    (hne : _root_.connectedComponentIn U p ≠ _root_.connectedComponentIn U q) :
    (A ⊆ _root_.connectedComponentIn U p ∧ B ⊆ _root_.connectedComponentIn U q) ∨
      (A ⊆ _root_.connectedComponentIn U q ∧ B ⊆ _root_.connectedComponentIn U p) := by
  have hsub {C : Set X} (hC : IsPreconnected C) (hCU : C ⊆ U)
      {r z : X} (hzC : z ∈ C) (hzr : z ∈ _root_.connectedComponentIn U r) :
      C ⊆ _root_.connectedComponentIn U r := by
    rw [connectedComponentIn_eq hzr]
    exact hC.subset_connectedComponentIn hzC hCU
  obtain ⟨u, huAB, hup⟩ := hp
  obtain ⟨v, hvAB, hvq⟩ := hq
  rcases huAB with huA | huB
  · have hAp := hsub hA hAU huA hup
    rcases hvAB with hvA | hvB
    · exact False.elim (hne ((connectedComponentIn_eq (hAp hvA)).trans
        (connectedComponentIn_eq hvq).symm))
    · exact Or.inl ⟨hAp, hsub hB hBU hvB hvq⟩
  · have hBp := hsub hB hBU huB hup
    rcases hvAB with hvA | hvB
    · exact Or.inr ⟨hsub hA hAU hvA hvq, hBp⟩
    · exact False.elim (hne ((connectedComponentIn_eq (hBp hvB)).trans
        (connectedComponentIn_eq hvq).symm))

open scoped Topology in
theorem IsPreconnected.subset_connectedComponentIn_pair_of_mem_closure
    {X : Type*} [TopologicalSpace X] {U N A B : Set X} {x p q : X}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hxN : N ∈ 𝓝 x) (hcover : N ∩ U = A ∪ B)
    (hp : x ∈ closure (_root_.connectedComponentIn U p))
    (hq : x ∈ closure (_root_.connectedComponentIn U q))
    (hne : _root_.connectedComponentIn U p ≠ _root_.connectedComponentIn U q) :
    (A ⊆ _root_.connectedComponentIn U p ∧ B ⊆ _root_.connectedComponentIn U q) ∨
      (A ⊆ _root_.connectedComponentIn U q ∧ B ⊆ _root_.connectedComponentIn U p) := by
  have hAU : A ⊆ U := fun z hz => (hcover.symm.subset (Or.inl hz)).2
  have hBU : B ⊆ U := fun z hz => (hcover.symm.subset (Or.inr hz)).2
  obtain ⟨u, huN, hup⟩ := mem_closure_iff_nhds.mp hp N hxN
  obtain ⟨v, hvN, hvq⟩ := mem_closure_iff_nhds.mp hq N hxN
  exact hA.subset_connectedComponentIn_pair hB hAU hBU
    ⟨u, hcover.subset ⟨huN, connectedComponentIn_subset U p hup⟩, hup⟩
    ⟨v, hcover.subset ⟨hvN, connectedComponentIn_subset U q hvq⟩, hvq⟩ hne

theorem IsClosed.connectedComponentIn {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsClosed U) (x : X) : IsClosed (_root_.connectedComponentIn U x) := by
  by_cases hx : x ∈ U
  · apply isClosed_of_closure_subset
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset U x) hU)
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

theorem closure_connectedComponentIn_subset {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hV : IsClosed V) (hUV : U ⊆ V) (x : X) :
    closure (connectedComponentIn U x) ⊆ connectedComponentIn V x :=
  closure_minimal (connectedComponentIn_mono x hUV) (hV.connectedComponentIn x)

theorem ContinuousOn.mem_closure_connectedComponentIn_inter
    {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {a b : ℝ}
    (hγ : ContinuousOn γ (Icc a b)) (hab : a < b)
    {A W : Set X} (hA : MapsTo γ (Ioc a b) A) (hW : MapsTo γ (Ioo a b) W) :
    γ a ∈ closure (connectedComponentIn A (γ b) ∩ W) := by
  have hconn : IsPreconnected (γ '' Ioc a b) :=
    isPreconnected_Ioc.image γ (hγ.mono Ioc_subset_Icc_self)
  have hsub : γ '' Ioc a b ⊆ connectedComponentIn A (γ b) :=
    hconn.subset_connectedComponentIn (mem_image_of_mem γ ⟨hab, le_rfl⟩) hA.image_subset
  have ha : a ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  exact ((hγ a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self).mem_closure ha
    (fun t ht => ⟨hsub (mem_image_of_mem γ ⟨ht.1, ht.2.le⟩), hW ht⟩)

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X]

theorem eq_connectedComponentIn_of_closed_split {H Q F : Set X} (hHc : IsClosed H)
    (hQc : IsClosed Q) (hHQ : Disjoint H Q) (hH : IsPreconnected H) (hHF : H ⊆ F)
    (hF : F ⊆ H ∪ Q) {p : X} (hp : p ∈ H) : H = connectedComponentIn F p := by
  refine Subset.antisymm (hH.subset_connectedComponentIn hp hHF) ?_
  have hpc : IsPreconnected (connectedComponentIn F p) := isPreconnected_connectedComponentIn
  have hpF : p ∈ connectedComponentIn F p := mem_connectedComponentIn (hHF hp)
  have hsub : connectedComponentIn F p ⊆ F := connectedComponentIn_subset F p
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpc H Q hHc hQc (hsub.trans hF)
    (by rw [hHQ.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h hpF) (Set.disjoint_left.mp hHQ hp)

theorem connectedComponentIn_eq_of_closed_pair {Y : Type*} [TopologicalSpace Y]
    {A U V : Set Y} (hA : A = U ∪ V) (hUc : IsClosed U) (hVc : IsClosed V) (hd : Disjoint U V)
    (hU : IsConnected U) {x : Y} (hx : x ∈ U) : connectedComponentIn A x = U := by
  refine Subset.antisymm ?_
    (hU.isPreconnected.subset_connectedComponentIn hx (hA ▸ subset_union_left))
  have hxA : x ∈ A := hA ▸ Or.inl hx
  have hC := isPreconnected_connectedComponentIn (F := A) (x := x)
  have hsub : connectedComponentIn A x ⊆ U ∪ V := hA ▸ connectedComponentIn_subset A x
  have hdisj : connectedComponentIn A x ∩ (U ∩ V) = ∅ := by
    rw [Set.disjoint_iff_inter_eq_empty.mp hd]
    simp
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hC) U V hUc hVc hsub hdisj with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn hxA)) (Set.disjoint_left.mp hd hx)

theorem isPreconnected_of_homeomorph {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {s : Set X} (e : s ≃ₜ Y) : IsPreconnected s := by
  have h := isPreconnected_range (f := fun y : Y => ((e.symm y : s) : X))
    (continuous_subtype_val.comp e.symm.continuous)
  have hr : range (fun y : Y => ((e.symm y : s) : X)) = s := by
    ext x
    refine ⟨fun ⟨y, hy⟩ => hy ▸ (e.symm y).2, fun hx => ⟨e ⟨x, hx⟩, ?_⟩⟩
    simp
  rwa [hr] at h

theorem disjoint_pathComponentIn {M : Type u} [TopologicalSpace M] {O : Set M} {x y : M}
    (h : y ∉ pathComponentIn O x) : Disjoint (pathComponentIn O y) (pathComponentIn O x) := by
  rw [Set.disjoint_left]
  intro z hzy hzx
  have hy : y ∈ O := pathComponentIn_nonempty_iff.mp ⟨z, hzy⟩
  apply h
  rw [← pathComponentIn_congr hzx, pathComponentIn_congr hzy]
  exact mem_pathComponentIn_self hy

theorem isOpen_diff_pathComponentIn {M : Type u} [TopologicalSpace M] [LocallyPathConnectedSpace M]
    {O : Set M} (hO : IsOpen O) (x : M) : IsOpen (O \ pathComponentIn O x) := by
  refine isOpen_iff_forall_mem_open.mpr fun y hy => ?_
  refine ⟨pathComponentIn O y, fun z hz => ⟨pathComponentIn_subset hz, fun hzx => ?_⟩,
    hO.pathComponentIn y, mem_pathComponentIn_self hy.1⟩
  exact (disjoint_pathComponentIn hy.2).le_bot ⟨hz, hzx⟩

theorem isClopen_preimage_pathComponentIn {M : Type u} [TopologicalSpace M]
    [LocallyPathConnectedSpace M] {O : Set M} (hO : IsOpen O) (x : M) :
    IsClopen (Subtype.val ⁻¹' pathComponentIn O x : Set O) := by
  by_cases hx : x ∈ O
  · let _ : LocallyPathConnectedSpace O := hO.locallyPathConnectedSpace
    let xO : O := ⟨x, hx⟩
    have hpre : (Subtype.val ⁻¹' pathComponentIn O x : Set O) = pathComponent xO := by
      ext y
      change JoinedIn O x (y : M) ↔ Joined xO y
      exact joinedIn_iff_joined hx y.2
    rw [hpre]
    exact IsClopen.pathComponent xO
  · have hpre : (Subtype.val ⁻¹' pathComponentIn O x : Set O) = ∅ := by
      ext y
      change JoinedIn O x (y : M) ↔ False
      exact ⟨fun hy => hx hy.source_mem, False.elim⟩
    rw [hpre]
    exact isClopen_empty

end DifferentialGeometry.Topology

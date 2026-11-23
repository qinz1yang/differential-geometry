/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.IncidentEdges
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCombinatorialCycleTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Frame
public import DifferentialGeometry.Topology.PiecewiseLinear.SpineNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.TargetCells

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem interior_iUnion_subfamily_of_locallyFinite_at
    {ι X : Type*} [TopologicalSpace X] {D Q : ι → Set X} {P : ι → Prop} {x : X}
    (hDclosed : ∀ i, IsClosed (D i)) (hDQ : ∀ i, D i ⊆ Q i)
    (hfinite : ∃ V ∈ 𝓝 x, {i | (Q i ∩ V).Nonempty}.Finite)
    (hnot : ∀ i, ¬ P i → x ∉ D i) (hint : x ∈ interior (⋃ i, D i)) :
    x ∈ interior (⋃ i, ⋃ (_ : P i), D i) := by
  obtain ⟨V, hV, hF⟩ := hfinite
  let F : Set ι := {i | (Q i ∩ V).Nonempty}
  let B : Set ι := {i | i ∈ F ∧ ¬ P i}
  have hB : B.Finite := hF.subset (fun i hi => hi.1)
  have : Finite B := hB.to_subtype
  have hclosed : IsClosed (⋃ i : B, D i.1) :=
    isClosed_iUnion_of_finite fun i => hDclosed i.1
  have hxB : x ∉ ⋃ i : B, D i.1 := by
    intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hnot i.1 i.2.2 hi
  let O : Set X := interior V ∩ (⋃ i : B, D i.1)ᶜ ∩ interior (⋃ i, D i)
  have hOopen : IsOpen O := (isOpen_interior.inter hclosed.isOpen_compl).inter isOpen_interior
  have hxO : x ∈ O := ⟨⟨mem_interior_iff_mem_nhds.mpr hV, hxB⟩, hint⟩
  have hOsub : O ⊆ ⋃ i, ⋃ (_ : P i), D i := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (interior_subset hy.2)
    have hiF : i ∈ F := ⟨y, hDQ i hi, interior_subset hy.1.1⟩
    have hiP : P i := by
      by_contra hpi
      exact hy.1.2 (mem_iUnion.mpr ⟨⟨i, hiF, hpi⟩, hi⟩)
    exact mem_iUnion₂.mpr ⟨i, hiP, hi⟩
  exact interior_maximal hOsub hOopen hxO

private theorem simplexRim_subset_graphSkeletonSpace
    {Ea : Type} {M : Type*} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} (𝒦 : LocallyFinitePLPieceIn Ea 3 M U)
    (s : SimplexIndex 𝒦 3) :
    simplexRim 𝒦 s.1 ⊆ graphSkeletonSpace 𝒦 := by
  rintro x hx
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hx
  change t ⊂ s.1 at ht
  by_cases hne : t.Nonempty
  · have hface : t ∈ 𝒦.complex.faces := 𝒦.complex.down_closed s.2.1 ht.1 hne
    have hcard : t.card ≤ 2 := by
      have hlt := Finset.card_lt_card ht
      omega
    exact mem_iUnion₂.mpr ⟨t, ⟨hface, hcard⟩, hxt⟩
  · have hempty : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst t
    simp [simplexBody] at hxt

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q : VertexIndex 𝒦 𝒦' → Set M₂}
  {ct : SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3))}
  {Sd : SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))}

omit [FiniteDimensional ℝ Ea] in
theorem face_rim_subset_interior_of_deleted_family
    (hQsep : ∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
      (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty → Incident w.1 s.1)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (htor : OuterTorus 𝒦 𝒦' h Q ct Sd)
    {Dv DvBd : VertexIndex 𝒦 𝒦' → Set M₂}
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∀ s : SimplexIndex 𝒦 3,
      h '' simplexRim 𝒦 s.1 ⊆ interior (faceTorus Dv s) := by
  intro s x hx
  obtain ⟨z, hz, rfl⟩ := hx
  have hzgraph : z ∈ graphSkeletonSpace 𝒦 :=
    simplexRim_subset_graphSkeletonSpace 𝒦 s hz
  have hnear : h z ∈ interior (⋃ w, Dv w) :=
    mem_interior_iff_mem_nhds.mpr
      ((mem_nhdsSet_iff_forall.mp hDnbhd) (h z) ⟨z, hzgraph, rfl⟩)
  have hzbody : h z ∈ h '' simplexBody 𝒦 s.1 := by
    obtain ⟨t, ht, zt⟩ := mem_iUnion₂.mp hz
    change t ⊂ s.1 at ht
    exact ⟨z, image_mono (convexHull_mono (Finset.coe_subset.mpr ht.1)) zt, rfl⟩
  have hQz : h z ∈ ⋃ w, Q w := by
    obtain ⟨-, hrimQ, -, -, -⟩ := htor
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (hrimQ s ⟨z, hz, rfl⟩)
    exact mem_iUnion.mpr ⟨w, hzw⟩
  have hnot (w : VertexIndex 𝒦 𝒦')
      (hw : ¬ Incident w.1 s.1) : h z ∉ Dv w := by
    intro hzw
    exact hw (hQsep w s ⟨h z, hDvQ w hzw, hzbody⟩)
  have hincident := interior_iUnion_subfamily_of_locallyFinite_at
    (D := Dv) (Q := Q) (P := fun w => Incident w.1 s.1)
    (fun w => (hDv w).isCompact.isClosed) hDvQ (hQlf (h z) hQz) hnot hnear
  have hfamily : (⋃ w, ⋃ (_ : Incident w.1 s.1), Dv w) =
      faceTorus Dv s := by
    ext y
    constructor
    · intro hy
      obtain ⟨w, hw, hyw⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨⟨(s, w), hw⟩, rfl, hyw⟩
    · intro hy
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy
      have hws : Incident a.1.2.1 s.1 := by
        change a.1.1 = s at ha
        simpa [ha] using a.2
      exact mem_iUnion₂.mpr ⟨a.1.2, hws, hya⟩
  rwa [hfamily] at hincident

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [ChartedSpace E3 M₂] {U : Set M₁}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {Dv DvBd : VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : EdgeIndex 𝒦 𝒦' → Set M₂}

theorem isCombinatorialSolidTorus_image_face_of_deleted_family
    (hsubdiv : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty →
      ∃ e : EdgeIndex 𝒦 𝒦',
        (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1))
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (s : SimplexIndex 𝒦 3) {c : OpenPartialHomeomorph M₂ E3}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hTc : faceTorus Dv s ⊆ c.source) :
    IsCombinatorialSolidTorus (c '' faceTorus Dv s) := by
  classical
  obtain ⟨n, v, hvi, hvcover, hvadj⟩ := exists_face_vertex_cycle hsubdiv hmap ends hends s
  have hVc (i : Fin (n + 3)) : Dv (v i) ⊆ c.source := fun x hx =>
    hTc (mem_faceTorus_iff.mpr ⟨v i, (hvcover _).mpr ⟨i, rfl⟩, hx⟩)
  let B := fun i : Fin (n + 3) => c '' Dv (v i)
  have hB (i : Fin (n + 3)) : IsPLBall 3 (B i) :=
    ((hDv (v i)).isPLBall_image_chart hc (hVc i)).1
  have hne (i j : Fin (n + 3)) (hij : i ≠ j) : v i ≠ v j := fun he => hij (hvi he)
  have hnext (i j : Fin (n + 3)) (hij : (SimpleGraph.cycleGraph (n + 3)).Adj i j) :
      IsPLBall 2 (B i ∩ B j) := by
    obtain ⟨e, he⟩ := (hvadj i j hij.ne).mp hij
    have hDc : Dd e ⊆ c.source := by
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [← hDmeet e, ← h₁, ← h₂]
        exact inter_subset_left.trans (hVc i)
      · rw [← hDmeet e, ← h₂, ← h₁]
        exact inter_subset_left.trans (hVc j)
    obtain ⟨q, hq, -⟩ := (hDd e).exists_isPLHomeomorphOn_image_chart hc hDc
    have hball : IsPLBall 2 (c '' Dd e) := ⟨q, hq⟩
    change IsPLBall 2 (c '' Dv (v i) ∩ c '' Dv (v j))
    rw [← c.injOn.image_inter (hVc i) (hVc j)]
    rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rwa [h₁, h₂, hDmeet e]
    · rw [h₁, h₂, inter_comm, hDmeet e]
      exact hball
  have hdis (i j : Fin (n + 3)) (hij : i ≠ j)
      (hnot : ¬ (SimpleGraph.cycleGraph (n + 3)).Adj i j) : Disjoint (B i) (B j) := by
    have hempty : ¬ (Dv (v i) ∩ Dv (v j)).Nonempty := fun ht =>
      hnot ((hvadj i j hij).mpr (hDadj _ _ (hne i j hij) ht))
    rw [disjoint_iff_inter_eq_empty]
    change c '' Dv (v i) ∩ c '' Dv (v j) = ∅
    rw [← c.injOn.image_inter (hVc i) (hVc j), not_nonempty_iff_eq_empty.mp hempty, image_empty]
  have htripleV (w₁ w₂ w₃ : VertexIndex 𝒦 𝒦')
      (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) :
      Dv w₁ ∩ Dv w₂ ∩ Dv w₃ = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    obtain ⟨e, he⟩ := hDadj w₁ w₂ h12 ⟨x, hx₁, hx₂⟩
    obtain ⟨d, hd⟩ := hDadj w₁ w₃ h13 ⟨x, hx₁, hx₃⟩
    have hxd : x ∈ Dd d := by
      rw [← hDmeet d]
      rcases hd with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩
      · exact ⟨h₁ ▸ hx₁, h₃ ▸ hx₃⟩
      · exact ⟨h₃ ▸ hx₃, h₁ ▸ hx₁⟩
    have hxe : x ∈ Dd e := by
      rw [← hDmeet e]
      rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₁ ▸ hx₁, h₂ ▸ hx₂⟩
      · exact ⟨h₂ ▸ hx₂, h₁ ▸ hx₁⟩
    have hed : e ≠ d := by
      intro hed
      subst d
      rcases he with ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩ <;>
        rcases hd with ⟨hd₁, hd₃⟩ | ⟨hd₁, hd₃⟩
      · exact h23 (he₂.trans hd₃.symm)
      · exact h12 (hd₁.trans he₂.symm)
      · exact h12 (hd₁.trans he₂.symm)
      · exact h23 (he₂.trans hd₃.symm)
    exact disjoint_left.mp (hDddisj e d hed) hxe hxd
  have htriple (i j k : Fin (n + 3)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      B i ∩ B j ∩ B k = ∅ := by
    change (c '' Dv (v i) ∩ c '' Dv (v j)) ∩ c '' Dv (v k) = ∅
    rw [← c.injOn.image_inter (hVc i) (hVc j),
      ← c.injOn.image_inter (inter_subset_left.trans (hVc i)) (hVc k),
      htripleV _ _ _ (hne i j hij) (hne i k hik) (hne j k hjk), image_empty]
  have hunion : (⋃ i, B i) = c '' faceTorus Dv s := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.mp hz
      exact ⟨y, mem_faceTorus_iff.mpr ⟨v i, (hvcover _).mpr ⟨i, rfl⟩, hy⟩, rfl⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, hyw⟩ := mem_faceTorus_iff.mp hy
      obtain ⟨i, rfl⟩ := (hvcover w).mp hw
      exact mem_iUnion.mpr ⟨i, y, hyw, rfl⟩
  rw [← hunion]
  exact isCombinatorialSolidTorus_iUnion_of_cycle B hB hnext hdis htriple

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {Q Dv DvBd : VertexIndex 𝒦 𝒦' → Set M₂}
  {Dd DdBd : EdgeIndex 𝒦 𝒦' → Set M₂}
  {ends : EdgeIndex 𝒦 𝒦' →
    VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦'}
  {ct : SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ E3}
  {Sd : SimplexIndex 𝒦 3 → Set E3}

theorem exists_nested_torus_of_deleted_family
    (hsubdiv : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (hQsep : ∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
      (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty → Incident w.1 s.1)
    (hQlf : ∀ y ∈ ⋃ w, Q w, ∃ V ∈ 𝓝 y, {w | (Q w ∩ V).Nonempty}.Finite)
    (htor : OuterTorus 𝒦 𝒦' h Q ct Sd)
    (hDv : ∀ w, IsPLCellOn 3 (Dv w) (DvBd w))
    (hDd : ∀ e, IsPLCellOn 2 (Dd e) (DdBd e))
    (hDmeet : ∀ e, Dv (ends e).1 ∩ Dv (ends e).2 = Dd e)
    (hDadj : ∀ w w', w ≠ w' → (Dv w ∩ Dv w').Nonempty →
      ∃ e : EdgeIndex 𝒦 𝒦',
        (w = (ends e).1 ∧ w' = (ends e).2) ∨ (w = (ends e).2 ∧ w' = (ends e).1))
    (hDddisj : ∀ e d, e ≠ d → Disjoint (Dd e) (Dd d))
    (hDvQ : ∀ w, Dv w ⊆ Q w)
    (hDnbhd : (⋃ w, Dv w) ∈ nhdsSet (h '' graphSkeletonSpace 𝒦)) :
    ∀ s : SimplexIndex 𝒦 3,
      ∃ (S₁ Te : Set E3) (Φ : faceTorus Dv s ≃ₜ Te),
        faceTorus Dv s ⊆ (ct s).source ∧
        (∀ y : faceTorus Dv s, (Φ y : E3) = ct s (y : M₂)) ∧
        (∀ y : faceTorus Dv s, (y : M₂) ∈ h '' simplexRim 𝒦 s.1 ↔
          (Φ y : E3) ∈ ct s '' (h '' simplexRim 𝒦 s.1)) ∧
        IsTopologicalSolidTorus S₁ ∧ IsCombinatorialSolidTorus Te ∧
        S₁ ⊆ interior Te ∧ Te ⊆ interior (Sd s) ∧
        IsToroidalShell (closure (Sd s \ S₁)) (frontier S₁) (frontier (Sd s)) ∧
        IsSpine S₁ (ct s '' (h '' simplexRim 𝒦 s.1)) ∧
        ct s '' (h '' simplexRim 𝒦 s.1) ⊆ Te := by
  intro s
  obtain ⟨hct, hQc⟩ := htor.1 s
  have hTQ : faceTorus Dv s ⊆
      ⋃ (w : VertexIndex 𝒦 𝒦') (_ : Incident w.1 s.1), Q w := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := mem_faceTorus_iff.mp hy
    exact mem_iUnion₂.mpr ⟨w, hw, hDvQ w hyw⟩
  have hTc := hTQ.trans hQc
  let Te := ct s '' faceTorus Dv s
  have hTe : IsCombinatorialSolidTorus Te :=
    isCombinatorialSolidTorus_image_face_of_deleted_family hsubdiv hmap hends
      hDv hDd hDmeet hDadj hDddisj s hct hTc
  have hTeSd : Te ⊆ interior (Sd s) := (image_mono hTQ).trans (htor.2.2.2.1 s)
  have hJT : h '' simplexRim 𝒦 s.1 ⊆ interior (faceTorus Dv s) :=
    face_rim_subset_interior_of_deleted_family hQsep hQlf htor hDv hDvQ hDnbhd s
  have hJc : h '' simplexRim 𝒦 s.1 ⊆ (ct s).source :=
    hJT.trans (interior_subset.trans hTc)
  have hJTe : ct s '' (h '' simplexRim 𝒦 s.1) ⊆ interior Te := by
    change ct s '' (h '' simplexRim 𝒦 s.1) ⊆ interior (ct s '' faceTorus Dv s)
    rw [← (ct s).image_interior_of_subset_source hTc]
    exact image_mono hJT
  obtain ⟨S₁, hS₁, hS₁Te, -, hshell, hspine⟩ :=
    (htor.2.2.1 s).2.exists_inner_torus_of_isOpen isOpen_interior hJTe
  let Φ : faceTorus Dv s ≃ₜ Te :=
    (ct s).homeomorphOfImageSubsetSource hTc rfl
  refine ⟨S₁, Te, Φ, hTc, fun _ => rfl, ?_, hS₁, hTe, hS₁Te, hTeSd, hshell, hspine,
    hJTe.trans interior_subset⟩
  intro y
  change (y : M₂) ∈ h '' simplexRim 𝒦 s.1 ↔ ct s y ∈ ct s '' (h '' simplexRim 𝒦 s.1)
  constructor
  · exact fun hy => mem_image_of_mem (ct s) hy
  · rintro ⟨z, hz, hzy⟩
    exact (ct s).injOn (hJc hz) (hTc y.2) hzy ▸ hz

end DifferentialGeometry.Topology.PiecewiseLinear

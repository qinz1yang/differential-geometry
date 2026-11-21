module

public import DifferentialGeometry.Topology.PiecewiseLinear.CrossingOutsideDensity
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnulusDiskLocalization
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingGenerators
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingNonempty
public import DifferentialGeometry.Topology.PiecewiseLinear.PiercingSourceBicollar

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.exists_connected_pair_cover_annulus_sdiff_circle {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S A A₀ A₁ J : Set E} (hS : IsPLSphere 2 S) (hA : IsAnnulusOn A A₀ A₁)
    (hAS : A ⊆ S) (hJ : IsPLSphere 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) :
    ∃ L R : Set E, IsConnected L ∧ IsConnected R ∧ L ∪ R = A \ J := by
  obtain ⟨hchart⟩ := hS.nonempty_chartedSpace_two
  let _ := hchart
  let _ := hA.locallyConnectedSpace
  have hA' := hA.preimage_subtype hAS
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior ((Subtype.val : S → E) ⁻¹' A)))
  have hJO : J ⊆ O := by
    intro x hx
    have hxA : (⟨x, hAS (hJA hx)⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' A := hJA hx
    have hxint := (mem_interior_iff_notMem_frontier hxA).mpr fun hfr =>
      disjoint_left.mp hends hx (hA'.frontier_subset hfr)
    exact show (⟨x, hAS (hJA hx)⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' O from
      hOeq.symm ▸ hxint
  have hOA : O ∩ S ⊆ A := by
    rintro x ⟨hxO, hxS⟩
    have hx : (⟨x, hxS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' O := hxO
    have hxint : (⟨x, hxS⟩ : S) ∈ interior ((Subtype.val : S → E) ⁻¹' A) :=
      hOeq ▸ hx
    exact show (⟨x, hxS⟩ : S) ∈ (Subtype.val : S → E) ⁻¹' A from
      interior_subset hxint
  obtain ⟨W, ρ, -, -, hWO, hW, hρ, hzero⟩ :=
    hS.exists_bicollar_of_isPLSphere_one hJ (hJA.trans hAS)
      (mem_nhdsSetWithin.mpr ⟨O, hO, hJO, hOA⟩)
  have hWA : W ⊆ A := hWO
  have hW' : W ∈ 𝓝ˢ[A] J := nhdsSetWithin_mono_right hAS hW
  obtain ⟨a, ha, b, hb, hpair⟩ :=
    DifferentialGeometry.Topology.exists_connectedComponentIn_pair_sdiff_of_bicollar
      hA.isConnected.isPreconnected hJ.isConnected hJ.isPolyhedron.isClosed hWA hW'
      hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero
  refine ⟨connectedComponentIn (A \ J) a, connectedComponentIn (A \ J) b,
    isConnected_connectedComponentIn_iff.mpr ha,
    isConnected_connectedComponentIn_iff.mpr hb, ?_⟩
  apply Subset.antisymm
    (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
  intro x hx
  rcases hpair x hx with hxa | hxb
  · exact Or.inl (hxa ▸ mem_connectedComponentIn hx)
  · exact Or.inr (hxb ▸ mem_connectedComponentIn hx)

theorem IsPLCellOn.exists_connected_pair_cover_annulus_sdiff_circle {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) :
    ∃ L R : Set M, IsConnected L ∧ IsConnected R ∧ L ∪ R = A \ J := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary] at hB
  have hAP : A ⊆ u '' P := hAB.trans (hB ▸ image_mono hfront)
  have hJP : J ⊆ u '' P := hJA.trans hAP
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτc : ContinuousOn τ (u '' P) := (hu.isPLOn_inverse hleft).continuousOn
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hA' := hA.image_of_continuousOn_injOn (hτc.mono hAP) (hτi.mono hAP)
  have hA'S : τ '' A ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hAB hx
    rw [hleft (hfront hz)]
    exact hz
  have hJ' : IsPLSphere 1 (τ '' J) := hu.isPLSphere_invFunOn_image hJ hJP
  have hends' : Disjoint (τ '' J) ((τ '' A₀) ∪ (τ '' A₁)) := by
    rw [← image_union]
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyP := hAP ((union_subset hA.first_subset hA.second_subset) hy)
    exact disjoint_left.mp hends hx (hτi (hJP hx) hyP hxy.symm ▸ hy)
  obtain ⟨L, R, hL, hR, hLR⟩ :=
    hP.isPLSphere_frontier.exists_connected_pair_cover_annulus_sdiff_circle
      hA' hA'S hJ' (image_mono hJA) hends'
  have hsub : L ∪ R ⊆ P := hLR ▸ sdiff_subset.trans (hA'S.trans hfront)
  refine ⟨u '' L, u '' R,
    hL.image u (hu.continuousOn.mono (subset_union_left.trans hsub)),
    hR.image u (hu.continuousOn.mono (subset_union_right.trans hsub)), ?_⟩
  rw [← image_union, hLR, ← (hτi.mono hAP).image_sdiff_subset hJA, image_image]
  exact (image_congr fun x hx => hright (hAP hx.1)).trans (image_id' (A \ J))

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem connected_sides_of_pair_cover {M : Type*} [TopologicalSpace M]
    {A X J L R : Set M} (hX : IsClosed X) (htrace : A ∩ frontier X = J)
    (hL : IsConnected L) (hR : IsConnected R) (hcover : L ∪ R = A \ J)
    (hpos : (A ∩ interior X).Nonempty) (hneg : (A \ X).Nonempty)
    (hattach : J ⊆ closure (A ∩ interior X)) :
    IsConnected (A ∩ X) ∧ IsConnected (A \ X) := by
  have hside (Y : Set M) (hY : IsConnected Y) (hYA : Y ⊆ A \ J) :
      Y ⊆ interior X ∨ Y ⊆ Xᶜ := by
    apply hY.isPreconnected.subset_or_subset isOpen_interior hX.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset)
    intro x hx
    by_cases hxX : x ∈ X
    · exact Or.inl ((mem_interior_iff_notMem_frontier hxX).mpr
        (fun hxfr => (hYA hx).2 (htrace.subset ⟨(hYA hx).1, hxfr⟩)))
    · exact Or.inr hxX
  have hLA : L ⊆ A \ J := subset_union_left.trans hcover.subset
  have hRA : R ⊆ A \ J := subset_union_right.trans hcover.subset
  have hposA : A ∩ interior X ⊆ A \ J := by
    rintro x ⟨hxA, hxX⟩
    exact ⟨hxA, fun hxJ => disjoint_left.mp disjoint_interior_frontier hxX
      (htrace.superset hxJ).2⟩
  have hnegA : A \ X ⊆ A \ J := by
    rintro x ⟨hxA, hxX⟩
    exact ⟨hxA, fun hxJ => hxX (hX.frontier_subset (htrace.superset hxJ).2)⟩
  have heq {Y Z : Set M} (hYZ : Y ∪ Z = A \ J)
      (hY : Y ⊆ interior X) (hZ : Z ⊆ Xᶜ) :
      A ∩ interior X = Y ∧ A \ X = Z := by
    constructor
    · apply Subset.antisymm
      · intro x hx
        rcases hYZ.superset (hposA hx) with hy | hz
        · exact hy
        · exact (hZ hz (interior_subset hx.2)).elim
      · exact fun _ hx => ⟨(hYZ.subset (Or.inl hx)).1, hY hx⟩
    · apply Subset.antisymm
      · intro x hx
        rcases hYZ.superset (hnegA hx) with hy | hz
        · exact (hx.2 (interior_subset (hY hy))).elim
        · exact hz
      · exact fun _ hx => ⟨(hYZ.subset (Or.inr hx)).1, hZ hx⟩
  have hboth : IsConnected (A ∩ interior X) ∧ IsConnected (A \ X) := by
    rcases hside L hL hLA with hLi | hLo <;> rcases hside R hR hRA with hRi | hRo
    · obtain ⟨x, hx⟩ := hneg
      rcases hcover.superset (hnegA hx) with hxL | hxR
      · exact (hx.2 (interior_subset (hLi hxL))).elim
      · exact (hx.2 (interior_subset (hRi hxR))).elim
    · obtain ⟨hp, hn⟩ := heq hcover hLi hRo
      exact ⟨hp.symm ▸ hL, hn.symm ▸ hR⟩
    · obtain ⟨hp, hn⟩ := heq ((union_comm R L).trans hcover) hRi hLo
      exact ⟨hp.symm ▸ hR, hn.symm ▸ hL⟩
    · obtain ⟨x, hx⟩ := hpos
      rcases hcover.superset (hposA hx) with hxL | hxR
      · exact (hLo hxL (interior_subset hx.2)).elim
      · exact (hRo hxR (interior_subset hx.2)).elim
  refine ⟨hboth.1.subset_closure (inter_subset_inter_right A interior_subset) ?_, hboth.2⟩
  rintro x ⟨hxA, hxX⟩
  by_cases hxi : x ∈ interior X
  · exact subset_closure ⟨hxA, hxi⟩
  · exact hattach (htrace.subset ⟨hxA, subset_closure hxX, hxi⟩)

theorem IsPLCellOn.isConnected_annulus_sides_of_single_circle {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B A A₀ A₁ J X : Set M} (hS : IsPLCellOn 3 S B) (hA : IsAnnulusOn A A₀ A₁)
    (hAB : A ⊆ B) (hJ : IsPolyhedralSphere (n := 3) 1 J) (hJA : J ⊆ A)
    (hends : Disjoint J (A₀ ∪ A₁)) (hX : IsClosed X) (htrace : A ∩ frontier X = J)
    (hpos : (A ∩ interior X).Nonempty) (hneg : (A \ X).Nonempty)
    (hattach : J ⊆ closure (A ∩ interior X)) :
    IsConnected (A ∩ X) ∧ IsConnected (A \ X) := by
  obtain ⟨L, R, hL, hR, hcover⟩ :=
    hS.exists_connected_pair_cover_annulus_sdiff_circle hA hAB hJ hJA hends
  exact connected_sides_of_pair_cover hX htrace hL hR hcover hpos hneg hattach

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.mem_closure_annulus_sides_of_chart_crossing {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B X Xb A A₀ A₁ : Set M} (hS : IsPLCellOn 3 S B) (hX : IsPLCellOn 3 X Xb)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B) {x : M}
    (hxA : x ∈ A) (hxX : x ∈ Xb) (hxends : x ∉ A₀ ∪ A₁)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (hxc : x ∈ c.source)
    (hcross : HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (Xb ∩ c.source)) (c x)) :
    x ∈ closure (A ∩ interior X) ∧ x ∈ closure (A \ X) := by
  have hreg : closure (interior X) = X := by
    rw [← hX.sdiff_boundary_eq_interior]
    exact hX.closure_sdiff_boundary
  have hball := fun N hN => hS.exists_ball_chart_in_annulus hA hAB hxA hxends (N := N) hN
  have hfront : x ∈ frontier X := hX.boundary_eq_frontier ▸ hxX
  have hcross' := hX.boundary_eq_frontier ▸ hcross
  have hxcl : x ∈ closure (interior X) := hreg.symm ▸ hX.boundary_subset hxX
  obtain ⟨V, -, -, -, hV⟩ := exists_connected_inside_slice_of_chart_crossing
    hX.isCompact.isClosed hxcl c hxc hcross' hball
  obtain ⟨W, -, -, -, hW⟩ := exists_connected_outside_slice_of_chart_crossing
    hX.isCompact.isClosed hreg c hxc hcross' hfront hball
  exact ⟨closure_mono inter_subset_left hV, closure_mono inter_subset_left hW⟩

theorem IsPLCellOn.isConnected_annulus_sides_of_single_crossing {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B X Xb A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hX : IsPLCellOn 3 X Xb)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hends : Disjoint J (A₀ ∪ A₁))
    (htrace : A ∩ Xb = J)
    (hcross : ∀ x ∈ J, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (Xb ∩ c.source)) (c x)) :
    IsConnected (A ∩ X) ∧ IsConnected (A \ X) := by
  have hcl : ∀ x ∈ J, x ∈ closure (A ∩ interior X) ∧ x ∈ closure (A \ X) := by
    intro x hx
    obtain ⟨c, hxc, hcross⟩ := hcross x hx
    exact hS.mem_closure_annulus_sides_of_chart_crossing hX hA hAB
      (htrace.superset hx).1 (htrace.superset hx).2
      (fun h => disjoint_left.mp hends hx h) c hxc hcross
  have hne : J.Nonempty := by
    obtain ⟨T, hT⟩ := hJ
    exact T.piece.bijOn.image_eq ▸ hT.nonempty.image T.piece.map
  obtain ⟨x, hx⟩ := hne
  have hpos := closure_nonempty_iff.mp ⟨x, (hcl x hx).1⟩
  have hneg := closure_nonempty_iff.mp ⟨x, (hcl x hx).2⟩
  apply hS.isConnected_annulus_sides_of_single_circle hA hAB hJ
    (htrace.symm.subset.trans inter_subset_left) hends hX.isCompact.isClosed
    (hX.boundary_eq_frontier ▸ htrace) hpos hneg
  exact fun x hx => (hcl x hx).1

theorem IsPLCellOn.component_conditions_of_single_crossing {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B X Xb A A₀ A₁ J : Set M} (hS : IsPLCellOn 3 S B) (hX : IsPLCellOn 3 X Xb)
    (hA : IsAnnulusOn A A₀ A₁) (hAB : A ⊆ B)
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hends : Disjoint J (A₀ ∪ A₁))
    (htrace : A ∩ Xb = J)
    (hcross : ∀ x ∈ J, ∃ c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      x ∈ c.source ∧
        HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (Xb ∩ c.source)) (c x)) (T : Set M) :
    (∃ a ∈ A ∩ X, ∀ z ∈ A ∩ X, z ∉ T → z ∈ connectedComponentIn (A ∩ X) a) ∧
      ∃ b ∈ A \ X, ∀ z ∈ A \ X, z ∉ T → z ∈ connectedComponentIn (A \ X) b := by
  obtain ⟨hin, hout⟩ := hS.isConnected_annulus_sides_of_single_crossing
    hX hA hAB hJ hends htrace hcross
  obtain ⟨a, ha⟩ := hin.nonempty
  obtain ⟨b, hb⟩ := hout.nonempty
  exact ⟨⟨a, ha, fun _ hz _ => hin.isPreconnected.subset_connectedComponentIn ha Subset.rfl hz⟩,
    ⟨b, hb, fun _ hz _ => hout.isPreconnected.subset_connectedComponentIn hb Subset.rfl hz⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear

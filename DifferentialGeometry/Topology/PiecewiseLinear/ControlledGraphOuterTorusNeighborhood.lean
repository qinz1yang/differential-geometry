/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.DerivedCellCone
public import DifferentialGeometry.Topology.PiecewiseLinear.PLArcTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CellGluingSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.ComplexUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeMarkedPrism
public import DifferentialGeometry.Topology.PiecewiseLinear.ControlledVertexCells
public import DifferentialGeometry.Topology.PiecewiseLinear.CylinderEndExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalProduct
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskBallNeighborhoodImage
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphRefinementControl
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphRegularNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.IncidentBufferSubdivision
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCylinderUntwisting
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedPrismChain
public import DifferentialGeometry.Topology.PiecewiseLinear.NeighborhoodCycle
public import DifferentialGeometry.Topology.PiecewiseLinear.OuterTorusTransport
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.SplittingDiskRim

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section OuterTorusCarriersBlock

open Set Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁] [T2Space M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

theorem exists_outer_torus_carriers
    (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (hH : ∀ t ∈ 𝒦.complex.faces, h '' CarrierSupport 𝒦 t ⊆ interior (H t))
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hman : IsCombinatorialManifoldWithBoundary 3 𝒦'.complex)
    (car : VertexIndex 𝒦 𝒦' → Finset Ea)
    (hcar : ∀ w, car w ∈ 𝒦.complex.faces)
    (hCcar : ∀ w, graphVertexCell 𝒦 𝒦' w ⊆
      CarrierSupport 𝒦 (car w))
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U)
    (hsmall : ∀ w, ∀ x ∈ graphVertexCell 𝒦 𝒦' w,
      ∀ y ∈ graphVertexCell 𝒦 𝒦' w, ∀ z ∈ graphVertexCell 𝒦 𝒦' w,
        dist (h y) (h z) < ψ x)
    (ct : SimplexIndex 𝒦 3 → OpenPartialHomeomorph M₂ E3)
    (hct : ∀ s, ct s ∈ (plGroupoid 3).maximalAtlas M₂)
    (Sd : SimplexIndex 𝒦 3 → Set E3)
    (hspine : ∀ s, IsSpine (Sd s) (ct s '' (h '' simplexRim 𝒦 s.1)))
    (hCbuffer : ∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
      Incident w.1 s.1 → h '' graphVertexCell 𝒦 𝒦' w ⊆
        (ct s).source ∩ (ct s) ⁻¹' interior (Sd s)) :
    ∃ Q : VertexIndex 𝒦 𝒦' → Set M₂,
      (∀ w, IsOpen (Q w) ∧ h '' graphVertexCell 𝒦 𝒦' w ⊆ interior (Q w) ∧
        Q w ⊆ H (car w) ∧
        (∀ x ∈ graphVertexCell 𝒦 𝒦' w, ∀ y ∈ Q w, ∀ z ∈ Q w,
          dist y z < ψ x) ∧
        (∀ s : SimplexIndex 𝒦 3,
          (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1) ∧
        ∀ s : SimplexIndex 𝒦 3,
          Incident w.1 s.1 → Q w ⊆ interior (H s.1)) ∧
      OuterTorus 𝒦 𝒦' h Q ct Sd := by
  classical
  let C := graphVertexCell 𝒦 𝒦'
  have hcell : ∀ w, IsPLCellOn 3 (C w) (graphVertexBoundary 𝒦 𝒦' w) :=
    isPLCellOn_graphVertexCell hsub hmap hman
  have hCc : ∀ w, IsCompact (C w) := fun w => (hcell w).isCompact
  have hCU : ∀ w, C w ⊆ U := fun w =>
    (graphVertexCell_subset_carrierSupport w).trans
      ((locallyFinite_carrierSupport 𝒦').1 w.1)
  have hCinc : ∀ w (s : SimplexIndex 𝒦 3),
      (C w ∩ simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1 :=
    fun w s => graphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w s.2.1
  have hlf : LocallyFinite fun s : SimplexIndex 𝒦 3 =>
      (Subtype.val : U → M₁) ⁻¹' simplexBody 𝒦 s.1 := by
    let f : SimplexIndex 𝒦 3 → 𝒦.complex.faces := fun s => ⟨s.1, s.2.1⟩
    apply (locallyFinite_simplexBody_subtype 𝒦).comp_injective (g := f)
    intro s t hst
    exact Subtype.ext (congrArg (fun r : 𝒦.complex.faces => r.1) hst)
  have hIfin : ∀ w : VertexIndex 𝒦 𝒦',
      {s : SimplexIndex 𝒦 3 | Incident w.1 s.1}.Finite := by
    intro w
    have hcompact : IsCompact ((Subtype.val : U → M₁) ⁻¹' C w) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr (hCU w)]
      exact hCc w
    refine (hlf.finite_nonempty_inter_compact hcompact).subset ?_
    intro s hs
    obtain ⟨x, hxC, hxs⟩ := (hCinc w s).mpr hs
    exact ⟨⟨x, hCU w hxC⟩, hxs, hxC⟩
  let V : VertexIndex 𝒦 𝒦' → Set M₂ := fun w =>
    ⋂ s ∈ {s : SimplexIndex 𝒦 3 | Incident w.1 s.1},
      (ct s).source ∩ (ct s) ⁻¹' interior (Sd s)
  have hV : ∀ w, IsOpen (V w) := fun w => (hIfin w).isOpen_biInter
    fun s _ => (ct s).isOpen_inter_preimage isOpen_interior
  have hCV : ∀ w, h '' C w ⊆ V w := fun w y hy =>
    mem_iInter₂.mpr fun s hs => hCbuffer w s hs hy
  obtain ⟨Q, hQ⟩ := exists_graph_cell_carrier_neighborhoods hU hh hH C
    hCc hCU hCinc car hcar hCcar
    (fun w s => graphVertexCell_subset_incident_carrierSupport hsub hmap w s.2.1)
    V hV hCV ψ hψc hsmall
  have hQbuffer : ∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
      Incident w.1 s.1 → Q w ⊆
        (ct s).source ∩ (ct s) ⁻¹' interior (Sd s) :=
    fun w s hs y hy => mem_iInter₂.mp ((hQ w).2.2.1 hy) s hs
  refine ⟨Q, ?_, outerTorus_of_isSpine ?_ ?_ hspine ?_⟩
  · intro w
    obtain ⟨hopen, hCQ, -, hQH, hdiam, hinc, hQtri⟩ := hQ w
    exact ⟨hopen, hopen.interior_eq.symm ▸ hCQ, hQH, hdiam, hinc, hQtri⟩
  · intro s
    exact ⟨hct s, iUnion₂_subset fun w hw y hy => (hQbuffer w s hw hy).1⟩
  · intro s
    rintro _ ⟨x, hx, rfl⟩
    have hx' := (graphSkeletonSpace_inter_simplexBody_eq_simplexRim 𝒦 s).superset hx
    have hΓcov := subset_of_mem_nhdsSet
      (iUnion_graphVertexCell_mem_nhdsSet hU hsub hmap)
    obtain ⟨w, hw⟩ := mem_iUnion.mp (hΓcov hx'.1)
    exact mem_iUnion₂.mpr ⟨w, (hCinc w s).mp ⟨x, hw, hx'.2⟩,
      (hQ w).2.1 (mem_image_of_mem h hw)⟩
  · intro s
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hy⟩ := mem_iUnion₂.mp hy
    exact (hQbuffer w s hw hy).2

end OuterTorusCarriersBlock

section CyclicCellMarkedPrismBlock

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
noncomputable def dualFaceCrossing (s t : Finset E) : E :=
  ({s.centroid ℝ id, t.centroid ℝ id} : Finset E).centroid ℝ id

theorem dualFaceCrossing_comm (s t : Finset E) : dualFaceCrossing s t = dualFaceCrossing t s := by
  classical
  simp only [dualFaceCrossing, Finset.pair_comm]

variable [FiniteDimensional ℝ E]

open Classical in
theorem exists_isPLHomeomorphOn_graphCell_prism_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {s t u : Finset E}
    (hs : s ∈ L.faces) (ht : t ∈ L.faces) (hu : u ∈ L.faces)
    (hsB : s ∉ (boundaryComplex 3 K).faces) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hcompT : s ⊆ t ∨ t ⊆ s) (hcompU : s ⊆ u ∨ u ⊆ s)
    (hneighbors : ∀ r ∈ L.faces, r ≠ s → (s ⊆ r ∨ r ⊆ s) → r = t ∨ r = u)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P)
    {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IsPLHomeomorphOn g P
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space))
    (hga : g a = dualFaceCrossing s t) :
    ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (derivedNeighborhoodCell K s).space ∧
      (∀ x ∈ P, G (x, 0) = g x) ∧
      G '' (P ×ˢ ({1} : Set ℝ)) =
        (derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K u).space ∧
      G (a, 1) = dualFaceCrossing s u ∧
      G '' ({a} ×ˢ Icc (0 : ℝ) 1) = (derivedNeighborhoodCell K s).space ∩ L.space := by
  classical
  let B := upperLink (barycentricSubdivision K) {s.centroid ℝ id}
  let D := upperLink (barycentricSubdivision K) {s.centroid ℝ id, u.centroid ℝ id}
  let _ : Finite B.faces := (upperLink_faces_finite _ _).to_subtype
  let _ : Finite D.faces := (upperLink_faces_finite _ _).to_subtype
  have hB : IsConeBase (s.centroid ℝ id) B := isConeBase_centroid_upperLink K (hLK hs)
  have hS : IsPLSphere 2 B.space :=
    hK.isPLSphere_upperLink_centroid_of_not_mem_boundaryComplex (hLK hs) hsB
  have hD : IsConeBase (dualFaceCrossing s u) D :=
    isConeBase_upperLink _
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K (hLK hs) (hLK hu) hcompU)
  have hSd : IsPLSphere 1 D.space :=
    hK.isPLSphere_upperLink_pair_centroid_of_interior_face (hLK hs) (hLK hu) hsB hsu hcompU
  have hcapT := derivedNeighborhoodCell_inter_eq_coneSet K (hLK hs) (hLK ht) hcompT
  have hcapU := derivedNeighborhoodCell_inter_eq_coneSet K (hLK hs) (hLK hu) hcompU
  have hTsub : (derivedNeighborhoodCell K s).space ∩
      (derivedNeighborhoodCell K t).space ⊆ B.space := by
    rw [hcapT]
    exact coneSet_pair_centroid_subset_upperLink K (hLK hs) (hLK ht) hst hcompT
  have hUsub : coneSet (dualFaceCrossing s u) D.space ⊆ B.space :=
    coneSet_pair_centroid_subset_upperLink K (hLK hs) (hLK hu) hsu hcompU
  have hdis : Disjoint
      ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space)
      (coneSet (dualFaceCrossing s u) D.space) := by
    change Disjoint _
      (coneSet (({s.centroid ℝ id, u.centroid ℝ id} : Finset E).centroid ℝ id)
        (upperLink (barycentricSubdivision K) {s.centroid ℝ id, u.centroid ℝ id}).space)
    rw [← hcapU]
    exact (disjoint_derivedNeighborhoodCell_inter_of_card_le_two K L hLK hcard
      hs ht hu hst hsu htu).mono subset_rfl inter_subset_right
  obtain ⟨q, hq, hqa⟩ := hD.exists_stdSimplex_homeomorph_apex hSd
  obtain ⟨G, hG, hG0, -, hG1, hGa, hGaxis⟩ :=
    exists_isPLHomeomorphOn_prism_cone_marked hP ha hB hS hTsub hUsub hdis hg hq
  have hcell : (derivedNeighborhoodCell K s).space = coneSet (s.centroid ℝ id) B.space :=
    derivedNeighborhoodCell_space_eq_coneSet K (hLK hs)
  have htrace : (derivedNeighborhoodCell K s).space ∩ L.space =
      coneSet (s.centroid ℝ id) {dualFaceCrossing s t, dualFaceCrossing s u} := by
    rw [derivedNeighborhoodCell_inter_space_eq_coneSet K L hLK hcard hs]
    congr 1
    ext c
    constructor
    · rintro ⟨r, hr, hrs, hcomp, rfl⟩
      rcases hneighbors r hr hrs hcomp with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_singleton _)
    · intro hc
      rcases mem_insert_iff.mp hc with rfl | hc
      · exact ⟨t, ht, hst.symm, hcompT, rfl⟩
      · exact ⟨u, hu, hsu.symm, hcompU, mem_singleton_iff.mp hc⟩
  refine ⟨G, hcell.symm ▸ hG, hG0, hG1.trans hcapU.symm, hGa.trans hqa, ?_⟩
  rw [hGaxis, hga, hqa, htrace]

open Classical in
theorem exists_isPLHomeomorphOn_circleCell_prism_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) {n : ℕ} (e : Fin (n + 3) ≃ L.faces)
    (hadj : ∀ i j, (SimpleGraph.cycleGraph (n + 3)).Adj i j ↔
      e i ≠ e j ∧ ((e i).val ⊆ (e j).val ∨ (e j).val ⊆ (e i).val))
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) (i : Fin (n + 3))
    {g : EuclideanSpace ℝ (Fin 2) → E}
    (hg : IsPLHomeomorphOn g P ((derivedNeighborhoodCell K (e i).val).space ∩
      (derivedNeighborhoodCell K (e (i - 1)).val).space))
    (hga : g a = dualFaceCrossing (e i).val (e (i - 1)).val) :
    ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (derivedNeighborhoodCell K (e i).val).space ∧
      (∀ x ∈ P, G (x, 0) = g x) ∧
      G '' (P ×ˢ ({1} : Set ℝ)) = (derivedNeighborhoodCell K (e i).val).space ∩
        (derivedNeighborhoodCell K (e (i + 1)).val).space ∧
      G (a, 1) = dualFaceCrossing (e i).val (e (i + 1)).val ∧
      G '' ({a} ×ˢ Icc (0 : ℝ) 1) =
        (derivedNeighborhoodCell K (e i).val).space ∩ L.space := by
  have hprev : (SimpleGraph.cycleGraph (n + 3)).Adj i (i - 1) := by
    change i - 1 ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet i
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact mem_insert _ _
  have hnext : (SimpleGraph.cycleGraph (n + 3)).Adj i (i + 1) := by
    change i + 1 ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet i
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact mem_insert_of_mem _ (mem_singleton _)
  have hpn : i - 1 ≠ i + 1 := by
    simp only [ne_eq, sub_eq_iff_eq_add, add_assoc i, left_eq_add]
    exact ne_of_beq_false rfl
  refine exists_isPLHomeomorphOn_graphCell_prism_marked K L hK hLK
    (fun s hs => hL.card_le L hs) (e i).property (e (i - 1)).property
    (e (i + 1)).property (hinterior _ (e i).property)
    (fun h => (hadj i (i - 1)).mp hprev |>.1 (Subtype.ext h))
    (fun h => (hadj i (i + 1)).mp hnext |>.1 (Subtype.ext h))
    (fun h => hpn (e.injective (Subtype.ext h)))
    ((hadj i (i - 1)).mp hprev).2 ((hadj i (i + 1)).mp hnext).2 ?_ hP ha hg hga
  intro r hr hrs hcomp
  obtain ⟨j, hj⟩ := e.surjective ⟨r, hr⟩
  have hv : (e j).val = r := congrArg Subtype.val hj
  have hij : (SimpleGraph.cycleGraph (n + 3)).Adj i j :=
    (hadj i j).mpr ⟨fun h => hrs (hv.symm.trans (congrArg Subtype.val h).symm), hv ▸ hcomp⟩
  change j ∈ (SimpleGraph.cycleGraph (n + 3)).neighborSet i at hij
  rw [SimpleGraph.cycleGraph_neighborSet] at hij
  rcases mem_insert_iff.mp hij with rfl | hij
  · exact Or.inl hv.symm
  · rw [mem_singleton_iff.mp hij] at hv
    exact Or.inr hv.symm

open Classical in
theorem exists_isPLHomeomorphOn_cellInterface_marked
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hsB : s ∉ (boundaryComplex 3 K).faces)
    (hst : s ≠ t) (hcomp : s ⊆ t ∨ t ⊆ s)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPLHomeomorphOn g P
        ((derivedNeighborhoodCell K s).space ∩ (derivedNeighborhoodCell K t).space) ∧
      g a = dualFaceCrossing s t := by
  let D := upperLink (barycentricSubdivision K) {s.centroid ℝ id, t.centroid ℝ id}
  let _ : Finite D.faces := (upperLink_faces_finite _ _).to_subtype
  have hD : IsConeBase (dualFaceCrossing s t) D :=
    isConeBase_upperLink _
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K hs ht hcomp)
  have hSd : IsPLSphere 1 D.space :=
    hK.isPLSphere_upperLink_pair_centroid_of_interior_face hs ht hsB hst hcomp
  obtain ⟨q, hq, hqa⟩ := hD.exists_stdSimplex_homeomorph_apex hSd
  have hPball : IsPLBall 2 P := by simpa using hP.isPLBall ⟨a, ha⟩
  obtain ⟨r, hr, hra⟩ := hPball.exists_isPLHomeomorphOn_stdSimplex_stdCenter_eq ha
  refine ⟨q ∘ Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)), ?_, ?_⟩
  · rw [derivedNeighborhoodCell_inter_eq_coneSet K hs ht hcomp]
    exact hr.symm.trans hq
  · change q (Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) a) = _
    rw [← hra, hr.bijOn.invOn_invFunOn.1
      (openSimplex_stdVertices_subset_stdSimplex (stdCenter_mem_openSimplex 1)), hqa]

end CyclicCellMarkedPrismBlock

section MarkedCircleNeighborhoodBlock

open Set Fin.NatCast

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cylindricalDiagram_derivedNeighborhood_circle_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsCylindricalDiagram φ P (derivedNeighborhood K L).space ∧
      φ (a, 0) = φ (a, 1) ∧ φ '' ({a} ×ˢ Icc (0 : ℝ) 1) = L.space := by
  obtain ⟨n, hn, e, he⟩ := exists_cyclic_face_order L hL hconn
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have hn' : n = m + 3 := by omega
  clear hm
  subst n
  let C : ℕ → Set E := fun k => (derivedNeighborhoodCell K (e (↑k : Fin (m + 3))).val).space
  let D : ℕ → Set E := fun k => C k ∩
    (derivedNeighborhoodCell K (e ((↑k : Fin (m + 3)) - 1)).val).space
  let z : ℕ → E := fun k => dualFaceCrossing (e (↑k : Fin (m + 3))).val
    (e ((↑k : Fin (m + 3)) - 1)).val
  have hcast (k : ℕ) (hk : k < m + 3) : (↑k : Fin (m + 3)).val = k :=
    Nat.mod_eq_of_lt hk
  have hprev (i : Fin (m + 3)) : (SimpleGraph.cycleGraph (m + 3)).Adj i (i - 1) := by
    change i - 1 ∈ (SimpleGraph.cycleGraph (m + 3)).neighborSet i
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact mem_insert _ _
  obtain ⟨g, hg, hga⟩ := exists_isPLHomeomorphOn_cellInterface_marked K hK
    (hLK (e 0).property) (hLK (e (0 - 1)).property) (hinterior _ (e 0).property)
    (fun h => ((he 0 (0 - 1)).mp (hprev 0)).1 (Subtype.ext h))
    ((he 0 (0 - 1)).mp (hprev 0)).2 hP ha
  have hproduce : ∀ k ≤ m + 2, ∀ g : EuclideanSpace ℝ (Fin 2) → E,
      IsPLHomeomorphOn g P (D k) → g a = z k →
      ∃ G : EuclideanSpace ℝ (Fin 2) × ℝ → E,
        IsPLHomeomorphOn G (P ×ˢ Icc (0 : ℝ) 1) (C k) ∧
        (∀ x ∈ P, G (x, 0) = g x) ∧ G '' (P ×ˢ ({1} : Set ℝ)) = D (k + 1) ∧
        G (a, 1) = z (k + 1) ∧ G '' ({a} ×ˢ Icc (0 : ℝ) 1) = C k ∩ L.space := by
    intro k hk g hg hga
    obtain ⟨G, hG, hG0, hG1, hGa, hGaxis⟩ :=
      exists_isPLHomeomorphOn_circleCell_prism_marked K L hK hLK hL e he hinterior
        hP ha (↑k : Fin (m + 3)) hg hga
    refine ⟨G, hG, hG0, ?_, ?_, hGaxis⟩
    · simpa only [D, C, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, inter_comm] using hG1
    · simpa only [z, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
        dualFaceCrossing_comm] using hGa
  have hfar : ∀ i k, i + 1 < k → k ≤ m + 1 → Disjoint (C i) (C k) := by
    intro i k hik hk
    apply disjoint_left.mpr
    intro x hxi hxk
    have hne : (↑i : Fin (m + 3)) ≠ (↑k : Fin (m + 3)) := by
      intro h
      have hv := congrArg Fin.val h
      rw [hcast i (by omega), hcast k (by omega)] at hv
      omega
    have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
      (hLK (e (↑i : Fin (m + 3))).property) (hLK (e (↑k : Fin (m + 3))).property)
      ⟨x, hxi, hxk⟩
    have hadj := (he (↑i : Fin (m + 3)) (↑k : Fin (m + 3))).mpr ⟨e.injective.ne hne, hcomp⟩
    have hlt : (↑i : Fin (m + 3)) < (↑k : Fin (m + 3)) := by
      change (↑i : Fin (m + 3)).val < (↑k : Fin (m + 3)).val
      rw [hcast i (by omega), hcast k (by omega)]
      omega
    rw [SimpleGraph.cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hlt,
      Fin.sub_val_of_le hlt.le, hcast i (by omega), hcast k (by omega)] at hadj
    omega
  have hfinal : (⋃ k ≤ m + 1, C k) ∩ C (m + 2) = D 0 ∪ D (m + 2) := by
    have hzero : (0 : Fin (m + 3)) - 1 = ↑(m + 2) := by
      apply Fin.ext
      simp only [Fin.val_sub, Fin.val_zero, Fin.val_one, Fin.val_natCast]
      congr 1
    have hlast : (↑(m + 2) : Fin (m + 3)) - 1 = ↑(m + 1) := by
      apply Fin.ext
      rw [Fin.sub_val_of_le]
      · rw [hcast (m + 2) (by omega), hcast (m + 1) (by omega)]
        simp
      · change (1 : Fin (m + 3)).val ≤ _
        rw [Fin.val_one, hcast (m + 2) (by omega)]
        omega
    have hD0 : D 0 = C 0 ∩ C (m + 2) := by simp only [D, C, Nat.cast_zero, hzero]
    have hDlast : D (m + 2) = C (m + 2) ∩ C (m + 1) := by
      change C (m + 2) ∩ (derivedNeighborhoodCell K (e (↑(m + 2) - 1)).val).space = _
      rw [hlast]
    rw [hD0, hDlast]
    apply Subset.antisymm
    · rintro x ⟨hx, hlastx⟩
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      have hlt : (↑i : Fin (m + 3)) < (↑(m + 2) : Fin (m + 3)) := by
        change (↑i : Fin (m + 3)).val < (↑(m + 2) : Fin (m + 3)).val
        rw [hcast i (by omega), hcast (m + 2) (by omega)]
        omega
      have hcomp := subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter K
        (hLK (e (↑i : Fin (m + 3))).property)
        (hLK (e (↑(m + 2) : Fin (m + 3))).property) ⟨x, hxi, hlastx⟩
      have hadj := (he (↑i : Fin (m + 3)) (↑(m + 2) : Fin (m + 3))).mpr
        ⟨e.injective.ne (ne_of_lt hlt), hcomp⟩
      rw [SimpleGraph.cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hlt,
        Fin.sub_val_of_le hlt.le, hcast i (by omega), hcast (m + 2) (by omega)] at hadj
      have hiend : i = 0 ∨ i = m + 1 := by omega
      rcases hiend with rfl | rfl
      · exact Or.inl ⟨hxi, hlastx⟩
      · exact Or.inr ⟨hlastx, hxi⟩
    · rintro x (hx | hx)
      · exact ⟨mem_iUnion₂.mpr ⟨0, Nat.zero_le _, hx.1⟩, hx.2⟩
      · exact ⟨mem_iUnion₂.mpr ⟨m + 1, le_rfl, hx.2⟩, hx.1⟩
  have hclose : (↑(m + 3) : Fin (m + 3)) = 0 := by ext; simp
  obtain ⟨φ, hφ, hclosed, haxis⟩ := exists_cylindricalDiagram_of_prism_cycle_marked
    hP.isPolyhedron (interior_subset ha) (show IsPLHomeomorphOn g P (D 0) from hg) hga
    (m + 1) hproduce
    (fun k _ => by
      simp only [D, C, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, inter_comm])
    hfar hfinal
    (by simp only [D, C, show m + 1 + 2 = m + 3 by omega, hclose, Nat.cast_zero])
    (by simp only [z, show m + 1 + 2 = m + 3 by omega, hclose, Nat.cast_zero])
  have hcover : (⋃ k ≤ m + 2, C k) = (derivedNeighborhood K L).space := by
    rw [← iUnion_derivedNeighborhoodCell_space K L hLK]
    ext x
    constructor
    · intro hx
      obtain ⟨k, _, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨(e (↑k : Fin (m + 3))).val, (e _).property, hx⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, hi⟩ := e.surjective ⟨s, hs⟩
      refine mem_iUnion₂.mpr ⟨i.val, by omega, ?_⟩
      simpa only [C, Fin.cast_val_eq_self, hi] using hxs
  refine ⟨φ, hcover ▸ hφ, hclosed, ?_⟩
  rw [haxis, ← iUnion₂_inter, hcover,
    inter_eq_right.mpr (subcomplex_space_subset_derivedNeighborhood hLK)]

open Classical in
theorem exists_cylindricalDiagram_derivedNeighborhood_circle_eq_ends_marked
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    (hor : IsOrientable 3 K)
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsHPolytope P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    ∃ φ : EuclideanSpace ℝ (Fin 2) × ℝ → E,
      IsCylindricalDiagram φ P (derivedNeighborhood K L).space ∧
      (∀ x ∈ P, φ (x, 0) = φ (x, 1)) ∧ φ '' ({a} ×ˢ Icc (0 : ℝ) 1) = L.space := by
  let _ : Finite (derivedNeighborhood K L).faces :=
    (derivedNeighborhood_faces_finite K L).to_subtype
  obtain ⟨φ, hφ, hclosed, haxis⟩ :=
    exists_cylindricalDiagram_derivedNeighborhood_circle_marked K L hK hLK hL hconn
      hinterior hP ha
  obtain ⟨horN, -⟩ := exists_cylindricalDiagram_isOrientable_derivedNeighborhood_circle
    K L hK hLK hL hconn hor
  have hPball : IsPLBall 2 P := by simpa using hP.isPLBall ⟨a, ha⟩
  obtain ⟨g, hg, hends, hga⟩ := hφ.exists_endMap_id_preserving_axis_of_isOrientable
    hP hPball (derivedNeighborhood K L) (hK.derivedNeighborhood L) horN ha hclosed
  exact ⟨g, hg, hends, hga.trans haxis⟩

end MarkedCircleNeighborhoodBlock

section CylinderSpineBlock

open Set Metric

theorem IsCylindricalDiagram.isSpine_of_eq_ends
    {f : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 3)}
    {P : Set (EuclideanSpace ℝ (Fin 2))} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1))
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ interior P) :
    IsSpine S (f '' ({a} ×ˢ Icc (0 : ℝ) 1)) := by
  obtain ⟨r, hr⟩ := hP
  have hcell := hr.isTopologicalCellWithInterior
  rw [hr.image_stdSimplexBoundary, self_sdiff_frontier] at hcell
  obtain ⟨d, hd⟩ := hcell
  rw [hd] at ha
  obtain ⟨b, ⟨u, hu, hdu⟩, hba⟩ := ha
  have hdua : (d u : EuclideanSpace ℝ (Fin 2)) = a :=
    (congrArg Subtype.val hdu).trans hba
  obtain ⟨e, he⟩ := hf.exists_homeomorph_prod_circle_of_eq_ends
    (show IsPLBall 2 P from ⟨r, hr⟩).isPolyhedron.isCompact hends
  let T := (d.prodCongr planarCircleParam.symm).trans e.symm
  have huinterior : (u : EuclideanSpace ℝ (Fin 2)) ∈
      interior (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_zero_iff.mpr hu
  refine ⟨T, u, huinterior, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have hxa : x = a := hx
    subst x
    let q := (u, planarCircleParam (t : loopCircle))
    refine ⟨T q, ⟨q, rfl, rfl⟩, ?_⟩
    change (e.symm (d u, planarCircleParam.symm (planarCircleParam (t : loopCircle))) :
      EuclideanSpace ℝ (Fin 3)) = f (a, t)
    rw [Homeomorph.symm_apply_apply, he (d u) ⟨t, ht⟩, hdua]
  · rintro ⟨b, ⟨q, hq, rfl⟩, rfl⟩
    have hqu : q.1 = u := Subtype.ext hq
    obtain ⟨t, ht, htc⟩ := exists_lift_mem_Ico (planarCircleParam.symm q.2)
    refine ⟨(a, t), ⟨rfl, ht.1, ht.2.le⟩, ?_⟩
    change f (a, t) = (e.symm (d q.1, planarCircleParam.symm q.2) :
      EuclideanSpace ℝ (Fin 3))
    rw [hqu, ← htc, he (d u) ⟨t, ht.1, ht.2.le⟩, hdua]

end CylinderSpineBlock

section MarkedCircleTorusBlock

open Set Topology

noncomputable local instance markedCircleTorusDecidableEq :
    DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _

open Classical in
theorem isSpine_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space)
    (hinterior : ∀ s ∈ L.faces, s ∉ (boundaryComplex 3 K).faces)
    (hor : IsOrientable 3 K) : IsSpine (derivedNeighborhood K L).space L.space := by
  obtain ⟨T, hT, hTcard, h0T⟩ := exists_affineIndependent_openSimplex_superset 2
    (by simp) (isCompact_singleton.isBounded :
      Bornology.IsBounded ({0} : Set (EuclideanSpace ℝ (Fin 2))))
  have hP := isHPolytope_convexHull_of_affineIndependent T hT
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (convexHull ℝ (T : Set _)) := by
    rw [interior_convexHull_eq_openSimplex hT (by simpa using hTcard)]
    exact h0T (mem_singleton _)
  obtain ⟨φ, hφ, hends, haxis⟩ :=
    exists_cylindricalDiagram_derivedNeighborhood_circle_eq_ends_marked K L hK hLK hL
      hconn hinterior hor hP h0
  rw [← haxis]
  exact hφ.isSpine_of_eq_ends (by simpa using hP.isPLBall ⟨0, h0⟩) hends h0

open Classical in
theorem IsPLSphere.exists_solid_torus_neighborhood_with_spine_subset_of_isOpen
    {J O : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsPLSphere 1 J)
    (hO : IsOpen O) (hJO : J ⊆ O) :
    ∃ N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      N.space ⊆ O ∧ J ⊆ interior N.space ∧ IsSpine N.space J := by
  obtain ⟨L, hLfin, hLsp⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨T, hT, hTcard, hJT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp) hJ.isPolyhedron.isCompact.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKsp : K.space = convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall 3 K.space := hKsp.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hJK : J ⊆ interior K.space := by
    rw [hKsp, interior_convexHull_eq_openSimplex hT (by simpa using hTcard)]
    exact hJT
  have hLK : L.space ⊆ K.space := hLsp.subset.trans (hJK.trans interior_subset)
  obtain ⟨R, hRfin, hRsp, -, hRL⟩ := exists_simplicialComplex_space_union K L
  let _ : Finite R.faces := hRfin.to_subtype
  have hRspace : R.space = K.space := hRsp.trans (union_eq_self_of_subset_right hLK)
  have hRball : IsPLBall 3 R.space := hRspace.symm ▸ hKball
  let C := restrict R L.space
  let _ : Finite C.faces := (restrict_faces_finite R L.space).to_subtype
  have hCsp : C.space = J := hRL.space_eq.trans hLsp
  have hC : IsPLSphere 1 C.space := hCsp.symm ▸ hJ
  have hCR := restrict_faces_subset R L.space
  obtain ⟨R', hR', hR'fin, hCR', hsmall⟩ :=
    exists_isSubdivision_regularNeighborhoodIn_subset_of_isOpen R C hCR hO
      (hCsp.subset.trans hJO)
  let _ : Finite R'.faces := hR'fin.to_subtype
  have hR'ball : IsPLBall 3 R'.space := hR'.space_eq.symm ▸ hRball
  have hman := hR'ball.isCombinatorialManifoldWithBoundary
  have hCint : C.space ⊆ interior R'.space := by
    rw [hCsp, hR'.space_eq, hRspace]
    exact hJK
  have hinterior : ∀ s ∈ C.faces, s ∉ (boundaryComplex 3 R').faces := by
    intro s hs
    apply hman.notMem_boundaryComplex_faces_of_forall_mem_interior (by simp) (hCR' hs)
    intro v hv
    exact hCint (C.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
  refine ⟨derivedNeighborhood R' C, derivedNeighborhood_faces_finite R' C,
    hman.derivedNeighborhood C, ?_, ?_, ?_⟩
  · apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst x hx
    exact hsmall ((regularNeighborhoodIn R' C.space).convexHull_subset_space
      ⟨ht, t, ht, Finset.Subset.refl t, s.centroid ℝ id, hst,
        C.convexHull_subset_space hs (s.centroid_mem_convexHull
          (C.nonempty_of_mem_faces hs))⟩ hx)
  · intro x hx
    have hRx : R'.space ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hCint (hCsp.symm ▸ hx))
    have hNx := derivedNeighborhood_mem_nhdsWithin hCR' (hCsp.symm ▸ hx)
    rw [nhdsWithin_eq_nhds.mpr hRx] at hNx
    exact mem_interior_iff_mem_nhds.mpr hNx
  · rw [← hCsp]
    exact isSpine_derivedNeighborhood_circle R' C hman hCR' hC.isCombinatorialManifold
      hC.isConnected hinterior (isOrientable_of_isPLBall hR'ball)

theorem IsPLSphere.exists_solid_torus_neighborhood_with_spine
    {J : Set (EuclideanSpace ℝ (Fin 3))} (hJ : IsPLSphere 1 J) :
    ∃ N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      J ⊆ interior N.space ∧ IsSpine N.space J := by
  obtain ⟨N, hfin, hN, -, hJint, hspine⟩ :=
    hJ.exists_solid_torus_neighborhood_with_spine_subset_of_isOpen isOpen_univ (subset_univ _)
  exact ⟨N, hfin, hN, hJint, hspine⟩

end MarkedCircleTorusBlock

section SourceRimToriBlock

open Set Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type*} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]

private theorem exists_spine_image_inside_ball {N R : Set Ea} (hN : IsPLBall 3 N)
    (hR : IsPLSphere 1 R) (hRN : R ⊆ N) {f : Ea → E3}
    (hfc : ContinuousOn f N) (hfi : InjOn f N) (hRi : f '' R ⊆ interior (f '' N)) :
    ∃ S : Set E3, IsSpine S (f '' R) ∧ f '' R ⊆ interior S ∧ S ⊆ f '' N := by
  obtain ⟨Q, ρ, -, hρ⟩ := IsPLBall.exists_isPLHomeomorphOn_euclidean hN
  let v := ρ ∘ Function.invFunOn f N
  have hfb := hfi.bijOn_image
  have hvc : ContinuousOn v (f '' N) := hρ.isPiecewiseAffineOn.continuousOn.comp
    (continuousOn_invFunOn_image_of_isCompact hN.isPolyhedron.isCompact hfc hfi)
    hfb.surjOn.mapsTo_invFunOn
  have hvi : InjOn v (f '' N) := by
    intro x hx y hy hxy
    have hi := hρ.bijOn.injOn (hfb.surjOn.mapsTo_invFunOn hx)
      (hfb.surjOn.mapsTo_invFunOn hy) hxy
    exact (hfb.invOn_invFunOn.2 hx).symm.trans
      ((congrArg f hi).trans (hfb.invOn_invFunOn.2 hy))
  have hvQ : v '' interior (f '' N) ⊆ Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact hρ.bijOn.mapsTo (hfb.surjOn.mapsTo_invFunOn (interior_subset hx))
  have hvopen : IsOpen (v '' interior (f '' N)) :=
    invariance_of_domain_isOpen_image isOpen_interior (hvc.mono interior_subset)
      (hvi.mono interior_subset)
  have hρRi : ρ '' R ⊆ interior Q := by
    rintro _ ⟨x, hx, rfl⟩
    apply interior_maximal hvQ hvopen
    refine ⟨f x, hRi ⟨x, hx, rfl⟩, ?_⟩
    change ρ (Function.invFunOn f N (f x)) = ρ x
    rw [hfi.leftInvOn_invFunOn (hRN hx)]
  have hρR : IsPLSphere 1 (ρ '' R) :=
    hR.of_isPLHomeomorphOn (hρ.restrict hR.isPolyhedron hRN)
  obtain ⟨T, hTfin, -, hTQ, hRT, hspine⟩ :=
    hρR.exists_solid_torus_neighborhood_with_spine_subset_of_isOpen isOpen_interior hρRi
  let _ : Finite T.faces := hTfin.to_subtype
  let g := f ∘ Function.invFunOn ρ N
  have hgc : ContinuousOn g Q := hfc.comp hρ.isPiecewiseAffineOn_invFunOn.continuousOn
    hρ.symm.bijOn.mapsTo
  have hgi : InjOn g Q := fun x hx y hy hxy =>
    hρ.symm.bijOn.injOn hx hy
      (hfi (hρ.symm.bijOn.mapsTo hx) (hρ.symm.bijOn.mapsTo hy) hxy)
  have hTsub : T.space ⊆ Q := hTQ.trans interior_subset
  have hge : IsEmbedding (T.space.domRestrict g) := by
    let _ : CompactSpace T.space :=
      isCompact_iff_compactSpace.mp (SimplicialComplex.isCompact_geometricSpace T)
    exact ((hgc.mono hTsub).domRestrict.isClosedEmbedding
      (injOn_iff_injective.mp (hgi.mono hTsub))).isEmbedding
  have hgr : g '' (ρ '' R) = f '' R := by
    rw [image_image]
    apply EqOn.image_eq
    intro x hx
    change f (Function.invFunOn ρ N (ρ x)) = f x
    rw [hρ.bijOn.invOn_invFunOn.1 (hRN hx)]
  refine ⟨g '' T.space, hgr ▸ hspine.image_of_isEmbedding hge, ?_, ?_⟩
  · rw [← hgr]
    refine (image_mono hRT).trans (interior_maximal (image_mono interior_subset) ?_)
    exact invariance_of_domain_isOpen_image isOpen_interior
      (hgc.mono (interior_subset.trans hTsub)) (hgi.mono (interior_subset.trans hTsub))
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn ρ N x, hρ.symm.bijOn.mapsTo (hTsub hx), rfl⟩

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [TopologicalSpace M₂] [ChartedSpace E3 M₂] {U : Set M₁} {h : M₁ → M₂}

open Classical in
theorem exists_source_rim_torus
    (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) (hK : IsCombinatorialManifold 3 𝒦.complex)
    (s : SimplexIndex 𝒦 3) (c : OpenPartialHomeomorph M₂ E3)
    (hbodyc : h '' simplexBody 𝒦 s.1 ⊆ c.source) :
    ∃ (S : Set E3) (O : Set M₁), IsSpine S (c '' (h '' simplexRim 𝒦 s.1)) ∧
      IsOpen O ∧ simplexRim 𝒦 s.1 ⊆ O ∧ O ⊆ U ∧
      h '' O ⊆ c.source ∧ c '' (h '' O) ⊆ interior S := by
  have hhc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhi : InjOn h U := fun x hx y hy hxy =>
    congrArg Subtype.val (@hh.injective ⟨x, hx⟩ ⟨y, hy⟩ hxy)
  let D := convexHull ℝ (s.1 : Set Ea)
  let R : Set Ea := ⋃ v ∈ s.1, convexHull ℝ ((s.1.erase v : Finset Ea) : Set Ea)
  have hD : IsPLBall 2 D :=
    isPLBall_convexHull_of_affineIndependent s.1 (𝒦.complex.indep s.2.1) s.2.2
  have hR : IsPLSphere 1 R :=
    isPLSphere_biUnion_erase s.1 (𝒦.complex.indep s.2.1) s.2.2
  have hRD : R ⊆ D := iUnion₂_subset fun v _ =>
    convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset v s.1))
  have hDK : D ⊆ 𝒦.complex.space := 𝒦.complex.convexHull_subset_space s.2.1
  have hrim : simplexRim 𝒦 s.1 = 𝒦.map '' R := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨τ, hτ, a, ha, rfl⟩ := mem_iUnion₂.mp hx
      obtain ⟨v, hvs, hvτ⟩ := Finset.exists_of_ssubset hτ
      refine ⟨a, mem_iUnion₂.mpr ⟨v, hvs, convexHull_mono ?_ ha⟩, rfl⟩
      intro z hz
      rw [Finset.coe_erase]
      exact ⟨Finset.coe_subset.mpr hτ.subset hz,
        fun hzv => hvτ ((mem_singleton_iff.mp hzv) ▸ hz)⟩
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨v, hv, hav⟩ := mem_iUnion₂.mp ha
      exact mem_iUnion₂.mpr ⟨s.1.erase v, Finset.erase_ssubset hv, a, hav, rfl⟩
  have hmapU : MapsTo 𝒦.map 𝒦.complex.space U := 𝒦.bijOn.mapsTo
  have hGc : ContinuousOn (h ∘ 𝒦.map) 𝒦.complex.space := hhc.comp 𝒦.continuousOn hmapU
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.mp hGc c.source c.open_source
  have hDV : D ⊆ V := by
    intro x hx
    have hx' : x ∈ (h ∘ 𝒦.map) ⁻¹' c.source ∩ 𝒦.complex.space :=
      ⟨hbodyc ⟨𝒦.map x, ⟨x, hx, rfl⟩, rfl⟩, hDK hx⟩
    rw [hVeq] at hx'
    exact hx'.1
  obtain ⟨N, hN, hDN, hNK', hNn⟩ :=
    𝒦.exists_isPLBall_nhdsWithin_space_of_isPLBall_two hK hD hDK hV hDV
  have hNK : N ⊆ 𝒦.complex.space := fun x hx => (hNK' hx).1
  have hNc : h '' (𝒦.map '' N) ⊆ c.source := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : x ∈ V ∩ 𝒦.complex.space := ⟨(hNK' hx).2, hNK hx⟩
    rw [← hVeq] at hx'
    exact hx'.1
  have hNU : 𝒦.map '' N ⊆ U := image_subset_iff.mpr fun x hx => hmapU (hNK hx)
  have hDint : 𝒦.map '' D ⊆ interior (𝒦.map '' N) := by
    rintro _ ⟨x, hx, rfl⟩
    have hpre : (Subtype.val : 𝒦.complex.space → Ea) ⁻¹' N ∈
        𝓝 (⟨x, hDK hx⟩ : 𝒦.complex.space) := preimage_coe_mem_nhds_subtype.mpr (hNn x hx)
    have himage := 𝒦.isEmbedding.isInducing.image_mem_nhdsWithin hpre
    have hrange : range (fun z : 𝒦.complex.space => 𝒦.map z) = U := by
      change range (𝒦.map ∘ (Subtype.val : 𝒦.complex.space → Ea)) = U
      rw [range_comp, Subtype.range_coe, 𝒦.bijOn.image_eq]
    rw [hrange, nhdsWithin_eq_nhds.mpr (hU.mem_nhds (hmapU (hDK hx)))] at himage
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset himage (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩)
  let f := c ∘ h ∘ 𝒦.map
  have hfc : ContinuousOn f N := c.continuousOn.comp (hGc.mono hNK)
    (fun x hx => hNc ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  have hfi : InjOn f N := by
    intro x hx y hy hxy
    exact 𝒦.bijOn.injOn (hNK hx) (hNK hy) (hhi (hmapU (hNK hx)) (hmapU (hNK hy))
      (c.injOn (hNc ⟨_, ⟨x, hx, rfl⟩, rfl⟩) (hNc ⟨_, ⟨y, hy, rfl⟩, rfl⟩) hxy))
  have hRi : f '' R ⊆ interior (f '' N) := by
    have hsrc : h '' interior (𝒦.map '' N) ⊆ c.source :=
      (image_mono interior_subset).trans hNc
    have hopen : IsOpen (c '' (h '' interior (𝒦.map '' N))) :=
      c.isOpen_image_of_subset_source
        (isOpen_image_of_continuousOn_injOn (E := E3) isOpen_interior
          (hhc.mono (interior_subset.trans hNU)) (hhi.mono (interior_subset.trans hNU))) hsrc
    have hsub : c '' (h '' interior (𝒦.map '' N)) ⊆ f '' N := by
      simpa only [f, image_comp] using image_mono (f := c) (image_mono (f := h)
        (interior_subset : interior (𝒦.map '' N) ⊆ 𝒦.map '' N))
    rintro _ ⟨x, hx, rfl⟩
    exact interior_maximal hsub hopen ⟨_, ⟨_, hDint ⟨x, hRD hx, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨S, hspine, hRint, -⟩ := exists_spine_image_inside_ball hN hR (hRD.trans hDN) hfc hfi hRi
  have hfr : f '' R = c '' (h '' simplexRim 𝒦 s.1) := by rw [hrim]; simp only [f, image_comp]
  rw [hfr] at hspine hRint
  let O := U ∩ h ⁻¹' (c.source ∩ c ⁻¹' interior S)
  refine ⟨S, O, hspine, hhc.isOpen_inter_preimage hU (c.isOpen_inter_preimage isOpen_interior),
    ?_, inter_subset_left, ?_, ?_⟩
  · intro x hx
    have hxD : x ∈ simplexBody 𝒦 s.1 := by rw [hrim] at hx; exact image_mono hRD hx
    obtain ⟨z, hz, rfl⟩ := hxD
    exact ⟨hmapU (hDK hz), hbodyc ⟨_, ⟨z, hz, rfl⟩, rfl⟩,
      hRint ⟨_, ⟨_, hx, rfl⟩, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hx.2.1
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hx.2.2

section CarrierFamily

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {X Y : Type u} [TopologicalSpace X] [ChartedSpace E3 X]
  [MetricSpace Y] [ChartedSpace E3 Y] {V : Set X} {g : X → Y}

open Classical in
theorem exists_source_rim_tori
    (hV : IsOpen V) (hg : IsEmbedding (V.domRestrict g))
    (𝒦 : LocallyFinitePLPieceIn A 3 X V) (hK : IsCombinatorialManifold 3 𝒦.complex)
    {η : X → ℝ} {H : Finset A → Set Y} (hH : CarrierControl V 𝒦 g η H) :
    ∃ (ct : SimplexIndex 𝒦 3 → OpenPartialHomeomorph Y E3)
      (Sd : SimplexIndex 𝒦 3 → Set E3)
      (O : SimplexIndex 𝒦 3 → Set X),
      (∀ s, ct s ∈ (plGroupoid 3).maximalAtlas Y ∧ H s.1 ⊆ (ct s).source) ∧
      (∀ s, IsSpine (Sd s) (ct s '' (g '' simplexRim 𝒦 s.1))) ∧
      (∀ s, IsOpen (O s)) ∧ (∀ s, simplexRim 𝒦 s.1 ⊆ O s) ∧
      (∀ s, O s ⊆ V) ∧ (∀ s, g '' O s ⊆ (ct s).source) ∧
      ∀ s, ct s '' (g '' O s) ⊆ interior (Sd s) := by
  have hchart : ∀ s : SimplexIndex 𝒦 3,
      ∃ c ∈ (plGroupoid 3).maximalAtlas Y, H s.1 ⊆ c.source :=
    fun s => hH.2.2.2.2.2 s.1 s.2.1
  choose ct hct hHct using hchart
  have hbody : ∀ s : SimplexIndex 𝒦 3,
      g '' simplexBody 𝒦 s.1 ⊆ (ct s).source := by
    intro s
    apply Subset.trans _ (hHct s)
    apply Subset.trans _ interior_subset
    apply Subset.trans _ (hH.1 s.1 s.2.1)
    apply image_mono
    obtain ⟨a, ha⟩ := 𝒦.complex.nonempty_of_mem_faces s.2.1
    exact fun x hx => mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨s.1, ⟨s.2.1, ha⟩, hx⟩⟩
  have htorus := fun s => exists_source_rim_torus hV hg 𝒦 hK s (ct s) (hbody s)
  choose Sd O hspine hOopen hRO hOV hOct hOSd using htorus
  exact ⟨ct, Sd, O, fun s => ⟨hct s, hHct s⟩, hspine, hOopen, hRO, hOV, hOct, hOSd⟩

end CarrierFamily

end SourceRimToriBlock

section BufferedGraphSubdivisionBlock

open Set Topology

universe u v

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] {M₂ : Type v} [PseudoMetricSpace M₂] {U W : Set M₁} {h : M₁ → M₂}

theorem exists_graph_subdivision_with_image_diameter_and_buffer_control
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W) (hh : ContinuousOn h U)
    (B : SimplexIndex 𝒦 3 → Set M₁) (hB : ∀ s, IsOpen (B s))
    (hrim : ∀ s, simplexRim 𝒦 s.1 ⊆ B s)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (car : VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, CarrierSupport 𝒦' w.1 ⊆ CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      (∀ w : VertexIndex 𝒦 𝒦', CarrierSupport 𝒦' w.1 ⊆ W) ∧
      (∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
        Incident w.1 s.1 → CarrierSupport 𝒦' w.1 ⊆ B s) ∧
      ∀ s ∈ 𝒦'.complex.faces, ∀ x ∈ CarrierSupport 𝒦' s,
        ∀ y ∈ CarrierSupport 𝒦' s, ∀ z ∈ CarrierSupport 𝒦' s,
          dist (h y) (h z) < ψ x := by
  let O : U → Set M₁ := fun p =>
    (U ∩ h ⁻¹' Metric.ball (h p) (ψ p / 8)) ∩ (U ∩ ψ ⁻¹' Ioi (ψ p / 2))
  have hO : ∀ p, IsOpen (O p) := fun p =>
    (hh.isOpen_inter_preimage hU Metric.isOpen_ball).inter
      (hψc.isOpen_inter_preimage hU isOpen_Ioi)
  have hcover : U ⊆ ⋃ p, O p := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ⟨hx, ?_⟩, hx, ?_⟩
    · change dist (h x) (h x) < ψ x / 8
      rw [dist_self]
      exact div_pos (hψpos x hx) (by norm_num)
    · change ψ x / 2 < ψ x
      linarith [hψpos x hx]
  obtain ⟨𝒦', car, hsub, hmap, hman, hsmall, hcar, hbody, hsupp, hfin, hW', hbuffer⟩ :=
    exists_graph_subdivision_with_incident_buffer_control hU 𝒦 h𝒦 hW hΓW
      B hB hrim O hO hcover
  refine ⟨𝒦', car, hsub, hmap, hman, hcar, hbody, hsupp, hfin, hW', hbuffer, ?_⟩
  intro s hs x hx y hy z hz
  obtain ⟨p, hp⟩ := hsmall s hs
  have hyball : dist (h y) (h p) < ψ p / 8 := (hp hy).1.2
  have hzball : dist (h z) (h p) < ψ p / 8 := (hp hz).1.2
  have hxscale : ψ p / 2 < ψ x := (hp hx).2.2
  have hpos : 0 < ψ p := hψpos p p.2
  calc
    dist (h y) (h z) ≤ dist (h y) (h p) + dist (h z) (h p) := by
      simpa only [dist_comm (h p) (h z)] using dist_triangle (h y) (h p) (h z)
    _ < ψ x := by linarith

end BufferedGraphSubdivisionBlock

section ControlledGraphCoreBlock

open Set Topology

universe u v

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] {M₂ : Type v} [PseudoMetricSpace M₂] {U W : Set M₁} {h : M₁ → M₂}

theorem exists_controlled_graph_core
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W) (hh : ContinuousOn h U)
    (B : SimplexIndex 𝒦 3 → Set M₁) (hB : ∀ s, IsOpen (B s))
    (hrim : ∀ s, simplexRim 𝒦 s.1 ⊆ B s)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (car : VertexIndex 𝒦 𝒦' → Finset Ea),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ w, IsPLCellOn 3 (graphVertexCell 𝒦 𝒦' w)
        (graphVertexBoundary 𝒦 𝒦' w)) ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3)
        (⋃ w, graphVertexCell 𝒦 𝒦' w) (graphSkeletonSpace 𝒦) U ∧
      (⋃ w, graphVertexCell 𝒦 𝒦' w) ⊆ W ∧
      (∀ x ∈ U, ∃ V ∈ 𝓝 x, {w : VertexIndex 𝒦 𝒦' |
        (graphVertexCell 𝒦 𝒦' w ∩ V).Nonempty}.Finite) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ graphVertexCell 𝒦 𝒦' w) ∧
      (∀ w, graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦' w.1) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      (∀ w t, t ∈ 𝒦.complex.faces →
        ((graphVertexCell 𝒦 𝒦' w ∩ simplexBody 𝒦 t).Nonempty ↔
          Incident w.1 t)) ∧
      (∀ w t, t ∈ 𝒦.complex.faces → Incident w.1 t →
        graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦 t) ∧
      (∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
        Incident w.1 s.1 → graphVertexCell 𝒦 𝒦' w ⊆ B s) ∧
      ∀ w, ∀ x ∈ graphVertexCell 𝒦 𝒦' w,
        ∀ y ∈ graphVertexCell 𝒦 𝒦' w, ∀ z ∈ graphVertexCell 𝒦 𝒦' w,
          dist (h y) (h z) < ψ x := by
  classical
  obtain ⟨𝒦₀, _, hsub₀, hmap₀, hman₀, _, _, _, _, hW₀, hB₀, hsmall₀⟩ :=
    exists_graph_subdivision_with_image_diameter_and_buffer_control hU 𝒦 h𝒦 hW hΓW hh
      B hB hrim ψ hψc hψpos
  let 𝒦' := 𝒦₀.subdivide (secondDerived 𝒦₀.complex)
    (secondDerived_isSubdivision 𝒦₀.complex) 𝒦₀.locallyFinite_secondDerived
  have hsub' : IsSubdivision 𝒦'.complex 𝒦₀.complex :=
    secondDerived_isSubdivision 𝒦₀.complex
  have hsub : IsSubdivision 𝒦'.complex 𝒦.complex := hsub'.trans hsub₀
  have hmap : 𝒦'.map = 𝒦.map := hmap₀
  have hman := isCombinatorialManifold_of_locallyFinitePLPieceIn hU 𝒦'
  obtain ⟨a, hasupport, haincident⟩ :=
    exists_graph_refinement_control hsub₀ hmap₀ hsub' rfl
  obtain ⟨carF, hcarF, hcontain, hsupp, hfinite⟩ :=
    exists_finite_subdivision_carrier_assignment hsub hmap
  let f : VertexIndex 𝒦 𝒦' → 𝒦'.complex.faces := fun w => ⟨w.1, w.2.1⟩
  have hf : Function.Injective f := by
    intro w z hwz
    apply Subtype.ext
    exact congrArg (fun s : 𝒦'.complex.faces => s.1) hwz
  let car := carF ∘ f
  have hcell := isPLCellOn_graphVertexCell hsub hmap
    hman.isCombinatorialManifoldWithBoundary
  have hCsupp : ∀ w, graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦' w.1 :=
    graphVertexCell_subset_carrierSupport
  have hCcoarse : ∀ w, graphVertexCell 𝒦 𝒦' w ⊆
      CarrierSupport 𝒦₀ (a w).1 := fun w => (hCsupp w).trans (hasupport w)
  refine ⟨𝒦', car, hsub, hmap, hman, hcell,
    isLocallyFiniteRegularNeighborhoodOf_graphVertexCells hU
      hman₀.isCombinatorialManifoldWithBoundary hsub hmap rfl rfl,
    iUnion_subset (fun w => (hCcoarse w).trans (hW₀ (a w))),
    locallyFinite_graphVertexCell 𝒦 𝒦', simplexBody_subset_graphVertexCell,
    hCsupp, fun w => hcarF (f w), ?_, fun w => (hCsupp w).trans (hsupp (f w)),
    fun t => (hfinite t).preimage hf.injOn, ?_, ?_, ?_, ?_⟩
  · intro w
    change 𝒦'.map '' convexHull ℝ (w.1 : Set Ea) ⊆
      𝒦.map '' convexHull ℝ (car w : Set Ea)
    rw [hmap]
    exact image_mono (hcontain (f w))
  · exact fun w t ht => graphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w ht
  · exact fun w t ht => graphVertexCell_subset_incident_carrierSupport hsub hmap w ht
  · intro w s hws
    exact (hCcoarse w).trans (hB₀ (a w) s (haincident w s.1 s.2.1 hws))
  · intro w x hx y hy z hz
    exact hsmall₀ (a w).1 (a w).2.1 x (hCcoarse w hx) y (hCcoarse w hy)
      z (hCcoarse w hz)

end ControlledGraphCoreBlock

section Headline
universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U W : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ} {H : Finset Ea → Set M₂}

theorem exists_controlled_graph_neighborhood_with_outer_tori
    (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U) (h𝒦 : IsCombinatorialManifold 3 𝒦.complex)
    (hH : CarrierControl U 𝒦 h η H) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U)
      (car : VertexIndex 𝒦 𝒦' → Finset Ea)
      (Q : VertexIndex 𝒦 𝒦' → Set M₂)
      (ct : SimplexIndex 𝒦 3 →
        OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)))
      (Sd : SimplexIndex 𝒦 3 → Set (EuclideanSpace ℝ (Fin 3))),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ w, IsPLCellOn 3 (graphVertexCell 𝒦 𝒦' w)
        (graphVertexBoundary 𝒦 𝒦' w)) ∧
      IsLocallyFiniteRegularNeighborhoodOf (n := 3)
        (⋃ w, graphVertexCell 𝒦 𝒦' w) (graphSkeletonSpace 𝒦) U ∧
      (⋃ w, graphVertexCell 𝒦 𝒦' w) ⊆ W ∧
      (∀ x ∈ U, ∃ V ∈ 𝓝 x, {w : VertexIndex 𝒦 𝒦' |
        (graphVertexCell 𝒦 𝒦' w ∩ V).Nonempty}.Finite) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ graphVertexCell 𝒦 𝒦' w) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      (∀ w, h '' graphVertexCell 𝒦 𝒦' w ⊆ interior (Q w)) ∧
      (∀ w, Q w ⊆ H (car w)) ∧
      (∀ w, ∀ x ∈ graphVertexCell 𝒦 𝒦' w, ∀ y ∈ Q w, ∀ z ∈ Q w,
        dist y z < ψ x) ∧
      (∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
        (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1) ∧
      (∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
        Incident w.1 s.1 → Q w ⊆ interior (H s.1)) ∧
      OuterTorus 𝒦 𝒦' h Q ct Sd := by
  obtain ⟨ct, Sd, B, hct, hspine, hB, hrim, -, hBc, hBS⟩ :=
    exists_source_rim_tori hU hh 𝒦 h𝒦 hH
  obtain ⟨𝒦', car, hsub, hmap, hman, hcell, hN, hNW, hlf, hmarker, -, hcar, -, hCcar,
    hfinite, -, -, hCB, hsmall⟩ :=
    exists_controlled_graph_core hU 𝒦 h𝒦 hW hΓW
      (continuousOn_iff_continuous_domRestrict.mpr hh.continuous) B hB hrim ψ hψc hψpos
  have hbuffer : ∀ (w : VertexIndex 𝒦 𝒦') (s : SimplexIndex 𝒦 3),
      Incident w.1 s.1 → h '' graphVertexCell 𝒦 𝒦' w ⊆
        (ct s).source ∩ (ct s) ⁻¹' interior (Sd s) := by
    intro w s hws y hy
    have hyB := image_mono (hCB w s hws) hy
    exact ⟨hBc s hyB, hBS s (mem_image_of_mem (ct s) hyB)⟩
  obtain ⟨Q, hQ, htorus⟩ := exists_outer_torus_carriers hU hh hH.1 hsub hmap
    hman.isCombinatorialManifoldWithBoundary car hcar hCcar ψ hψc hsmall ct
    (fun s => (hct s).1) Sd hspine hbuffer
  exact ⟨𝒦', car, Q, ct, Sd, hsub, hmap, hman, hcell, hN, hNW, hlf, hmarker, hcar,
    hCcar, hfinite, fun w => (hQ w).2.1, fun w => (hQ w).2.2.1,
    fun w => (hQ w).2.2.2.1, fun w => (hQ w).2.2.2.2.1,
    fun w => (hQ w).2.2.2.2.2, htorus⟩

end Headline

end DifferentialGeometry.Topology.PiecewiseLinear

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCoreComplex
public import DifferentialGeometry.Topology.PiecewiseLinear.CarrierSupportLocallyFinite
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSubdivisionTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteDerivedNeighborhood
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteGraphDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFinitePieceRestriction
public import DifferentialGeometry.Topology.PiecewiseLinear.SubdivisionCarriers
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u v

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] {M₂ : Type v} [PseudoMetricSpace M₂] {U W : Set M₁} {h : M₁ → M₂}

theorem exists_graph_subdivision_with_image_diameter_control
    (hU : IsOpen U) (𝒦 : LocallyFinitePLPieceIn Ea 3 M₁ U)
    (h𝒦 : IsCombinatorialManifold 3 𝒦.complex) (hW : IsOpen W)
    (hΓW : graphSkeletonSpace 𝒦 ⊆ W) (hh : ContinuousOn h U)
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
  obtain ⟨𝒦', car, hsub, hmap, hman, hsmall, hcar, hbody, hsupport, hfinite, hsupportW⟩ :=
    exists_graph_subdivision_with_finite_carrier_assignment hU 𝒦 h𝒦 hW hΓW O hO hcover
  refine ⟨𝒦', car, hsub, hmap, hman, hcar, hbody, hsupport, hfinite, hsupportW, ?_⟩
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

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem graphDualCell_inter_convexHull_nonempty_iff_of_subdivision
    {K K' : Geometry.SimplicialComplex ℝ E} (hsub : IsSubdivision K' K)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ K'.faces)
    {v : E} (hv : {v} ∈ L.faces) {t : Finset E} (ht : t ∈ K.faces) :
    ((graphDualCell K' L v).space ∩ convexHull ℝ (t : Set E)).Nonempty ↔
      v ∈ convexHull ℝ (t : Set E) := by
  classical
  constructor
  · rintro ⟨x, hxD, hxt⟩
    obtain ⟨s, hs, hxs, hst⟩ := hsub.exists_face_subset_of_mem ht hxt
    have hxdual := graphDualCell_space_subset_closedStar K' L v hxD
    rw [closedStar_barycentricSubdivision_eq_dualCell K' (hL hv)] at hxdual
    have hvs := subset_of_mem_dualCell_of_mem_convexHull K' (hL hv) hs hxdual hxs
    exact hst (subset_convexHull ℝ _ (Finset.singleton_subset_iff.mp hvs))
  · intro hvt
    exact ⟨v, mem_graphDualCell_space_of_singleton_mem K' L hL hv, hvt⟩

theorem image_graphDualCell_inter_simplexBody_nonempty_iff
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn E 3 M U}
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ 𝒦'.complex.faces)
    {v : E} (hv : {v} ∈ L.faces) {t : Finset E} (ht : t ∈ 𝒦.complex.faces) :
    (𝒦'.map '' (graphDualCell 𝒦'.complex L v).space ∩ simplexBody 𝒦 t).Nonempty ↔
      v ∈ convexHull ℝ (t : Set E) := by
  classical
  constructor
  · rintro ⟨z, ⟨x, hx, hxz⟩, y, hy, hyz⟩
    have hxK : x ∈ 𝒦.complex.space := by
      rw [← hsub.space_eq]
      exact derivedNeighborhood_space_subset 𝒦'.complex L
        (graphDualCell_space_subset 𝒦'.complex L v hx)
    have heq : x = y := 𝒦.bijOn.injOn hxK (𝒦.complex.convexHull_subset_space ht hy)
      (by simpa only [hmap] using hxz.trans hyz.symm)
    apply (graphDualCell_inter_convexHull_nonempty_iff_of_subdivision hsub L hL hv ht).mp
    exact ⟨x, hx, heq.symm ▸ hy⟩
  · intro hvt
    refine ⟨𝒦'.map v, mem_image_of_mem _
      (mem_graphDualCell_space_of_singleton_mem 𝒦'.complex L hL hv), v, hvt, ?_⟩
    rw [hmap]

theorem image_graphDualCell_subset_carrierSupport
    {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (L : Geometry.SimplicialComplex ℝ Ea) {v : Ea} (hv : {v} ∈ 𝒦'.complex.faces)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) (hvt : v ∈ convexHull ℝ (t : Set Ea)) :
    𝒦'.map '' (graphDualCell 𝒦'.complex L v).space ⊆ CarrierSupport 𝒦 t := by
  classical
  apply Subset.trans (b := CarrierSupport 𝒦' {v})
  · rintro y ⟨x, hx, rfl⟩
    have hxK := derivedNeighborhood_space_subset 𝒦'.complex L
      (graphDualCell_space_subset 𝒦'.complex L v hx)
    obtain ⟨s, hs, hxs⟩ := 𝒦'.complex.mem_space_iff.mp hxK
    have hxdual := graphDualCell_space_subset_closedStar 𝒦'.complex L v hx
    rw [closedStar_barycentricSubdivision_eq_dualCell 𝒦'.complex hv] at hxdual
    have hvs := subset_of_mem_dualCell_of_mem_convexHull 𝒦'.complex hv hs hxdual hxs
    exact mem_iUnion₂.mpr ⟨v, by simp, mem_iUnion₂.mpr
      ⟨s, ⟨hs, Finset.singleton_subset_iff.mp hvs⟩, x, hxs, rfl⟩⟩
  · apply carrierSupport_subset_of_subdivision hsub hmap ht
    simpa using hvt

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Function Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem splittingDisk_space_subset (K : Geometry.SimplicialComplex ℝ E)
    {e : Finset E} (he : e ∈ K.faces) : (splittingDisk K e he).space ⊆ K.space :=
  (space_mono_of_faces_subset (splittingDisk_faces_subset K he)).trans
    (secondDerived_isSubdivision K).space_eq.subset

open Classical in
theorem vertex_mem_of_graphDualCell_inter_splittingDisk_nonempty
    (K L : Geometry.SimplicialComplex ℝ E) (hL : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces)
    {e : Finset E} (he : e ∈ K.faces) (hc : e.card = 2)
    (hne : ((graphDualCell K L v).space ∩ (splittingDisk K e he).space).Nonempty) :
    v ∈ e := by
  obtain ⟨x, hxC, hxD⟩ := hne
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openSimplex (splittingDisk K e he) hxD
  have huC := mem_faces_of_mem_openSimplex_of_mem_space
    ((graphDualCell_faces_subset K L v).trans (derivedNeighborhood_faces_subset K L))
    (splittingDisk_faces_subset K he hu) hxu hxC
  obtain ⟨D, hD, hDne, rfl⟩ := splittingDisk_faces_subset K he hu
  have hDe := ((mem_splittingDisk_faces_iff_of_flag he hD hDne).mp hu).1
  obtain ⟨hmeet, hDv⟩ := (mem_graphDualCell_faces_iff_of_flag L (hL hv) hD hDne).mp huC
  obtain ⟨s, hs⟩ := hDne
  obtain ⟨t, ht, hct⟩ := hmeet s hs
  have het := subset_of_mem_dualCell_of_mem_convexHull K he (hL ht)
    ((dualCell K e he).convexHull_subset_space (hDe s hs) (subset_convexHull ℝ _ hct))
    (t.centroid_mem_convexHull (L.nonempty_of_mem_faces ht))
  have hvt := subset_of_mem_dualCell_of_mem_convexHull K (hL hv) (hL ht)
    ((dualCell K {v} (hL hv)).convexHull_subset_space (hDv s hs)
      (subset_convexHull ℝ _ hct))
    (t.centroid_mem_convexHull (L.nonempty_of_mem_faces ht))
  have het' : e = t := Finset.eq_of_subset_of_card_le het (hc ▸ hcard t ht)
  rw [het']
  exact Finset.singleton_subset_iff.mp hvt

open Classical in
theorem LocallyFinitePLPieceIn.isPLCellOn_graphDualCell [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {Y : Set X} (T : LocallyFinitePLPieceIn E 3 X Y)
    (L : Geometry.SimplicialComplex ℝ E)
    (hK : IsCombinatorialManifoldWithBoundary 3 T.complex)
    (hL : L.faces ⊆ T.complex.faces) (hcard : ∀ s ∈ L.faces, s.card ≤ 2)
    {v : E} (hv : {v} ∈ L.faces) :
    IsPLCellOn 3 (T.map '' (graphDualCell T.complex L v).space)
      (T.map '' (boundaryComplex 3 (graphDualCell T.complex L v)).space) :=
  T.isPLCellOn_image_boundaryComplex _ (T.graphDualCell_faces_finite L (hL hv))
    ((graphDualCell_space_subset T.complex L v).trans
      (derivedNeighborhood_space_subset T.complex L)) (by omega)
    (T.isPLBall_graphDualCell L hK hL hcard hv)

open Classical in
theorem LocallyFinitePLPieceIn.isPLCellOn_splittingDisk [FiniteDimensional ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {Y : Set X} (T : LocallyFinitePLPieceIn E 3 X Y)
    (hK : IsCombinatorialManifold 3 T.complex)
    (e : {s : Finset E // s ∈ T.complex.faces ∧ s.card = 2}) :
    IsPLCellOn 2 (T.map '' (splittingDisk T.complex e e.2.1).space)
      (T.map '' (boundaryComplex 2 (splittingDisk T.complex e e.2.1)).space) :=
  T.isPLCellOn_image_boundaryComplex _ (T.splittingDisk_faces_finite e)
    (splittingDisk_space_subset T.complex e.2.1) (by omega)
    (T.isPLBall_splittingDisk (n := 2) (k := 1) hK e.2.1 e.2.2 (by omega))

open Classical in
theorem LocallyFinitePLPieceIn.image_graphDualCell_inter
    {X : Type*} {n : ℕ} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) (L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ T.complex.faces) (hcard : ∀ s ∈ L.faces, s.card ≤ 2)
    {v w : E} (hvw : v ≠ w) (he : {v, w} ∈ L.faces) :
    (T.map '' (graphDualCell T.complex L v).space) ∩
      (T.map '' (graphDualCell T.complex L w).space) =
      T.map '' (splittingDisk T.complex {v, w} (hL he)).space := by
  rw [← T.bijOn.injOn.image_inter
    ((graphDualCell_space_subset T.complex L v).trans
      (derivedNeighborhood_space_subset T.complex L))
    ((graphDualCell_space_subset T.complex L w).trans
      (derivedNeighborhood_space_subset T.complex L)),
    graphDualCell_space_inter T.complex L hL hcard hvw he]

open Classical in
theorem LocallyFinitePLPieceIn.disjoint_image_graphDualCell
    {X : Type*} {n : ℕ} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) (L : Geometry.SimplicialComplex ℝ E)
    (hL : L.faces ⊆ T.complex.faces) (hcard : ∀ s ∈ L.faces, s.card ≤ 2)
    {v w : E} (hv : {v} ∈ L.faces) (hw : {w} ∈ L.faces) (hvw : v ≠ w)
    (he : {v, w} ∉ L.faces) :
    Disjoint (T.map '' (graphDualCell T.complex L v).space)
      (T.map '' (graphDualCell T.complex L w).space) := by
  have hdis := disjoint_iff_inter_eq_empty.mpr
    (graphDualCell_space_inter_eq_empty T.complex L hL hcard hv hw hvw he)
  exact hdis.image T.bijOn.injOn
    ((graphDualCell_space_subset T.complex L v).trans
      (derivedNeighborhood_space_subset T.complex L))
    ((graphDualCell_space_subset T.complex L w).trans
      (derivedNeighborhood_space_subset T.complex L))

open Classical in
theorem LocallyFinitePLPieceIn.pairwise_disjoint_image_splittingDisk
    {X : Type*} {n : ℕ} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) :
    Pairwise (Disjoint on fun e : {s : Finset E // s ∈ T.complex.faces ∧ s.card = 2} =>
      T.map '' (splittingDisk T.complex e e.2.1).space) := by
  intro e f hef
  exact (disjoint_splittingDisk_space T.complex e.2.1 f.2.1
    (fun h => hef (Subtype.ext h)) (e.2.2.trans f.2.2.symm)).image T.bijOn.injOn
    (splittingDisk_space_subset T.complex e.2.1)
    (splittingDisk_space_subset T.complex f.2.1)

open Classical in
theorem LocallyFinitePLPieceIn.locallyFinite_image_splittingDisk
    {X : Type*} {n : ℕ} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) :
    ∀ x ∈ Y, ∃ V ∈ 𝓝 x,
      {e : {s : Finset E // s ∈ T.complex.faces ∧ s.card = 2} |
        (T.map '' (splittingDisk T.complex e e.2.1).space ∩ V).Nonempty}.Finite := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := T.bijOn.surjOn hx
  obtain ⟨W, hW, hfin⟩ := T.locallyFinite_splittingDisk ⟨p, hp⟩
  rw [T.isEmbedding.isInducing.nhds_eq_comap] at hW
  obtain ⟨V, hV, hVW⟩ := Filter.mem_comap.mp hW
  refine ⟨V, hV, hfin.subset ?_⟩
  rintro e ⟨y, ⟨z, hz, rfl⟩, hyV⟩
  exact ⟨⟨z, splittingDisk_space_subset T.complex e.2.1 hz⟩, hz, hVW hyV⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

theorem IsCompact.exists_isOpen_image_neighborhood_dist_lt
    {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {C : Set X} (hC : IsCompact C) {h : X → Y} (hh : ContinuousOn h C)
    {ψ : X → ℝ} (hψ : ContinuousOn ψ C)
    (hsmall : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, dist (h y) (h z) < ψ x)
    {O : Set Y} (hO : IsOpen O) (hCO : h '' C ⊆ O) :
    ∃ Q : Set Y, IsOpen Q ∧ h '' C ⊆ Q ∧ Q ⊆ O ∧
      ∀ x ∈ C, ∀ y ∈ Q, ∀ z ∈ Q, dist y z < ψ x := by
  by_cases hne : C.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := hC.exists_isMinOn hne hψ
    have hK : IsCompact (h '' C) := hC.image_of_continuousOn hh
    have hKne : (h '' C).Nonempty := hne.image h
    obtain ⟨p, hp, hmax⟩ := (hK.prod hK).exists_isMaxOn (hKne.prod hKne)
      (continuous_fst.dist continuous_snd).continuousOn
    obtain ⟨a, ha, hpa⟩ := hp.1
    obtain ⟨b, hb, hpb⟩ := hp.2
    have hgap : dist p.1 p.2 < ψ x₀ := by
      rw [← hpa, ← hpb]
      exact hsmall x₀ hx₀ a ha b hb
    let ε := (ψ x₀ - dist p.1 p.2) / 4
    have hε : 0 < ε := div_pos (sub_pos.mpr hgap) (by norm_num)
    let Q : Set Y := (⋃ a ∈ h '' C, Metric.ball a ε) ∩ O
    refine ⟨Q, (isOpen_biUnion fun _ _ => Metric.isOpen_ball).inter hO, ?_,
      inter_subset_right, ?_⟩
    · intro y hy
      exact ⟨mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self hε⟩, hCO hy⟩
    · intro x hx y hy z hz
      obtain ⟨a, ha, hya⟩ := mem_iUnion₂.mp hy.1
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz.1
      have hab : dist a b ≤ dist p.1 p.2 :=
        hmax (show (a, b) ∈ (h '' C) ×ˢ (h '' C) from ⟨ha, hb⟩)
      have hψx : ψ x₀ ≤ ψ x := hmin hx
      have hya' : dist y a < ε := hya
      have hzb' : dist z b < ε := hzb
      have htri := dist_triangle y a z
      have htri' := dist_triangle a b z
      rw [dist_comm b z] at htri'
      dsimp [ε] at hya' hzb'
      linarith
  · have hCempty : C = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅, isOpen_empty, ?_, empty_subset _, ?_⟩
    · simp [hCempty]
    · intro x hx
      simp [hCempty] at hx

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_open_neighborhood_of_compact_PLCell
    {M₁ M₂ ι : Type*}
    [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    {U : Set M₁} {h : M₁ → M₂} {C : Set M₁} {S : ι → Set M₁} {I : Set ι}
    (hU : IsOpen U) (hC : IsCompact C) (hCU : C ⊆ U)
    (hh : Topology.IsEmbedding (U.domRestrict h))
    (hSU : ∀ s, S s ⊆ U)
    (hSclosed : ∀ s, IsClosed (S s))
    (hSlf : ∀ x ∈ U, ∃ V ∈ 𝓝 x, {s | (S s ∩ V).Nonempty}.Finite)
    (hCinc : ∀ s, (C ∩ S s).Nonempty ↔ s ∈ I)
    {V : Set M₂} (hV : IsOpen V) (hCV : h '' C ⊆ V)
    (ψ : M₁ → ℝ) (hψ : ContinuousOn ψ U)
    (hsmall : ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, dist (h y) (h z) < ψ x) :
    ∃ Q : Set M₂, IsOpen Q ∧ h '' C ⊆ Q ∧ Q ⊆ V ∧
      (∀ s, (Q ∩ h '' S s).Nonempty ↔ s ∈ I) ∧
      (∀ x ∈ C, ∀ y ∈ Q, ∀ z ∈ Q, dist y z < ψ x) := by
  classical
  have hhc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhi : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show U.domRestrict h ⟨x, hx⟩ =
      U.domRestrict h ⟨y, hy⟩ from hxy))
  have hcover : ∀ x ∈ C, ∃ O : Set M₁, IsOpen O ∧ x ∈ O ∧ O ⊆ U ∧
      ∀ s, s ∉ I → Disjoint O (S s) := by
    intro x hx
    obtain ⟨V₀, hV₀, hfin⟩ := hSlf x (hCU hx)
    obtain ⟨W₀, hW₀V, hW₀open, hxW₀⟩ := mem_nhds_iff.mp hV₀
    have hfinW : {s | (S s ∩ W₀).Nonempty}.Finite :=
      hfin.subset fun s hs => hs.mono (inter_subset_inter_right _ hW₀V)
    have hxF : ∀ s, s ∉ I → x ∉ S s := by
      intro s hsI hxS
      exact hsI ((hCinc s).mp ⟨x, hx, hxS⟩)
    let Gset : Set ι := {s | s ∈ {s | (S s ∩ W₀).Nonempty} ∧ s ∉ I}
    have hGfin : Gset.Finite := hfinW.subset fun s hs => hs.1
    let G := {s : ι // s ∈ Gset}
    let _ : Finite G := hGfin.to_subtype
    let W : G → Set M₁ := fun s => (S s.1)ᶜ
    have hWmem : ∀ s : G, W s ∈ 𝓝 x := fun s =>
      (hSclosed s.1).isOpen_compl.mem_nhds (hxF s.1 s.2.2)
    let O : Set M₁ := W₀ ∩ (⋂ s : G, W s) ∩ U
    have hO : IsOpen O := by
      refine (hW₀open.inter (isOpen_iInter_of_finite fun s => ?_)).inter hU
      exact (hSclosed s.1).isOpen_compl
    refine ⟨O, hO, ⟨⟨hxW₀, mem_iInter.mpr fun s => mem_of_mem_nhds (hWmem s)⟩,
      hCU hx⟩, inter_subset_right, ?_⟩
    intro s hns
    rw [Set.disjoint_left]
    intro y hyO hyS
    by_cases hmem : s ∈ {s | (S s ∩ W₀).Nonempty}
    · exact (Set.disjoint_left.mp (disjoint_compl_left : Disjoint (W ⟨s, ⟨hmem, hns⟩⟩) (S s)))
        (mem_iInter.mp hyO.1.2 ⟨s, ⟨hmem, hns⟩⟩) hyS
    · have hempty : S s ∩ W₀ = ∅ := Set.not_nonempty_iff_eq_empty.mp hmem
      have hy : y ∈ S s ∩ W₀ := ⟨hyS, hyO.1.1⟩
      rw [hempty] at hy
      exact hy
  choose O hOopen hxO hOU hOdisj using hcover
  let Oall : Set M₁ := ⋃ x : C, O x.1 x.2
  have hOall_open : IsOpen Oall := isOpen_iUnion fun x => hOopen x.1 x.2
  have hC_Oall : C ⊆ Oall := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩
  have hOall_U : Oall ⊆ U := iUnion_subset fun x => hOU x.1 x.2
  have hOall_disj : ∀ s, s ∉ I → Disjoint Oall (S s) := by
    intro s hns
    rw [Set.disjoint_left]
    intro y hyO hyS
    obtain ⟨x, hxy⟩ := mem_iUnion.mp hyO
    exact (Set.disjoint_left.mp (hOdisj x.1 x.2 s hns)) hxy hyS
  have hV' : IsOpen (V ∩ h '' Oall) :=
    hV.inter (isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3))
      (M₁ := M₁) (M₂ := M₂) hOall_open
      (hhc.mono hOall_U) (hhi.mono hOall_U))
  have hCV' : h '' C ⊆ V ∩ h '' Oall := subset_inter hCV (image_mono hC_Oall)
  obtain ⟨Q, hQ, hCQ, hQV, hQsmall⟩ :=
    hC.exists_isOpen_image_neighborhood_dist_lt (hhc.mono hCU) (hψ.mono hCU) hsmall hV' hCV'
  refine ⟨Q, hQ, hCQ, hQV.trans inter_subset_left, ?_, hQsmall⟩
  intro s
  constructor
  · rintro ⟨y, hyQ, x, hxS, rfl⟩
    by_contra hns
    have hxnotO : x ∉ Oall := fun hxO => (Set.disjoint_left.mp (hOall_disj s hns)) hxO hxS
    obtain ⟨x', hx'O, hx'eq⟩ := (hQV hyQ).2
    have hx'x : x' = x := hhi (hOall_U hx'O) (hSU s hxS) hx'eq
    exact hxnotO (hx'x ▸ hx'O)
  · intro hsI
    obtain ⟨x, hxC, hxS⟩ := (hCinc s).mpr hsI
    exact ⟨h x, hCQ (mem_image_of_mem h hxC), mem_image_of_mem h hxS⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [T2Space M₁] [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {H : Finset Ea → Set M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}

theorem exists_graph_cell_carrier_neighborhoods
    (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (hH : ∀ t ∈ 𝒦.complex.faces, h '' CarrierSupport 𝒦 t ⊆ interior (H t))
    (C : VertexIndex 𝒦 𝒦' → Set M₁)
    (hCc : ∀ w, IsCompact (C w)) (hCU : ∀ w, C w ⊆ U)
    (hCinc : ∀ w (s : SimplexIndex 𝒦 3),
      (C w ∩ simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1)
    (car : VertexIndex 𝒦 𝒦' → Finset Ea)
    (hcar : ∀ w, car w ∈ 𝒦.complex.faces)
    (hCcar : ∀ w, C w ⊆ CarrierSupport 𝒦 (car w))
    (hCtri : ∀ w (s : SimplexIndex 𝒦 3), Incident w.1 s.1 →
      C w ⊆ CarrierSupport 𝒦 s.1)
    (V : VertexIndex 𝒦 𝒦' → Set M₂) (hV : ∀ w, IsOpen (V w))
    (hCV : ∀ w, h '' C w ⊆ V w)
    (ψ : M₁ → ℝ) (hψc : ContinuousOn ψ U)
    (hsmall : ∀ w, ∀ x ∈ C w, ∀ y ∈ C w, ∀ z ∈ C w, dist (h y) (h z) < ψ x) :
    ∃ Q : VertexIndex 𝒦 𝒦' → Set M₂, ∀ w,
      IsOpen (Q w) ∧ h '' C w ⊆ Q w ∧ Q w ⊆ V w ∧ Q w ⊆ H (car w) ∧
      (∀ x ∈ C w, ∀ y ∈ Q w, ∀ z ∈ Q w, dist y z < ψ x) ∧
      (∀ s : SimplexIndex 𝒦 3,
        (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1) ∧
      ∀ s : SimplexIndex 𝒦 3,
        Incident w.1 s.1 → Q w ⊆ interior (H s.1) := by
  classical
  have hhc : ContinuousOn h U := continuousOn_iff_continuous_domRestrict.mpr hh.continuous
  have hhi : InjOn h U := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hh.injective (show U.domRestrict h ⟨x, hx⟩ =
      U.domRestrict h ⟨y, hy⟩ from hxy))
  have hbodyU : ∀ s ∈ 𝒦.complex.faces, simplexBody 𝒦 s ⊆ U := by
    intro s hs x hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact 𝒦.bijOn.mapsTo (𝒦.complex.convexHull_subset_space hs hp)
  have hlf : LocallyFinite fun s : SimplexIndex 𝒦 3 =>
      (Subtype.val : U → M₁) ⁻¹' simplexBody 𝒦 s.1 := by
    let f : SimplexIndex 𝒦 3 → 𝒦.complex.faces := fun s => ⟨s.1, s.2.1⟩
    have hf : Function.Injective f := by
      intro s t hst
      exact Subtype.ext (congrArg (fun r : 𝒦.complex.faces => r.1) hst)
    exact (locallyFinite_simplexBody_subtype 𝒦).comp_injective (g := f) hf
  have hclosedSub : ∀ s : SimplexIndex 𝒦 3,
      IsClosed ((Subtype.val : U → M₁) ⁻¹' simplexBody 𝒦 s.1) := by
    intro s
    exact ((s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (𝒦.continuousOn.mono (𝒦.complex.convexHull_subset_space s.2.1))).isClosed.preimage
        continuous_subtype_val
  have hclosed : ∀ s : SimplexIndex 𝒦 3, IsClosed (simplexBody 𝒦 s.1) := by
    intro s
    exact ((s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).image_of_continuousOn
      (𝒦.continuousOn.mono (𝒦.complex.convexHull_subset_space s.2.1))).isClosed
  have hSlf : ∀ x ∈ U, ∃ V ∈ 𝓝 x,
      {s : SimplexIndex 𝒦 3 | (simplexBody 𝒦 s.1 ∩ V).Nonempty}.Finite := by
    intro x hxU
    obtain ⟨t, ht, hfin⟩ := hlf ⟨x, hxU⟩
    refine ⟨Subtype.val '' t,
      (hU.isOpenEmbedding_subtypeVal.image_mem_nhds (x := ⟨x, hxU⟩)).mpr ht,
      hfin.subset ?_⟩
    rintro s ⟨y, hyS, yt⟩
    obtain ⟨z, hzt, rfl⟩ := yt
    exact ⟨z, hyS, hzt⟩
  suffices hlocal : ∀ w : VertexIndex 𝒦 𝒦', ∃ Q : Set M₂,
      IsOpen Q ∧ h '' C w ⊆ Q ∧ Q ⊆ V w ∧ Q ⊆ H (car w) ∧
      (∀ x ∈ C w, ∀ y ∈ Q, ∀ z ∈ Q, dist y z < ψ x) ∧
      (∀ s : SimplexIndex 𝒦 3,
        (Q ∩ h '' simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1) ∧
      ∀ s : SimplexIndex 𝒦 3,
        Incident w.1 s.1 → Q ⊆ interior (H s.1) by
    choose Q hQ using hlocal
    exact ⟨Q, hQ⟩
  intro w
  let I : Set (SimplexIndex 𝒦 3) := {s | Incident w.1 s.1}
  have hcompact : IsCompact ((Subtype.val : U → M₁) ⁻¹' C w) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.mpr (hCU w)]
    exact hCc w
  have hIfin : I.Finite := by
    refine (hlf.finite_nonempty_inter_compact hcompact).subset ?_
    intro s hs
    obtain ⟨x, hxC, hxs⟩ := (hCinc w s).mpr hs
    exact ⟨⟨x, hCU w hxC⟩, hxs, hxC⟩
  let F := {s : SimplexIndex 𝒦 3 // ¬ Incident w.1 s.1}
  let B : Set M₁ := U \ ⋃ s : F, simplexBody 𝒦 s.1.1
  have hB : IsOpen B := by
    change IsOpen (U ∩ (⋃ s : F, simplexBody 𝒦 s.1.1)ᶜ)
    apply hU.inter_preimage_val_iff.mp
    change IsOpen ((Subtype.val : U → M₁) ⁻¹' ⋃ s : F, simplexBody 𝒦 s.1.1)ᶜ
    rw [preimage_iUnion]
    exact ((hlf.comp_injective (g := fun s : F => s.1) Subtype.val_injective).isClosed_iUnion
      (fun s => hclosedSub s.1)).isOpen_compl
  have hCB : C w ⊆ B := by
    intro x hx
    refine ⟨hCU w hx, ?_⟩
    intro hbad
    obtain ⟨s, hs⟩ := mem_iUnion.mp hbad
    exact s.2 ((hCinc w s.1).mp ⟨x, hx, hs⟩)
  let J : Set M₂ := ⋂ s ∈ I, interior (H s.1)
  have hJ : IsOpen J := hIfin.isOpen_biInter fun s _ => isOpen_interior
  have hCJ : h '' C w ⊆ J := by
    intro y hy
    exact mem_iInter₂.mpr fun s hs => hH s.1 s.2.1 (image_mono (hCtri w s hs) hy)
  let T : Set M₂ := ((h '' B ∩ interior (H (car w))) ∩ J) ∩ V w
  have hT : IsOpen T := by
    have him : IsOpen (h '' B) :=
      isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3))
        (M₁ := M₁) (M₂ := M₂) hB (hhc.mono sdiff_subset) (hhi.mono sdiff_subset)
    exact ((him.inter isOpen_interior).inter hJ).inter (hV w)
  have hCT : h '' C w ⊆ T := by
    intro y hy
    exact ⟨⟨⟨image_mono hCB hy, hH _ (hcar w) (image_mono (hCcar w) hy)⟩,
      hCJ hy⟩, hCV w hy⟩
  obtain ⟨Q, hQ, hCQ, hQV, hQinc, hQsmall⟩ :=
    exists_open_neighborhood_of_compact_PLCell (M₁ := M₁) (M₂ := M₂)
      (ι := SimplexIndex 𝒦 3) (U := U) (h := h) (C := C w)
      (S := fun s => simplexBody 𝒦 s.1) (I := I)
      hU (hCc w) (hCU w) hh (fun s => hbodyU s.1 s.2.1) hclosed hSlf (hCinc w)
      hT hCT ψ hψc (hsmall w)
  refine ⟨Q, hQ, hCQ, fun y hy => (hQV hy).2,
    fun y hy => interior_subset (hQV hy).1.1.2, hQsmall, ?_, ?_⟩
  · intro s
    exact hQinc s
  · intro s hs y hy
    exact mem_iInter₂.mp (hQV hy).1.2 s hs

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M}

noncomputable def graphVertexCell (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U)
    (w : VertexIndex 𝒦 𝒦') : Set M := by
  classical
  exact 𝒦'.map '' (graphDualCell 𝒦'.complex
    (restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)) (w.1.centroid ℝ id)).space

noncomputable def graphVertexBoundary (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U)
    (w : VertexIndex 𝒦 𝒦') : Set M := by
  classical
  exact 𝒦'.map '' (boundaryComplex 3 (graphDualCell 𝒦'.complex
    (restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)) (w.1.centroid ℝ id))).space

open Classical in
theorem vertexIndex_eq_singleton_centroid
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U} (w : VertexIndex 𝒦 𝒦') :
    w.1 = {w.1.centroid ℝ id} := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w.2.2.1
  simp only [hp, Finset.centroid_singleton, id_eq]

open Classical in
theorem singleton_centroid_mem_graphCore
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U} (w : VertexIndex 𝒦 𝒦') :
    {w.1.centroid ℝ id} ∈
      (restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)).faces := by
  rw [← vertexIndex_eq_singleton_centroid w]
  exact ⟨w.2.1, fun x hx => w.2.2.2 (mem_image_of_mem _ hx)⟩

open Classical in
theorem iUnion_graphVertexCell (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    (⋃ w : VertexIndex 𝒦 𝒦', graphVertexCell 𝒦 𝒦' w) =
      𝒦'.map '' (derivedNeighborhood 𝒦'.complex
        (restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦))).space := by
  classical
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  rw [← iUnion_graphDualCell_space 𝒦'.complex L (restrict_faces_subset _ _)]
  ext y
  constructor
  · intro hy
    obtain ⟨w, x, hx, rfl⟩ := mem_iUnion.mp hy
    exact ⟨x, mem_iUnion₂.mpr
      ⟨w.1.centroid ℝ id, singleton_centroid_mem_graphCore w, hx⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    let w : VertexIndex 𝒦 𝒦' :=
      ⟨{v}, hv.1, by simp, by rintro _ ⟨z, hz, rfl⟩; exact hv.2 hz⟩
    apply mem_iUnion.mpr ⟨w, ?_⟩
    exact ⟨x, by simpa only [w, Finset.centroid_singleton, id_eq] using hxv, rfl⟩

theorem locallyFinite_graphVertexCell
    (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    ∀ x ∈ U, ∃ V ∈ 𝓝 x, {w : VertexIndex 𝒦 𝒦' |
      (graphVertexCell 𝒦 𝒦' w ∩ V).Nonempty}.Finite := by
  classical
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  let f : VertexIndex 𝒦 𝒦' → 𝒦'.complex.vertices := fun w =>
    ⟨w.1.centroid ℝ id, (singleton_centroid_mem_graphCore w).1⟩
  have hf : Function.Injective f := by
    intro w z hwz
    apply Subtype.ext
    rw [vertexIndex_eq_singleton_centroid w,
      vertexIndex_eq_singleton_centroid z]
    exact congrArg (fun x => ({x} : Finset Ea)) (congrArg Subtype.val hwz)
  intro x hx
  obtain ⟨V, hV, hfin⟩ := 𝒦'.locallyFinite_image_graphDualCell L x hx
  exact ⟨V, hV, hfin.preimage (f := f) hf.injOn⟩

theorem graphVertexCell_subset_carrierSupport
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U} (w : VertexIndex 𝒦 𝒦') :
    graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦' w.1 := by
  classical
  have hv := (singleton_centroid_mem_graphCore w).1
  have h := image_graphDualCell_subset_carrierSupport
    (IsSubdivision.refl 𝒦'.complex) rfl
    (restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)) hv hv
    (subset_convexHull ℝ _ (Finset.mem_singleton_self _))
  simpa only [graphVertexCell,
    ← vertexIndex_eq_singleton_centroid w] using h

theorem simplexBody_subset_graphVertexCell
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U} (w : VertexIndex 𝒦 𝒦') :
    simplexBody 𝒦' w.1 ⊆ graphVertexCell 𝒦 𝒦' w := by
  classical
  have hv := singleton_centroid_mem_graphCore w
  rintro y ⟨x, hx, rfl⟩
  rw [vertexIndex_eq_singleton_centroid w, Finset.coe_singleton,
    convexHull_singleton, mem_singleton_iff] at hx
  rw [hx]
  exact mem_image_of_mem _ (mem_graphDualCell_space_of_singleton_mem _ _
    (restrict_faces_subset _ _) hv)

theorem isPLCellOn_graphVertexCell [FiniteDimensional ℝ Ea]
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifoldWithBoundary 3 𝒦'.complex)
    (w : VertexIndex 𝒦 𝒦') :
    IsPLCellOn 3 (graphVertexCell 𝒦 𝒦' w)
      (graphVertexBoundary 𝒦 𝒦' w) := by
  classical
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  exact 𝒦'.isPLCellOn_graphDualCell _ hK (restrict_faces_subset _ _)
    (fun s hs => hcore.card_le
      (fun t ht => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp ht).2) hs)
    (singleton_centroid_mem_graphCore w)

theorem iUnion_graphVertexCell_mem_nhdsSet
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex)
    (hmap : 𝒦'.map = 𝒦.map) :
    (⋃ w : VertexIndex 𝒦 𝒦', graphVertexCell 𝒦 𝒦' w) ∈
      nhdsSet (graphSkeletonSpace 𝒦) := by
  classical
  rw [iUnion_graphVertexCell]
  have h := 𝒦'.image_derivedNeighborhood_mem_nhdsSet hU
    (restrict_faces_subset 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦))
  rw [(isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap).space_eq,
    hmap, image_restrict_preimage_graphSkeletonSpace] at h
  simpa only [hmap] using h

theorem graphVertexCell_inter_simplexBody_nonempty_iff
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (w : VertexIndex 𝒦 𝒦') {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) :
    (graphVertexCell 𝒦 𝒦' w ∩ simplexBody 𝒦 t).Nonempty ↔
      Incident w.1 t := by
  classical
  have h := image_graphDualCell_inter_simplexBody_nonempty_iff hsub hmap _
    (restrict_faces_subset _ _) (singleton_centroid_mem_graphCore w) ht
  change _ ↔ (w.1 : Set Ea) ⊆ convexHull ℝ (t : Set Ea)
  rw [vertexIndex_eq_singleton_centroid w, Finset.coe_singleton,
    singleton_subset_iff]
  exact h

theorem graphVertexCell_subset_incident_carrierSupport
    {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (w : VertexIndex 𝒦 𝒦') {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces)
    (hwt : Incident w.1 t) :
    graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦 t := by
  classical
  apply image_graphDualCell_subset_carrierSupport hsub hmap _
    (singleton_centroid_mem_graphCore w).1 ht
  apply hwt
  rw [vertexIndex_eq_singleton_centroid w, Finset.coe_singleton]
  simp only [Finset.centroid_singleton, id_eq, mem_singleton_iff]

theorem exists_controlled_graph_vertex_cells [FiniteDimensional ℝ Ea] [T2Space M]
    {M₂ : Type u} [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    {h : M → M₂} {W : Set M} (hU : IsOpen U) (hh : IsEmbedding (U.domRestrict h))
    (𝒦 : LocallyFinitePLPieceIn Ea 3 M U) (h𝒦 : IsCombinatorialManifold 3 𝒦.complex)
    (H : Finset Ea → Set M₂)
    (hH : ∀ t ∈ 𝒦.complex.faces, h '' CarrierSupport 𝒦 t ⊆ interior (H t))
    (hW : IsOpen W) (hΓW : graphSkeletonSpace 𝒦 ⊆ W)
    (ψ : M → ℝ) (hψc : ContinuousOn ψ U) (hψpos : ∀ x ∈ U, 0 < ψ x) :
    ∃ (𝒦' : LocallyFinitePLPieceIn Ea 3 M U)
      (car : VertexIndex 𝒦 𝒦' → Finset Ea)
      (Q : VertexIndex 𝒦 𝒦' → Set M₂),
      IsSubdivision 𝒦'.complex 𝒦.complex ∧ 𝒦'.map = 𝒦.map ∧
      IsCombinatorialManifold 3 𝒦'.complex ∧
      (∀ w, IsPLCellOn 3 (graphVertexCell 𝒦 𝒦' w)
        (graphVertexBoundary 𝒦 𝒦' w)) ∧
      (⋃ w, graphVertexCell 𝒦 𝒦' w) ∈ nhdsSet (graphSkeletonSpace 𝒦) ∧
      (⋃ w, graphVertexCell 𝒦 𝒦' w) ⊆ W ∧
      (∀ x ∈ U, ∃ V ∈ 𝓝 x, {w : VertexIndex 𝒦 𝒦' |
        (graphVertexCell 𝒦 𝒦' w ∩ V).Nonempty}.Finite) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ graphVertexCell 𝒦 𝒦' w) ∧
      (∀ w, graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦' w.1) ∧
      (∀ w, car w ∈ 𝒦.complex.faces) ∧
      (∀ w, simplexBody 𝒦' w.1 ⊆ simplexBody 𝒦 (car w)) ∧
      (∀ w, graphVertexCell 𝒦 𝒦' w ⊆ CarrierSupport 𝒦 (car w)) ∧
      (∀ t : Finset Ea, {w | car w = t}.Finite) ∧
      ∀ w, IsOpen (Q w) ∧ h '' graphVertexCell 𝒦 𝒦' w ⊆ interior (Q w) ∧
        Q w ⊆ H (car w) ∧
        (∀ x ∈ graphVertexCell 𝒦 𝒦' w, ∀ y ∈ Q w, ∀ z ∈ Q w,
          dist y z < ψ x) ∧
        (∀ s : SimplexIndex 𝒦 3,
          (Q w ∩ h '' simplexBody 𝒦 s.1).Nonempty ↔ Incident w.1 s.1) ∧
        ∀ s : SimplexIndex 𝒦 3,
          Incident w.1 s.1 → Q w ⊆ interior (H s.1) := by
  classical
  obtain ⟨𝒦', car, hsub, hmap, hman, hcar, hbody, hsupp, hfinite, hW', hsmall⟩ :=
    exists_graph_subdivision_with_image_diameter_control hU 𝒦 h𝒦 hW hΓW
      (continuousOn_iff_continuous_domRestrict.mpr hh.continuous) ψ hψc hψpos
  let C := graphVertexCell 𝒦 𝒦'
  have hcell : ∀ w, IsPLCellOn 3 (C w) (graphVertexBoundary 𝒦 𝒦' w) :=
    isPLCellOn_graphVertexCell hsub hmap hman.isCombinatorialManifoldWithBoundary
  have hCsupp : ∀ w, C w ⊆ CarrierSupport 𝒦' w.1 :=
    graphVertexCell_subset_carrierSupport
  have hCU : ∀ w, C w ⊆ U := fun w =>
    (hCsupp w).trans ((locallyFinite_carrierSupport 𝒦').1 w.1)
  have hCcar : ∀ w, C w ⊆ CarrierSupport 𝒦 (car w) :=
    fun w => (hCsupp w).trans (hsupp w)
  obtain ⟨Q, hQ⟩ := exists_graph_cell_carrier_neighborhoods hU hh hH C
    (fun w => (hcell w).isCompact) hCU
    (fun w s => graphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w s.2.1)
    car hcar hCcar
    (fun w s => graphVertexCell_subset_incident_carrierSupport hsub hmap w s.2.1)
    (fun _ => univ) (fun _ => isOpen_univ) (fun _ => subset_univ _) ψ hψc
    (fun w x hx y hy z hz => hsmall w.1 w.2.1 x (hCsupp w hx) y (hCsupp w hy)
      z (hCsupp w hz))
  refine ⟨𝒦', car, Q, hsub, hmap, hman, hcell,
    iUnion_graphVertexCell_mem_nhdsSet hU hsub hmap,
    iUnion_subset (fun w => (hCsupp w).trans (hW' w)),
    locallyFinite_graphVertexCell 𝒦 𝒦', simplexBody_subset_graphVertexCell,
    hCsupp, hcar, hbody, hCcar, hfinite, ?_⟩
  intro w
  obtain ⟨hopen, hCQ, _, hQH, hdiam, hinc, hQtri⟩ := hQ w
  exact ⟨hopen, hopen.interior_eq.symm ▸ hCQ, hQH, hdiam, hinc, hQtri⟩

end DifferentialGeometry.Topology.PiecewiseLinear

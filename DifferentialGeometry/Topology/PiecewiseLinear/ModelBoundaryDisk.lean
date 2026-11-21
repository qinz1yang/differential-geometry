module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereDiskNeighborhood

@[expose] public section

section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLCellOn.exists_boundary_disk_neighborhood_of_disk {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {S B D J Ω : Set M} (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J)
    (hDB : D ⊆ B) (hΩ : IsOpen Ω) (hDΩ : D ⊆ Ω) :
    ∃ (E L : Set M) (p : M), IsPLCellOn 2 E L ∧ E ⊆ B ∩ Ω ∧
      D ⊆ E \ L ∧ p ∈ E \ L ∧ p ∉ D ∧
      ∀ x ∈ D, ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ B := by
  obtain ⟨P, r, u, hr, hu, -, hB⟩ := hS
  have hP : IsPLBall 3 P := ⟨r, hr⟩
  have hfront : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
  rw [hr.image_stdSimplexBoundary] at hB
  have hDP : D ⊆ u '' P := hDB.trans (hB ▸ image_mono hfront)
  let δ := Function.invFunOn u P '' D
  obtain ⟨q, hq, -⟩ := hD.exists_isPLHomeomorphOn_invFunOn hu hDP
  have hδ : IsPLBall 2 δ := ⟨q, hq⟩
  have hδS : δ ⊆ frontier P := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ : x ∈ u '' frontier P := hB ▸ hDB hx
    rw [hu.injOn.leftInvOn_invFunOn (hfront hz)]
    exact hz
  have hback : u '' δ = D := by
    rw [image_image]
    exact (image_congr fun x hx => hu.injOn.bijOn_image.invOn_invFunOn.2 (hDP hx)).trans
      (image_id' D)
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.mp hu.continuousOn Ω hΩ
  have hδV : δ ⊆ V := fun _ hx => (hVeq.subset
    ⟨hDΩ (hback ▸ mem_image_of_mem u hx), hfront (hδS hx)⟩).1
  obtain ⟨E, s, hs, hES, hδE, hgerm⟩ :=
    hP.isPLSphere_frontier.exists_disk_neighborhood_of_disk_subset hδ hδS hV hδV
  obtain ⟨p, hpE, hpδ⟩ :=
    hs.exists_interior_point_outside_closed_disk_subset hδ.isPolyhedron.isClosed hδE
  have hEP : E ⊆ P := hES.trans (inter_subset_left.trans hfront)
  have hE : IsPLBall 2 E := ⟨s, hs⟩
  have huE : IsPLHomeomorphInto 3 u E :=
    (hu.isPLOn.mono_of_isPolyhedron hE.isPolyhedron hEP).isPLHomeomorphInto_model
      hE.isPolyhedron.isCompact (hu.injOn.mono hEP)
  have hLE : s '' stdSimplexBoundary 2 ⊆ E :=
    hs.image_eq ▸ image_mono (fun _ hx => hx.1)
  have hδEL : δ ⊆ E \ s '' stdSimplexBoundary 2 := by
    rwa [← hs.image_openSimplex_stdVertices]
  have hmapInt : u '' (E \ s '' stdSimplexBoundary 2) =
      u '' E \ u '' (s '' stdSimplexBoundary 2) :=
    (hu.injOn.mono hEP).image_sdiff_subset hLE
  let W := {x | ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ frontier P}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  have houtside : IsCompact (u '' (frontier P \ W)) :=
    (hP.isPLSphere_frontier.isPolyhedron.isCompact.diff hW).image_of_continuousOn
      (hu.continuousOn.mono (sdiff_subset.trans hfront))
  have havoid : D ⊆ (u '' (frontier P \ W))ᶜ := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hback.superset hx
    rintro ⟨z, hz, hzw⟩
    have heq := hu.injOn (hfront hz.1) (hfront (hδS hw)) hzw
    exact hz.2 (heq.symm ▸ hgerm w hw)
  refine ⟨u '' E, u '' (s '' stdSimplexBoundary 2), u p,
    (isPLCellOn_id_of_isPLBall hs).image huE, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨z, hz, rfl⟩
    exact ⟨hB.symm ▸ mem_image_of_mem u (hES hz).1,
      (hVeq.superset ⟨(hES hz).2, hEP hz⟩).1⟩
  · rw [← hmapInt, ← hback]
    exact image_mono hδEL
  · exact hmapInt ▸ mem_image_of_mem u hpE
  · intro hpD
    obtain ⟨w, hw, hwp⟩ := hback.superset hpD
    exact hpδ ((hu.injOn (hfront (hδS hw)) (hEP hpE.1) hwp) ▸ hw)
  · intro x hx
    filter_upwards [houtside.isClosed.isOpen_compl.mem_nhds (havoid hx)] with y hy
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hB.symm ▸ mem_image_of_mem u (hES hz).1
    · intro hyB
      obtain ⟨z, hz, rfl⟩ := hB.subset hyB
      have hzW : z ∈ W := by
        by_contra hn
        exact hy ⟨z, ⟨hz, hn⟩, rfl⟩
      exact ⟨z, hzW.self_of_nhds.mpr hz, rfl⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_pseudo_cell_boundary_chart {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {S B D J : Set M}
    (hS : IsPLCellOn 3 S B) (hD : IsPLCellOn 2 D J) (hDB : D ⊆ B)
    (hDP : D ⊆ interior (u '' P)) :
    ∃ (E Eint Ebd : Set (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3)),
      IsPseudoCell E Eint Ebd p ∧ E ⊆ P ∩ u ⁻¹' B ∧ E ⊆ interior P ∧
      Function.invFunOn u P '' D ⊆ Eint \ {p} ∧
      ∀ x ∈ Function.invFunOn u P '' D,
        ∀ᶠ y in 𝓝 x, y ∈ E ↔ y ∈ P ∩ u ⁻¹' B := by
  obtain ⟨E, L, p, hE, hEB, hDE, hpE, hpD, hgerm⟩ :=
    hS.exists_boundary_disk_neighborhood_of_disk hD hDB isOpen_interior hDP
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτi : InjOn τ (u '' P) := by
    intro x hx y hy hxy
    rw [← hright hx, ← hright hy, hxy]
  have hτint : MapsTo τ (interior (u '' P)) (interior P) := by
    intro x hx
    rw [← hu.image_interior] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hleft (interior_subset hy)]
    exact hy
  have hEP : E ⊆ u '' P := fun _ hx => interior_subset (hEB hx).2
  have hDP' : D ⊆ u '' P := hDP.trans interior_subset
  obtain ⟨r, hr, hL⟩ := hE.exists_isPLHomeomorphOn_invFunOn hu hEP
  have hmapInt : τ '' (E \ L) = τ '' E \ r '' stdSimplexBoundary 2 := by
    rw [← hL]
    exact (hτi.mono hEP).image_sdiff_subset hE.boundary_subset
  have hpE' : τ p ∈ τ '' E \ r '' stdSimplexBoundary 2 :=
    hmapInt ▸ mem_image_of_mem τ hpE
  have hDint : τ '' D ⊆ (τ '' E \ r '' stdSimplexBoundary 2) \ {τ p} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hmapInt ▸ mem_image_of_mem τ (hDE hx), ?_⟩
    intro hxp
    exact hpD ((hτi (hDP' hx) (hEP hpE.1) hxp) ▸ hx)
  have hES : τ '' E ⊆ P ∩ u ⁻¹' B := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨interior_subset (hτint (hEB hx).2), ?_⟩
    change u (τ x) ∈ B
    rw [hright (hEP hx)]
    exact (hEB hx).1
  refine ⟨τ '' E, τ '' E \ r '' stdSimplexBoundary 2, r '' stdSimplexBoundary 2, τ p,
    hr.isPseudoCell_of_mem_interior hpE', hES, ?_, hDint, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hτint (hEB hx).2
  · rintro _ ⟨x, hx, rfl⟩
    have hxi := hτint (hDP hx)
    have hcont : ContinuousAt u (τ x) := (hu.continuousOn _ (interior_subset hxi)).continuousAt
      (mem_interior_iff_mem_nhds.mp hxi)
    have hg := hgerm x hx
    rw [← hright (hDP' hx)] at hg
    filter_upwards [hcont.eventually hg, mem_interior_iff_mem_nhds.mp hxi] with y hy hyP
    constructor
    · rintro ⟨z, hz, hzy⟩
      have huE : u y ∈ E := by rw [← hzy, hright (hEP hz)]; exact hz
      exact ⟨hyP, hy.mp huE⟩
    · intro hyB
      exact ⟨u y, hy.mpr hyB.2, hleft hyP⟩

end DifferentialGeometry.Topology.PiecewiseLinear

import DifferentialGeometry.Topology.PiecewiseLinear.BallSphereLink
import DifferentialGeometry.Topology.PiecewiseLinear.LocalSurfaceLink
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceCurveTriangulation
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceInteriorFrontierOpen
import DifferentialGeometry.Topology.PiecewiseLinear.Transversality

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_connected_neighborhood_pair_sdiff_of_locallyPolyhedral
    (hdim : Module.finrank ℝ E = 3) {M : Set E} (hM : IsLocallyPolyhedral M)
    (hlocal : ∀ x ∈ M, ∃ U ∈ 𝓝 x, IsOpenTopologicalCell 2 (M ∩ U))
    {x : E} (hx : x ∈ M) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ C ∈ 𝓝 x, C ⊆ U ∧ ∃ A B : Set E, IsConnected A ∧ IsConnected B ∧
      A ∪ B = C \ M ∧ C ∩ M ⊆ closure A ∧ C ∩ M ⊆ closure B := by
  classical
  let _ : DecidableEq E := Classical.decEq E
  have hS : ∀ z ∈ M, ∃ W : Set E, IsOpen W ∧ z ∈ W ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V ∧ Nonempty (↥(W ∩ M) ≃ₜ V) := by
    intro z hz
    obtain ⟨O, hO, hcell⟩ := hlocal z hz
    obtain ⟨W, hWO, hW, hzW⟩ := mem_nhds_iff.mp hO
    obtain ⟨V, hV, ⟨e⟩⟩ := hcell.exists_local_chart (W := W) hW
    refine ⟨W, hW, hzW, V, hV, ?_⟩
    have heq : W ∩ (M ∩ O) = W ∩ M := by
      rw [← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans hWO)]
    exact ⟨(Homeomorph.setCongr heq).symm.trans e⟩
  let _ : Finite (⊥ : Geometry.SimplicialComplex ℝ E).faces := by
    rw [Geometry.SimplicialComplex.faces_bot]
    infer_instance
  obtain ⟨L, C, hLfin, hL, -, -, -, hagree⟩ :=
    exists_isCombinatorialManifoldWithBoundary_two_curve_eventually_mem_iff hS hM
      (⊥ : Geometry.SimplicialComplex ℝ E)
      (by
        intro t ht
        rw [Geometry.SimplicialComplex.faces_bot] at ht
        simp at ht)
      (by
        rw [Geometry.SimplicialComplex.space_bot]
        exact empty_subset M)
      isCompact_singleton (singleton_subset_iff.mpr hx)
  let _ : Finite L.faces := hLfin.to_subtype
  have hagx : ∀ᶠ y in 𝓝 x, y ∈ L.space ↔ y ∈ M :=
    (hagree x (mem_singleton x)).mono fun y hy => hy.1
  have hxL : x ∈ L.space := hagx.self_of_nhds.mpr hx
  have hxB : x ∉ (boundaryComplex 2 L).space := by
    intro hxB
    obtain ⟨R, hRL, hRfin, hxR⟩ := exists_isSubdivision_singleton_mem L hxL
    let _ : Finite R.faces := hRfin.to_subtype
    obtain ⟨W, hW, hxW, V, hV, ⟨ψ⟩⟩ := hS x hx
    have hsph := isPLSphere_one_geometricLink_of_homeomorph R hV ψ hxR
      (by
        filter_upwards [hagx, hW.mem_nhds hxW] with y hy hWy
        rw [hRL.space_eq]
        exact hy.trans ⟨fun h => ⟨hWy, h⟩, fun h => h.2⟩)
    have hball := (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision
      (n := 1) L R hL hRL hxR).mpr hxB
    exact hball.not_isPLSphere hsph
  obtain ⟨W, hWL, hW, hxW⟩ := eventually_nhds_iff.mp hagx
  obtain ⟨C, hC, hCU, A, B, hA, hB, hAB, hcA, hcB⟩ :=
    exists_connected_neighborhood_pair_sdiff_of_isCombinatorialManifoldWithBoundary L hL hdim
      ⟨hxL, hxB⟩ (Filter.inter_mem hU (hW.mem_nhds hxW))
  have hCL : ∀ y ∈ C, (y ∈ L.space ↔ y ∈ M) := fun y hy => hWL y (hCU hy).2
  refine ⟨C, hC, fun y hy => (hCU hy).1, A, B, hA, hB, ?_, ?_, ?_⟩
  · rw [hAB]
    ext y
    exact ⟨fun h => ⟨h.1, fun hy => h.2 ((hCL y h.1).mpr hy)⟩,
      fun h => ⟨h.1, fun hy => h.2 ((hCL y h.1).mp hy)⟩⟩
  · exact fun y hy => hcA ⟨hy.1, (hCL y hy.1).mpr hy.2⟩
  · exact fun y hy => hcB ⟨hy.1, (hCL y hy.1).mpr hy.2⟩

end DifferentialGeometry.Topology.PiecewiseLinear

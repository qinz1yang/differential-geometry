module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Certificate
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PortCollar

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskCharts
attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.GraphManifold.diskSmooth

theorem exists_mem_inter_interior_range {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E' = 3) {W : CompactCarrier.{u}} {f : M → W.Carrier}
    (hf : ContMDiff I W.model ∞ f) (hbij : ∀ q, Bijective (mfderiv I W.model f q))
    {O : Set W.Carrier} (hO : IsOpen O) {x : M} (hx : f x ∈ O) :
    (O ∩ interior (range f)).Nonempty := by
  have hU : IsOpen (f ⁻¹' O) := hO.preimage hf.continuous
  obtain ⟨y, hyU, hyint⟩ :=
    (ModelWithCorners.dense_interior I (M := M)).inter_open_nonempty _ hU ⟨x, hx⟩
  have hint : W.model.IsInteriorPoint (f y) :=
    (hf.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij y).2 hyint
  have hdim' : Module.finrank ℝ E' = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [hdim, finrank_euclideanSpace_fin]
  have hnhds := DifferentialGeometry.Topology.Manifold.image_mem_nhds_of_mfderiv_injective hf hyint hint (hbij y).1 hdim'
    Filter.univ_mem
  rw [image_univ] at hnhds
  exact ⟨f y, hyU, mem_interior_iff_mem_nhds.mpr hnhds⟩

theorem Vertex.image_eq_range_piece {W : CompactCarrier.{u}} (v : Vertex W) :
    v.image = range v.piece.map := by
  cases v <;> rfl

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)

def rimQuadrant (h : Fin D.handleCount) (b : Bool) : Set W.Carrier :=
  D.rimChart h b '' {p | p ∈ (D.rimChart h b).source ∧ 0 < p.2.1 ∧ 0 < p.2.2}

theorem rimQuadrant_subset_interior_region (h : Fin D.handleCount) (b : Bool) :
    D.rimQuadrant h b ⊆ interior D.circ.region := by
  have hq : IsOpen (D.rimQuadrant h b) := by
    apply (D.rimChart h b).toOpenPartialHomeomorph.isOpen_image_of_subset_source _
      (fun p hp => by exact hp.1)
    exact (D.rimChart h b).open_source.inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))
  apply interior_maximal _ hq
  rintro z ⟨p, ⟨hp, hx, hy⟩, rfl⟩
  exact (D.rim_region h b hp).mpr ⟨hx.le, hy.le⟩

theorem rimQuadrant_disjoint_vertex (h : Fin D.handleCount) (b : Bool) (k : Fin D.vertexCount) :
    Disjoint (D.rimQuadrant h b) (D.vertex k).image := by
  rw [Set.disjoint_left]
  intro z hzO hzV
  rw [Vertex.image_eq_range_piece] at hzV
  obtain ⟨x, rfl⟩ := hzV
  have hq : IsOpen (D.rimQuadrant h b) := by
    apply (D.rimChart h b).toOpenPartialHomeomorph.isOpen_image_of_subset_source _
      (fun p hp => by exact hp.1)
    exact (D.rimChart h b).open_source.inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))
  obtain ⟨w, hwO, hwV⟩ := exists_mem_inter_interior_range (I := 𝓡∂ 3) finrank_euclideanSpace_fin
    (D.vertex k).piece.smooth (D.vertex k).piece.mfderiv_bijective hq hzO
  rw [← Vertex.image_eq_range_piece] at hwV
  exact Set.disjoint_left.mp (D.circ_vertex_disjoint k)
    (D.rimQuadrant_subset_interior_region h b hwO) hwV

theorem rimQuadrant_disjoint_handle (h : Fin D.handleCount) (b : Bool) (h' : Fin D.handleCount) :
    Disjoint (D.rimQuadrant h b) (range (D.handle h').map) := by
  rw [Set.disjoint_left]
  rintro z hzO ⟨x, rfl⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = 3 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hq : IsOpen (D.rimQuadrant h b) := by
    apply (D.rimChart h b).toOpenPartialHomeomorph.isOpen_image_of_subset_source _
      (fun p hp => by exact hp.1)
    exact (D.rimChart h b).open_source.inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)))
  obtain ⟨w, hwO, hwH⟩ := exists_mem_inter_interior_range (I := (𝓡∂ 2).prod (𝓡∂ 1)) hdim
    (D.handle h').smooth (D.handle h').mfderiv_bijective hq hzO
  exact Set.disjoint_left.mp (D.circ_handle_disjoint h')
    (D.rimQuadrant_subset_interior_region h b hwO) hwH

theorem rim_quadrant {len : ℕ} (ballIdx : Fin len → Fin D.vertexCount)
    (handleIdx : Fin len → Fin D.handleCount) (h : Fin D.handleCount) (b : Bool)
    (p : Circle × (ℝ × ℝ)) (hp : p ∈ (D.rimChart h b).source) (hx : 0 < p.2.1) (hy : 0 < p.2.2) :
    D.rimChart h b p ∉
      (⋃ j, range (D.vertex (ballIdx j)).piece.map) ∪ ⋃ j, range (D.handle (handleIdx j)).map := by
  have hO : D.rimChart h b p ∈ D.rimQuadrant h b := ⟨p, ⟨hp, hx, hy⟩, rfl⟩
  rintro (hz | hz)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    rw [← Vertex.image_eq_range_piece] at hj
    exact Set.disjoint_left.mp (D.rimQuadrant_disjoint_vertex h b (ballIdx j)) hO hj
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    exact Set.disjoint_left.mp (D.rimQuadrant_disjoint_handle h b (handleIdx j)) hO hj

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

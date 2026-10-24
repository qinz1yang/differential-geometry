import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PresentationOfCutCast
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Connected.FinitePartition

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem classify {Y : Type*} [TopologicalSpace Y] {n : ℕ} (U Cl : Fin n → Set Y)
    (hUo : ∀ i, IsOpen (U i)) (hUd : Pairwise fun i j => Disjoint (U i) (U j))
    (hCc : ∀ i, IsClosed (Cl i)) (hUC : ∀ i, U i ⊆ Cl i) (X : Set Y)
    (hX : IsPreconnected X) (hne : X.Nonempty) (hB : ∀ i, Disjoint X (Cl i \ U i)) :
    (∃ i, X ⊆ U i) ∨ X ⊆ (⋃ i, Cl i)ᶜ :=
  DifferentialGeometry.Topology.IsPreconnected.subset_piece_or_subset_compl_iUnion
    U Cl hUo hUd hCc hUC X hX hne hB

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem isOpen_coreInteriorImage (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : IsOpen (coreInteriorImage L j hj i) := by
  have hemb := L.cores.embedding i (slices j).time (L.time_late j hj)
  have hopen : IsOpen (Set.range (fun x : ↥(L.cores.domain i (slices j).time) =>
      L.cores.map i (slices j).time (L.time_late j hj) x)) :=
    Manifold.isOpen_range_of_isSmoothEmbedding (by simp) hemb
  have hoe : _root_.Topology.IsOpenEmbedding (fun x : ↥(L.cores.domain i (slices j).time) =>
      L.cores.map i (slices j).time (L.time_late j hj) x) := ⟨hemb.isEmbedding, hopen⟩
  have hV : IsOpen {x : ↥(L.cores.domain i (slices j).time) |
      x.val ∈ (L.truncation j i).inclusion '' ((L.truncation j i).core.interior : Set _)} :=
    (L.truncation j i).interior_image.preimage continuous_subtype_val
  have := hoe.isOpenMap _ hV
  convert this using 1
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨c, hc, rfl⟩ := hz
    exact ⟨⟨_, inclusion_mem_domain L j hj i c⟩, ⟨c, hc, rfl⟩, rfl⟩
  · rintro ⟨x, ⟨c, hc, hcx⟩, rfl⟩
    exact ⟨x.val, ⟨c, hc, hcx⟩, rfl⟩

theorem coreInteriorImage_disjoint (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j) :
    Pairwise fun i i' => Disjoint (coreInteriorImage L j hj i) (coreInteriorImage L j hj i') := by
  intro i i' hne
  refine (L.cores.disjoint (slices j).time (L.time_late j hj) hne).mono ?_ ?_
  · rintro _ ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i c, rfl⟩
  · rintro _ ⟨y, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i' c, rfl⟩

theorem range_coreMap_disjoint (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    {i i' : Fin L.cores.count} (hne : i ≠ i') :
    Disjoint (Set.range (coreMap L j hj i)) (Set.range (coreMap L j hj i')) := by
  refine (L.cores.disjoint (slices j).time (L.time_late j hj) hne).mono ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i c, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨_, inclusion_mem_domain L j hj i' c, rfl⟩

theorem isClosed_range_coreMap (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : IsClosed (Set.range (coreMap L j hj i)) :=
  (isCompact_range (coreMap L j hj i).continuous).isClosed

theorem coreInteriorImage_subset_range (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) : coreInteriorImage L j hj i ⊆ Set.range (coreMap L j hj i) := by
  rintro _ ⟨y, ⟨c, hc, rfl⟩, rfl⟩
  exact ⟨c, rfl⟩

theorem range_diff_subset_ports (L : LateCutFamily F K slices) (j : ℕ) (hj : L.first ≤ j)
    (i : Fin L.cores.count) :
    Set.range (coreMap L j hj i) \ coreInteriorImage L j hj i ⊆
      ⋃ q : Fin (L.truncation j i).count, Set.range (portPoint L j hj i q) := by
  rintro _ ⟨⟨c, rfl⟩, hn⟩
  have hb : c ∈ (L.truncation j i).core.model.boundary (L.truncation j i).core.Carrier := by
    by_contra hb'
    have hi : (L.truncation j i).core.model.IsInteriorPoint c :=
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint c).mpr hb'
    exact hn ⟨_, ⟨c, hi, rfl⟩, rfl⟩
  rw [(L.truncation j i).boundary_exhausted] at hb
  obtain ⟨q, y, rfl⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨q, y, (coreMap_boundary L j hj i q y).symm⟩

end DifferentialGeometry.RicciFlow.LongTime

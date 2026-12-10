module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Neck.CompactDomain

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps : ℝ} {x : M} {t : ℝ}

theorem StrongNeck.exists_compactDomain_region (nk : StrongNeck S D eps x t) :
    ∃ K : Geometry.Neck.CompactDomain M, K.carrier = nk.region ∧ x ∈ interior K.carrier := by
  have hsmall : (10 : ℝ) < eps⁻¹ := (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr
    (by linarith [nk.eps_small])
  have hsrc : univ ×ˢ Icc (-10 : ℝ) 10 ⊆ nk.map.source := by
    intro z hz
    exact nk.domain ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
  obtain ⟨K, hK⟩ := DifferentialGeometry.Geometry.Neck.exists_compactDomain_of_cylinder_slab nk.map
    (by norm_num : (-10 : ℝ) < 10) hsrc
  have hU : IsOpen (nk.map '' (univ ×ˢ Ioo (-10 : ℝ) 10)) :=
    DifferentialGeometry.image_opens_isOpen nk.map
      (U := ⟨univ ×ˢ Ioo (-10 : ℝ) 10, isOpen_univ.prod isOpen_Ioo⟩)
      ((prod_mono subset_rfl Ioo_subset_Icc_self).trans hsrc)
  refine ⟨K, hK, ?_⟩
  rw [hK]
  apply interior_maximal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hU
  exact ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, nk.center_eq⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps : ℝ} {x : M} {t : ℝ} {U : Set M}

omit [SigmaCompactSpace M] in
theorem LocalCap.exists_compactDomain (cap : LocalCap S D eps x t U) :
    ∃ K : Geometry.Neck.CompactDomain M, K.carrier = U ∧ x ∈ interior K.carrier := by
  obtain ⟨T, hT⟩ := DifferentialGeometry.Geometry.Neck.exists_compactDomain_of_cylinder_slab cap.tubeMap
    (by norm_num : (0 : ℝ) < 1) cap.tube_domain
  have hTtube : T.carrier = cap.tube := hT.trans cap.tube_eq
  have hU : U = cap.core.carrier ∪ T.carrier := by rw [hTtube]; exact cap.union_eq
  have hinter : (cap.core.carrier ∩ T.carrier).Nonempty := by
    let p : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
    have hp : cap.tubeMap (p, 0) ∈ frontier cap.core.carrier := by
      rw [← cap.inner_boundary]
      exact ⟨(p, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    rw [hTtube, cap.overlap_eq]
    exact ⟨_, hp⟩
  have hc : IsCompact U := cap.isCompact_carrier
  have hcoreU : cap.core.carrier ⊆ U := cap.core_inside.trans interior_subset
  have htubeU : T.carrier ⊆ U := fun z hz => hU.symm ▸ Or.inr hz
  have hregular : closure (interior U) = U := by
    apply subset_antisymm (closure_minimal interior_subset hc.isClosed)
    intro z hz
    have hz' : z ∈ cap.core.carrier ∪ T.carrier := hU ▸ hz
    rcases hz' with hz' | hz'
    · exact (closure_mono (interior_mono hcoreU)) (cap.core.regular_closed.symm ▸ hz')
    · exact (closure_mono (interior_mono htubeU)) (T.regular_closed.symm ▸ hz')
  refine ⟨{ carrier := U
            compact := hc
            connected := by rw [hU]; exact IsConnected.union hinter cap.core.connected T.connected
            regular_closed := hregular
            boundary_chart := ?_ }, rfl, cap.core_inside (interior_subset cap.center_inside)⟩
  intro y hy
  have hyt : y ∈ frontier T.carrier := by
    rw [hTtube, cap.boundary_eq]
    exact Or.inr hy
  obtain ⟨F, hyF, hzero, hside⟩ := T.boundary_chart y hyt
  have hycore : y ∉ cap.core.carrier := by
    intro hc
    exact disjoint_interior_frontier.le_bot ⟨cap.core_inside hc, hy⟩
  let F' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict F
    cap.core.carrierᶜ cap.core.compact.isClosed.isOpen_compl
  refine ⟨F', ⟨hyF, hycore⟩, hzero, ?_⟩
  intro z hz
  change z ∈ U ↔ F z 0 ≤ 0
  rw [hU, mem_union]
  constructor
  · rintro (hcore | htube)
    · exact (hz.2 hcore).elim
    · exact (hside z hz.1).mp htube
  · intro h
    exact Or.inr ((hside z hz.1).mpr h)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

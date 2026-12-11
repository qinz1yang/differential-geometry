module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.Defs
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Geometry.Neck.SpatialFixedRecentering
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps eta : ℝ} {x v : M} {U : Set M}

section CapLevels

variable (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap g eps x U) (nk : SpatialNeck g eta v)
  (hnk : ∀ z, L.tubeMap z = nk.map z)
include hnk

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.tube_eq_neck :
    L.tube = nk.map '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  rw [← L.tube_eq]
  exact image_congr fun z _ => hnk z

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.frontier_core_eq_neck :
    frontier L.core.carrier = nk.map '' (univ ×ˢ ({0} : Set ℝ)) := by
  rw [← L.inner_boundary]
  exact image_congr fun z _ => hnk z

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.frontier_eq_neck :
    frontier U = nk.map '' (univ ×ˢ ({1} : Set ℝ)) := by
  rw [← L.outer_boundary]
  exact image_congr fun z _ => hnk z

omit [T2Space M] hnk in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.tube_subset : L.tube ⊆ U :=
  subset_union_right.trans L.union_eq.ge

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.neck_mem_tube {θ : Sphere 2} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    nk.map (θ, t) ∈ L.tube := by
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.tube_eq_neck L nk hnk]
  exact ⟨(θ, t), ⟨mem_univ _, ht⟩, rfl⟩

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.neck_mem_core_iff (hwin : (4 : ℝ) < eta⁻¹) {θ : Sphere 2} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : nk.map (θ, t) ∈ L.core.carrier ↔ t = 0 := by
  have hsrc : ∀ (θ' : Sphere 2) {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
      ((θ', s) : Cylinder) ∈ nk.map.source := fun θ' s hs =>
    DifferentialGeometry.Geometry.Neck.SpatialNeck.mem_source nk θ' (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
  constructor
  · intro hcore
    have hb : nk.map (θ, t) ∈ frontier L.core.carrier :=
      L.overlap_eq ▸ ⟨hcore, DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.neck_mem_tube L nk hnk ht⟩
    rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.frontier_core_eq_neck L nk hnk] at hb
    obtain ⟨⟨w, b⟩, hb0, heq⟩ := hb
    have hb0' : b = 0 := hb0.2
    have h := DifferentialGeometry.Geometry.Neck.SpatialNeck.map_inj nk (hsrc w ⟨hb0'.ge, hb0'.le.trans zero_le_one⟩) (hsrc θ ht) heq
    exact (congrArg Prod.snd h).symm.trans hb0'
  · rintro rfl
    have hb : nk.map (θ, 0) ∈ frontier L.core.carrier := by
      rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.frontier_core_eq_neck L nk hnk]
      exact ⟨(θ, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    rw [← L.overlap_eq] at hb
    exact hb.1

omit [T2Space M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.neck_not_mem_of_one_lt (hwin : (4 : ℝ) < eta⁻¹) {θ : Sphere 2}
    {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 3) : nk.map (θ, t) ∉ U := by
  have hsrc : ∀ (θ' : Sphere 2) {s : ℝ}, s ∈ Ioo (-1 : ℝ) 4 →
      ((θ', s) : Cylinder) ∈ nk.map.source := fun θ' s hs =>
    DifferentialGeometry.Geometry.Neck.SpatialNeck.mem_source nk θ' (by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hSsrc : (univ : Set (Sphere 2)) ×ˢ Ioo (1 : ℝ) 3 ⊆ nk.map.source := fun z hz =>
    hsrc z.1 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hOsrc : (univ : Set (Sphere 2)) ×ˢ Ioo (0 : ℝ) 3 ⊆ nk.map.source := fun z hz =>
    hsrc z.1 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  set S := nk.map '' ((univ : Set (Sphere 2)) ×ˢ Ioo (1 : ℝ) 3) with hS
  have hSconn : IsPreconnected S :=
    (isPreconnected_univ.prod isPreconnected_Ioo).image _
      (nk.map.contMDiffOn_toFun.continuousOn.mono hSsrc)
  have hfrontU := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.frontier_eq_neck L nk hnk
  have hSdisj : ∀ y ∈ S, y ∉ frontier U := by
    rintro _ ⟨⟨θ1, s⟩, hs, rfl⟩ hf
    rw [hfrontU] at hf
    obtain ⟨⟨θ2, s2⟩, hs2, heq⟩ := hf
    have hs2' : s2 = 1 := hs2.2
    have h := DifferentialGeometry.Geometry.Neck.SpatialNeck.map_inj nk (hsrc θ2 ⟨by linarith, by linarith⟩) (hSsrc hs) heq
    have h2 : s2 = s := congrArg Prod.snd h
    linarith [hs.2.1]
  have hcover : S ⊆ interior U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hc : y ∈ closure U
    · left
      by_contra hi
      exact hSdisj y hy ⟨hc, hi⟩
    · exact Or.inr hc
  rcases hSconn.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset_closure) hcover with hin | hout
  · exfalso
    have hpf : nk.map (θ, 1) ∈ frontier U := by
      rw [hfrontU]
      exact ⟨(θ, 1), ⟨mem_univ _, rfl⟩, rfl⟩
    have hO : IsOpen (nk.map '' ((univ : Set (Sphere 2)) ×ˢ Ioo (0 : ℝ) 3)) :=
      nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        (isOpen_univ.prod isOpen_Ioo) hOsrc
    have hOU : nk.map '' ((univ : Set (Sphere 2)) ×ˢ Ioo (0 : ℝ) 3) ⊆ U := by
      rintro _ ⟨⟨θ1, s⟩, hs, rfl⟩
      rcases le_or_gt s 1 with h1 | h1
      · exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.tube_subset L (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.neck_mem_tube L nk hnk ⟨hs.2.1.le, h1⟩)
      · exact interior_subset (hin ⟨(θ1, s), ⟨mem_univ _, h1, hs.2.2⟩, rfl⟩)
    have hpint : nk.map (θ, 1) ∈ interior U :=
      interior_maximal hOU hO ⟨(θ, 1), ⟨mem_univ _, by norm_num, by norm_num⟩, rfl⟩
    exact hpf.2 hpint
  · intro hU
    exact hout ⟨(θ, t), ⟨mem_univ _, ht⟩, rfl⟩ (subset_closure hU)

end CapLevels

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

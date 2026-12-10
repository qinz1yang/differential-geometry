module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalAlternativeTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapChainTransition
public import DifferentialGeometry.Geometry.Neck.CompactDomainTransport
public import DifferentialGeometry.Geometry.Operator.Gradient.RegularSublevel

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck

universe u

variable {M : Type u} {N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace ThreeSpace M] [ChartedSpace ThreeSpace N]

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P]
  [T2Space P] [SigmaCompactSpace P]
variable {Mm : Type u} [TopologicalSpace Mm] [ChartedSpace ThreeSpace Mm] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Mm]
  [T2Space Mm] [SigmaCompactSpace Mm]

omit [T2Space P] [SigmaCompactSpace P] [T2Space Mm] [SigmaCompactSpace Mm] in
theorem StrongNeck.axial_fderiv_eq_of_right_trans
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {ym₀ ym₁ : P} {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps t₀ t : ℝ} {x₀ x₁ : Mm}
    {nk₀ : StrongNeck Sm Dm eps ym₀ t₀} {nk₁ : StrongNeck Sm Dm eps ym₁ t₀}
    {nk₀' : StrongNeck S D eps x₀ t} {nk₁' : StrongNeck S D eps x₁ t}
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞)
    (h₁ : nk₁'.map = nk₁.map.trans e) (h₀ : nk₀'.map = nk₀.map.trans e)
    {z : Cylinder} (hz : z ∈ nk₀'.map.source) (hzs : nk₀.map z ∈ e.source) :
    fderiv ℝ (fun a : ℝ => (nk₁'.map.symm (nk₀'.map (z.1, a))).2) z.2 1 =
      fderiv ℝ (fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2) z.2 1 := by
  have hz0 : z ∈ nk₀.map.source := by
    rw [h₀, PartialDiffeomorph.trans_source] at hz
    exact hz.1
  have hev : (fun a : ℝ => (nk₁'.map.symm (nk₀'.map (z.1, a))).2) =ᶠ[𝓝 z.2]
      fun a : ℝ => (nk₁.map.symm (nk₀.map (z.1, a))).2 := by
    have hc : ContinuousAt (fun a : ℝ => nk₀.map (z.1, a)) z.2 :=
      (nk₀.map.contMDiffOn_toFun.continuousOn.continuousAt
        (nk₀.map.open_source.mem_nhds hz0)).comp
        (continuous_const.continuousAt.prodMk continuous_id.continuousAt)
    have hmem : {a : ℝ | nk₀.map (z.1, a) ∈ e.source} ∈ 𝓝 z.2 :=
      hc.preimage_mem_nhds (e.open_source.mem_nhds hzs)
    refine Filter.eventually_of_mem hmem ?_
    intro a ha
    change nk₀.map (z.1, a) ∈ e.source at ha
    rw [h₁, h₀]
    beta_reduce
    simp only [PartialDiffeomorph.trans_apply, PartialDiffeomorph.trans_symm_apply, ha]
  exact congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hev.fderiv_eq

def orderedNeckChainTransport
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps t₀ t : ℝ} {V : Set P}
    (c : OrderedNeckChain Sm Dm eps t₀ V)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hV : V ⊆ e.source)
    (necks : ∀ i, StrongNeck S D eps (e (c.centers i)) t)
    (hmap : ∀ i, (necks i).map = (c.necks i).map.trans e) :
    OrderedNeckChain S D eps t (e '' V) where
  count := c.count
  count_pos := c.count_pos
  centers := fun i => e (c.centers i)
  necks := necks
  lo := c.lo
  hi := c.hi
  lo_lt_hi := c.lo_lt_hi
  inside := by
    intro i z hz
    have hVmem : (c.necks i).map z ∈ V := by
      have hmem : (c.necks i).map z ∈ ⋃ i,
          (c.necks i).map '' (Set.univ ×ˢ Set.Icc (c.lo i) (c.hi i)) :=
        Set.mem_iUnion.mpr ⟨i, ⟨z, hz, rfl⟩⟩
      exact c.swept_eq.ge hmem
    rw [hmap i, PartialDiffeomorph.trans_source]
    exact ⟨c.inside i hz, hV hVmem⟩
  swept_eq := by
    have h := congrArg (fun s => e '' s) c.swept_eq
    rw [Set.image_iUnion] at h
    rw [h]
    simp only [hmap, PartialDiffeomorph.image_trans]
  transition_increasing := by
    intro i j hij z hz hmem
    have hz0 : z ∈ (c.necks i).map.source := by
      rw [hmap i, PartialDiffeomorph.trans_source] at hz
      exact hz.1
    have hzs : (c.necks i).map z ∈ e.source := by
      rw [hmap i, PartialDiffeomorph.trans_source] at hz
      exact hz.2
    have hkj : (c.necks i).map z ∈ (c.necks j).map.target := by
      rw [hmap j, PartialDiffeomorph.trans_target] at hmem
      obtain ⟨w, ⟨hw1, hw2⟩, hwe⟩ := hmem
      have : w = (c.necks i).map z := by
        rw [hmap i, PartialDiffeomorph.trans_apply] at hwe
        exact _root_.PartialDiffeomorph.injOn_of_subset_source e (subset_refl e.source) hw1 hzs hwe
      rwa [this] at hw2
    have hsrc := c.transition_increasing i j hij z hz0 hkj
    rw [StrongNeck.axial_fderiv_eq_of_right_trans e (hmap j) (hmap i) hz hzs]
    exact hsrc

def LocalCap.map
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps t₀ t : ℝ} {ym : P} {Um : Set P}
    (L : LocalCap (M := P) Sm Dm eps ym t₀ Um)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hU : Um ⊆ e.source)
    (chain : OrderedNeckChain S D eps t (e '' L.tube)) :
    LocalCap (M := Mm) S D eps (e ym) t (e '' Um) := by
  have hcoreU : L.core.carrier ⊆ Um := Set.subset_union_left.trans L.union_eq.ge
  have htubeU : L.tube ⊆ Um := Set.subset_union_right.trans L.union_eq.ge
  have hcore : L.core.carrier ⊆ e.source := hcoreU.trans hU
  have htube : L.tube ⊆ e.source := htubeU.trans hU
  have htube_cpt : IsCompact L.tube := L.isCompact_tube
  have hcore_cpt : IsCompact L.core.carrier := L.core.compact
  have hU_cpt : IsCompact Um := L.isCompact_carrier
  have hcore_closed : IsClosed L.core.carrier := hcore_cpt.isClosed
  have htube_closed : IsClosed L.tube := htube_cpt.isClosed
  have hU_closed : IsClosed Um := hU_cpt.isClosed
  have hecore_cpt : IsCompact (e '' L.core.carrier) :=
    hcore_cpt.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hcore)
  have hetube_cpt : IsCompact (e '' L.tube) :=
    htube_cpt.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono htube)
  have heU_cpt : IsCompact (e '' Um) :=
    hU_cpt.image_of_continuousOn (e.contMDiffOn_toFun.continuousOn.mono hU)
  have hecore_closed : IsClosed (e '' L.core.carrier) := hecore_cpt.isClosed
  have hetube_closed : IsClosed (e '' L.tube) := hetube_cpt.isClosed
  have heU_closed : IsClosed (e '' Um) := heU_cpt.isClosed
  refine {
    core := L.core.map e hcore
    core_inside := ?_
    center_inside := ?_
    coreModel := Classical.choice
      (DifferentialGeometry.Topology.ThreeManifold.CapCore.image_of_partialDiffeomorph L.coreModel e hcore)
    tube := e '' L.tube
    tubeMap := L.tubeMap.trans e
    tube_domain := ?_
    tube_eq := ?_
    union_eq := ?_
    overlap_eq := ?_
    inner_boundary := ?_
    outer_boundary := ?_
    boundary_eq := ?_
    boundaries_disjoint := ?_
    chain := chain
    coreBoundaryMap := fun z => e (L.coreBoundaryMap z)
    core_boundary_eq := ?_ }
  · change e '' L.core.carrier ⊆ interior (e '' Um)
    exact (Set.image_mono L.core_inside).trans
      (le_of_eq (e.toOpenPartialHomeomorph.image_interior_of_subset_source hU))
  · change e ym ∈ interior (e '' L.core.carrier)
    rw [← show e '' interior L.core.carrier = interior (e '' L.core.carrier) from
      e.toOpenPartialHomeomorph.image_interior_of_subset_source hcore]
    exact ⟨ym, L.center_inside, rfl⟩
  · intro z hz
    rw [PartialDiffeomorph.trans_source]
    exact ⟨L.tube_domain hz, htube (L.tube_eq ▸ ⟨z, hz, rfl⟩)⟩
  · rw [PartialDiffeomorph.image_trans, L.tube_eq]
  · change e '' Um = e '' L.core.carrier ∪ e '' L.tube
    rw [← Set.image_union]
    exact congrArg _ L.union_eq
  · change e '' L.core.carrier ∩ e '' L.tube = frontier (e '' L.core.carrier)
    rw [← _root_.PartialDiffeomorph.image_inter_of_subset_source e hcore htube, L.overlap_eq,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcore_closed hcore hecore_closed]
  · change (L.tubeMap.trans e) '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      frontier (e '' L.core.carrier)
    rw [PartialDiffeomorph.image_trans, L.inner_boundary,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcore_closed hcore hecore_closed]
  · rw [PartialDiffeomorph.image_trans, L.outer_boundary,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hU_closed hU heU_closed]
  · change frontier (e '' L.tube) = frontier (e '' L.core.carrier) ∪ frontier (e '' Um)
    rw [← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e htube_closed htube hetube_closed,
      L.boundary_eq, Set.image_union,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcore_closed hcore hecore_closed,
      Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hU_closed hU heU_closed]
  · change Disjoint (frontier (e '' L.core.carrier)) (frontier (e '' Um))
    rw [← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hcore_closed hcore hecore_closed,
      ← Geometry.Operator.partialDiffeomorph_image_frontier_of_subset_source e hU_closed hU heU_closed]
    exact L.boundaries_disjoint.image
      (_root_.PartialDiffeomorph.injOn_of_subset_source e (subset_refl e.source))
      (hcore_closed.frontier_subset.trans hcore) (hU_closed.frontier_subset.trans hU)
  · intro z
    rw [PartialDiffeomorph.trans_apply, L.core_boundary_eq]

omit [SigmaCompactSpace P] [SigmaCompactSpace Mm] in
@[simp] theorem LocalCap.map_tube
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps t : ℝ} {ym : P} {Um : Set P}
    (L : LocalCap (M := P) Sm Dm eps ym 0 Um)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hU : Um ⊆ e.source)
    (chain : OrderedNeckChain S D eps t (e '' L.tube)) :
    (LocalCap.map L e hU chain).tube = e '' L.tube := rfl

omit [SigmaCompactSpace P] [SigmaCompactSpace Mm] in
@[simp] theorem LocalCap.map_core_carrier
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps t : ℝ} {ym : P} {Um : Set P}
    (L : LocalCap (M := P) Sm Dm eps ym 0 Um)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hU : Um ⊆ e.source)
    (chain : OrderedNeckChain S D eps t (e '' L.tube)) :
    (LocalCap.map L e hU chain).core.carrier =
      e '' L.core.carrier := rfl

omit [T2Space Mm] [SigmaCompactSpace Mm] in
theorem nonempty_orderedNeckChain_of_swept_eq {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)} {eps t : ℝ} {x : Mm} {V : Set Mm}
    (nt : StrongNeck S D eps x t) (hV : V = nt.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) :
    Nonempty (OrderedNeckChain S D eps t V) :=
  ⟨hV.symm ▸ OrderedNeckChain.single nt⟩

def LocalCap.mapOfNeckFamily
    {Dm : Analysis.TimeInterval.RealTimeInterval} {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps t : ℝ} {ym : P} {Um : Set P}
    (L : LocalCap (M := P) Sm Dm eps ym 0 Um)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hU : Um ⊆ e.source)
    (necks : ∀ i, StrongNeck S D eps (e (L.chain.centers i)) t)
    (hmap : ∀ i, (necks i).map = (L.chain.necks i).map.trans e) :
    LocalCap (M := Mm) S D eps (e ym) t (e '' Um) :=
  LocalCap.map L e hU
    (orderedNeckChainTransport L.chain e
      (Set.subset_union_right.trans L.union_eq.ge |>.trans hU) necks hmap)

omit [SigmaCompactSpace P] [SigmaCompactSpace Mm] in
theorem canonicalAlternative_transport_cap {Dm : Analysis.TimeInterval.RealTimeInterval}
    {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps C t : ℝ} {ym : P} {x : Mm} {Um : Set P}
    (L : LocalCap (M := P) Sm Dm eps ym 0 Um)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hU : Um ⊆ e.source)
    (chain : OrderedNeckChain S D eps t (e '' L.tube)) (hbase : e ym = x)
    (deep : ∀ y ∈ e '' L.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y) :
    Nonempty (CanonicalAlternative S D eps C x t (e '' Um)) := by
  subst hbase
  exact ⟨CanonicalAlternative.cap
    (LocalCap.map L e hU chain) deep⟩

omit [SigmaCompactSpace P] [SigmaCompactSpace Mm] in
theorem canonicalAlternative_transport_cap_of_necks {Dm : Analysis.TimeInterval.RealTimeInterval}
    {Sm : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := Mm)}
    {eps C t : ℝ} {ym : P} {x : Mm} {Um : Set P}
    (L : LocalCap (M := P) Sm Dm eps ym 0 Um)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P Mm ∞) (hU : Um ⊆ e.source)
    (necks : ∀ i, StrongNeck S D eps (e (L.chain.centers i)) t)
    (hmap : ∀ i, (necks i).map = (L.chain.necks i).map.trans e) (hbase : e ym = x)
    (deep : ∀ y ∈ e '' L.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric t) x y) :
    Nonempty (CanonicalAlternative S D eps C x t (e '' Um)) :=
  canonicalAlternative_transport_cap L e hU
    (orderedNeckChainTransport L.chain e
      (Set.subset_union_right.trans L.union_eq.ge |>.trans hU) necks hmap) hbase deep

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

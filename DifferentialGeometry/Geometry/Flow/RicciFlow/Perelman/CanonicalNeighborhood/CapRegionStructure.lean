module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
public import DifferentialGeometry.Topology.PuncturedConnected
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

section
open DifferentialGeometry.CheegerGromovCompactness

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Tensor0SBundle _root_.MeasureTheory

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}




omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.metricDistance_ge_of_not_mem_riemannianBallOf [PreconnectedSpace M]
    (g : SmoothRiemannianMetric ThreeSpaceModel M) {x y : M} {r : ℝ}
    (h : y ∉ riemannianBallOf (I := ThreeSpaceModel) g x r) :
    r ≤ metricDistance g x y :=
  (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top (I := ThreeSpaceModel) g x y)).mp
    (not_lt.mp h)

omit [T2Space M] [SigmaCompactSpace M] in
theorem canonicalAlternative_cap_of_tube_disjoint_ball [PreconnectedSpace M]
    {eps C : ℝ} {x : M} {t : ℝ} {U : Set M} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}
    (L : LocalCap S eps x t U) {r : ℝ}
    (hr : 10000 / Real.sqrt (S.scalar t x) ≤ r)
    (havoid : ∀ y ∈ L.tube, y ∉ riemannianBallOf (I := ThreeSpaceModel) (S.base.metric t) x r) :
    Nonempty (CanonicalAlternative S eps C x t U) :=
  ⟨CanonicalAlternative.cap L fun y hy =>
    hr.trans (metricDistance_ge_of_not_mem_riemannianBallOf (S.base.metric t) (havoid y hy))⟩

omit [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.frontier_image_univ_prod_Icc {a b : ℝ} (hab : a ≤ b)
    (Φ : PartialDiffeomorph Geometry.Neck.CylinderModel ThreeSpaceModel Cylinder M ∞)
    (hsub : Set.univ ×ˢ Set.Icc a b ⊆ Φ.source)
    (hci : IsClosed (Φ '' (Set.univ ×ˢ Set.Icc a b))) :
    frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) = Φ '' (Set.univ ×ˢ ({a, b} : Set ℝ)) := by
  have h := Φ.toOpenPartialHomeomorph.image_frontier_of_subset_source hsub
    (isClosed_univ.prod isClosed_Icc) hci
  simpa only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, frontier_univ_prod_eq,
    frontier_Icc hab] using h.symm

section NeckChain

variable {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.tube_window_subset_source {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) :
    Set.univ ×ˢ Set.Icc (0 : ℝ) 1 ⊆ nk.map.source := by
  have h1 : (1 : ℝ) < eps⁻¹ := by
    have h : (1 / 11 : ℝ)⁻¹ < eps⁻¹ :=
      (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1 / 11) nk.eps_pos).2 nk.eps_small
    norm_num at h
    linarith
  intro y hy
  exact nk.domain ⟨trivial, ⟨by linarith [hy.2.1], by linarith [hy.2.2, h1]⟩⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem StrongNeck.self_transition_deriv_pos {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) {z : Cylinder} (hz : z ∈ nk.map.source) :
    0 < fderiv ℝ (fun a : ℝ => (nk.map.symm (nk.map (z.1, a))).2) z.2 1 := by
  have hpre : {a : ℝ | (z.1, a) ∈ nk.map.source} ∈ 𝓝 z.2 :=
    (nk.map.open_source.preimage (by continuity)).mem_nhds hz
  have hev : (fun a : ℝ => (nk.map.symm (nk.map (z.1, a))).2) =ᶠ[𝓝 z.2]
      (fun a : ℝ => a) := by
    refine Filter.eventually_of_mem hpre ?_
    intro a ha
    change (nk.map.symm (nk.map (z.1, a))).2 = a
    exact congrArg Prod.snd (nk.map.left_inv' ha)
  rw [hev.fderiv_eq]
  simp

noncomputable def OrderedNeckChain.single {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) :
    OrderedNeckChain S eps t (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) where
  count := 1
  count_pos := by norm_num
  centers := fun _ => x
  necks := fun _ => nk
  lo := fun _ => 0
  hi := fun _ => 1
  lo_lt_hi := fun _ => by norm_num
  inside := fun _ => nk.tube_window_subset_source
  swept_eq := (Set.iUnion_const _).symm
  transition_increasing := by
    intro i j hij
    simp at hij

noncomputable def OrderedNeckChain.pair {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) :
    OrderedNeckChain S eps t (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) where
  count := 2
  count_pos := by norm_num
  centers := fun _ => x
  necks := fun _ => nk
  lo := fun _ => 0
  hi := fun _ => 1
  lo_lt_hi := fun _ => by norm_num
  inside := fun _ => nk.tube_window_subset_source
  swept_eq := (Set.iUnion_const _).symm
  transition_increasing := by
    intro i j hij z hz _
    exact nk.self_transition_deriv_pos hz

omit [T2Space M] [SigmaCompactSpace M] in
theorem nonempty_orderedNeckChain_of_strongNeck {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) :
    Nonempty (OrderedNeckChain S eps t (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1))) :=
  ⟨OrderedNeckChain.single nk⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem OrderedNeckChain.exists_neck_of_mem {eps t : ℝ} {V : Set M}
    (c : OrderedNeckChain S eps t V) {y : M} (hy : y ∈ V) :
    ∃ i : Fin c.count, y ∈ (c.necks i).map '' (Set.univ ×ˢ Set.Icc (c.lo i) (c.hi i)) := by
  rw [c.swept_eq] at hy
  simpa only [Set.mem_iUnion] using hy

omit [SigmaCompactSpace M] in
theorem StrongNeck.frontier_region_eq_union_boundary_spheres {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) :
    frontier nk.region = nk.map '' (Set.univ ×ˢ ({-10} : Set ℝ)) ∪
      nk.map '' (Set.univ ×ˢ ({10} : Set ℝ)) := by
  rw [nk.frontier_region]
  have hset : ({-10, 10} : Set ℝ) = ({-10} : Set ℝ) ∪ {10} := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  simp only [hset, Set.prod_union, Set.image_union]

omit [SigmaCompactSpace M] in
theorem StrongNeck.frontier_window_eq_union_boundary_spheres {eps : ℝ} {x : M} {t : ℝ}
    (nk : StrongNeck S eps x t) :
    frontier (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) =
      nk.map '' (Set.univ ×ˢ ({0} : Set ℝ)) ∪ nk.map '' (Set.univ ×ˢ ({1} : Set ℝ)) := by
  have hsub := nk.tube_window_subset_source
  have hcompact : IsCompact (Set.univ ×ˢ Set.Icc (0 : ℝ) 1 : Set Cylinder) :=
    isCompact_univ.prod isCompact_Icc
  have hci : IsClosed (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (hcompact.image_of_continuousOn (nk.map.contMDiffOn_toFun.continuousOn.mono hsub)).isClosed
  have h' : frontier (nk.map '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) =
      nk.map '' (Set.univ ×ˢ ({0, 1} : Set ℝ)) := by
    have h := nk.map.toOpenPartialHomeomorph.image_frontier_of_subset_source hsub
      (isClosed_univ.prod isClosed_Icc) hci
    simpa only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, frontier_univ_prod_eq,
      frontier_Icc (by norm_num : (0 : ℝ) ≤ 1)] using h.symm
  rw [h']
  have hset : ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ {1} := by
    ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  simp only [hset, Set.prod_union, Set.image_union]

omit [T2Space M] [SigmaCompactSpace M] in
theorem OrderedNeckChain.isCompact_swept {eps t : ℝ} {V : Set M}
    (c : OrderedNeckChain S eps t V) : IsCompact V := by
  rw [c.swept_eq]
  exact isCompact_iUnion fun i => (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
    ((c.necks i).map.contMDiffOn_toFun.continuousOn.mono (c.inside i))

omit [T2Space M] [SigmaCompactSpace M] in
theorem LocalCap.isCompact_tube {eps : ℝ} {x : M} {t : ℝ} {U : Set M}
    (c : LocalCap S eps x t U) : IsCompact c.tube := c.chain.isCompact_swept

omit [T2Space M] [SigmaCompactSpace M] in
theorem LocalCap.isCompact_carrier {eps t : ℝ} {x : M} {U : Set M}
    (c : LocalCap S eps x t U) : IsCompact U := by
  rw [c.union_eq]
  exact c.core.compact.union c.isCompact_tube

end NeckChain

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [PreconnectedSpace M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}
  {eps t : ℝ} {p : M} {U : Set M}

omit [T2Space M] in
theorem LocalCap.tube_depth_of_ball_subset_core_interior
    (cap : LocalCap S eps p t U) (g : SmoothRiemannianMetric ThreeSpaceModel M) {r : ℝ}
    (hball : riemannianBallOf g p r ⊆ interior cap.core.carrier) :
    ∀ y ∈ cap.tube, r ≤ metricDistance g p y := by
  intro y hy
  apply metricDistance_ge_of_not_mem_riemannianBallOf g
  intro hnear
  have hboth : y ∈ cap.core.carrier ∩ cap.tube := ⟨interior_subset (hball hnear), hy⟩
  have hfront : y ∈ frontier cap.core.carrier := cap.overlap_eq ▸ hboth
  exact disjoint_interior_frontier.le_bot ⟨hball hnear, hfront⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]

section

open Set _root_.Metric



end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]


end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

module

public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PositiveComponentModels
public import DifferentialGeometry.Geometry.Neck.ProjectivePresentation
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Extension
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreBallReplacement
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCappingBridge
public import Mathlib.Topology.Order.ProjIcc
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBall
public import DifferentialGeometry.Topology.ThreeManifold.CutCapTopology
public import DifferentialGeometry.Geometry.Metric.Distance.Boundary
public import DifferentialGeometry.Topology.Connected.CoverBySides
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.Manifold.BallCharts.Frontier

@[expose] public section
section x_descaf_design_111_10

set_option autoImplicit false
noncomputable section
open Set Metric Manifold
open DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] (T : TubeSystem M)

omit [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M] in
theorem central_and_boundary_spheres_subset_of_closedBand_subset
    (a : T.Index) {K : Set M}
    (h : T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ K) :
    range (fun z : Sphere 2 => T.tube a (z,⟨0,by norm_num⟩)) ⊆ K ∧
      ∀ side : Bool, range (T.boundarySphere (a,side)) ⊆ K := by
  constructor
  · rintro _ ⟨z,rfl⟩
    exact h (mem_image_of_mem (T.tube a) (by norm_num))
  · intro side
    rintro _ ⟨z,rfl⟩
    apply h
    refine ⟨(z,boundaryLevel side),?_,rfl⟩
    cases side <;> norm_num [boundaryLevel]

omit [T2Space M] in
theorem closedBand_subset_cap_core_interior_or_meets_inner_boundary
    {J : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) J}
    {eps t : ℝ} {x : M} {U : Set M} (cap : LocalCap S eps x t U)
    (a : T.Index) (q : TubeDomain) (hq : q.2.val ∈ Icc (-1 : ℝ) 1)
    (hcontact : T.tube a q ∈ cap.core.carrier) :
    (T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ interior cap.core.carrier) ∨
      ∃ (r : TubeDomain) (z : Sphere 2), r.2.val ∈ Icc (-1 : ℝ) 1 ∧
        T.tube a r = cap.tubeMap (z,0) := by
  rcases Set.disjoint_or_nonempty_inter
      (T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}) (frontier cap.core.carrier) with hd | h
  · exact Or.inl (DifferentialGeometry.Topology.isPreconnected_subset_interior_of_meets_of_disjoint_frontier
      (T.isPreconnected_closedBand a) ⟨T.tube a q,mem_image_of_mem (T.tube a) hq,hcontact⟩ hd)
  · obtain ⟨w,⟨r,hr,hrw⟩,hw⟩ := h
    obtain ⟨⟨z,s⟩,hs,heq⟩ := cap.inner_boundary.symm ▸ hw
    obtain rfl : s = 0 := hs.2
    exact Or.inr ⟨r,z,hr,hrw.trans heq.symm⟩

omit [T2Space M] in
theorem closedBand_subset_cap_core_interior_or_far_inner_boundary
    {J : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) J}
    {eps t : ℝ} {x : M} {U : Set M} (cap : LocalCap S eps x t U)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x y)
    (a : T.Index) (q : TubeDomain) (hq : q.2.val ∈ Icc (-1 : ℝ) 1)
    (hcontact : T.tube a q ∈ cap.core.carrier) :
    (T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ interior cap.core.carrier) ∨
      ∃ (r : TubeDomain) (z : Sphere 2), r.2.val ∈ Icc (-1 : ℝ) 1 ∧
        T.tube a r = cap.tubeMap (z,0) ∧
        10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x (T.tube a r) := by
  obtain h | ⟨r,z,hr,he⟩ := T.closedBand_subset_cap_core_interior_or_meets_inner_boundary cap a q hq hcontact
  · exact Or.inl h
  · refine Or.inr ⟨r,z,hr,he,?_⟩
    apply hdepth
    rw [he,← cap.tube_eq]
    exact mem_image_of_mem cap.tubeMap ⟨mem_univ _,le_rfl,zero_le_one⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] (T : TubeSystem M)

theorem closedBand_subset_closedBall_of_spatialNeck
    {g : SmoothRiemannianMetric ThreeModel M} {eps : ℝ} {p : M}
    (nk : Geometry.Neck.SpatialNeck g eps p) (a : T.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 → T.tube a q = nk.map (q.1,q.2.val)) :
    T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ riemannianClosedBallOf g p
      (7 * Real.sqrt (1+eps) / Real.sqrt (metricScalarAt g p)) := by
  have hsmall : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (nk.eps_small.trans (by norm_num))
  rintro _ ⟨q,hq,rfl⟩
  rw [hmap q hq]
  have h := nk.image_slab_subset_closedBall zero_le_one hsmall
    (show nk.map (q.1,q.2.val) ∈ nk.map '' (univ ×ˢ Icc (-(1 : ℝ)) 1) from
      ⟨(q.1,q.2.val),⟨mem_univ _,hq⟩,rfl⟩)
  simpa only [show (1 : ℝ)+6=7 by norm_num] using h

theorem closedBand_subset_cap_core_interior_or_center_far_of_spatialNeck
    {J : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) J}
    {eps epsc t : ℝ} {x p : M} {U : Set M} (cap : LocalCap S epsc x t U)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.base.metric t) eps p)
    (a : T.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 → T.tube a q = nk.map (q.1,q.2.val))
    (q : TubeDomain) (hq : q.2.val ∈ Icc (-1 : ℝ) 1)
    (hcontact : T.tube a q ∈ cap.core.carrier) :
    (T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ interior cap.core.carrier) ∨
      ∃ (r : TubeDomain) (z : Sphere 2), r.2.val ∈ Icc (-1 : ℝ) 1 ∧
        T.tube a r = cap.tubeMap (z,0) ∧
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)) ≤
          riemannianEDistOf (S.base.metric t) x p +
            ENNReal.ofReal (7 * Real.sqrt (1+eps) / Real.sqrt (metricScalarAt (S.base.metric t) p)) := by
  obtain h | ⟨r,z,hr,he,hfar⟩ := T.closedBand_subset_cap_core_interior_or_far_inner_boundary
    cap hdepth a q hq hcontact
  · exact Or.inl h
  · refine Or.inr ⟨r,z,hr,he,?_⟩
    have hbound : T.tube a r ∈ riemannianClosedBallOf (S.base.metric t) p
        (7 * Real.sqrt (1+eps) / Real.sqrt (metricScalarAt (S.base.metric t) p)) :=
      T.closedBand_subset_closedBall_of_spatialNeck nk a hmap ⟨r,hr,rfl⟩
    have hreal : ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)) ≤
        ENNReal.ofReal (Geometry.Metric.metricDistance (S.base.metric t) x (T.tube a r)) :=
      ENNReal.ofReal_le_ofReal hfar
    have hdist : ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)) ≤
        riemannianEDistOf (S.base.metric t) x (T.tube a r) :=
      le_trans hreal ENNReal.ofReal_toReal_le
    exact le_trans hdist (le_trans (riemannianEDistOf_triangle (S.base.metric t) x p (T.tube a r))
      (add_le_add_right hbound _))

theorem closedBand_subset_cap_core_interior_of_spatialNeck_center_close
    {J : RealTimeInterval} {S : SolutionOn (I := ThreeModel) (M := M) J}
    {eps epsc t : ℝ} {x p : M} {U : Set M} (cap : LocalCap S epsc x t U)
    (hdepth : ∀ y ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t x) ≤ Geometry.Metric.metricDistance (S.base.metric t) x y)
    (nk : Geometry.Neck.SpatialNeck (S.base.metric t) eps p)
    (a : T.Index)
    (hmap : ∀ q : TubeDomain, q.2.val ∈ Icc (-1 : ℝ) 1 → T.tube a q = nk.map (q.1,q.2.val))
    (hclose : riemannianEDistOf (S.base.metric t) x p +
      ENNReal.ofReal (7 * Real.sqrt (1+eps) / Real.sqrt (metricScalarAt (S.base.metric t) p)) <
        ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x))) :
    T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ interior cap.core.carrier := by
  have hcapture := DifferentialGeometry.Geometry.Metric.riemannianEDistOf_ball_subset_of_le_frontier_distance
    (S.base.metric t) cap.center_inside (r := ENNReal.ofReal (10000 / Real.sqrt (S.scalar t x)))
    (fun y hy => (ENNReal.ofReal_le_ofReal (hdepth y ((cap.overlap_eq.symm ▸ hy).2))).trans
      ENNReal.ofReal_toReal_le)
  intro y hy
  apply hcapture
  exact ((riemannianEDistOf_triangle (S.base.metric t) x p y).trans
    (add_le_add_right (T.closedBand_subset_closedBall_of_spatialNeck nk a hmap hy) _)).trans_lt hclose

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

end

section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

end DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem

end
end
end x_descaf_design_111_10

noncomputable section

open Set Metric Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)
  {Ω : Set M.Carrier} (cap : Geometry.Neck.CapCore Ω) (outer : T.Boundary)
  (hfront : frontier Ω = range (T.boundarySphere outer))
  (s : Finset T.Boundary)
  (B : T.Boundary → PartialDiffeomorph Manifold.ThreeSpaceModel Manifold.ThreeSpaceModel ThreeSpace M.Carrier ∞)
  (hB : ∀ b ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (B b).source)
  (hinside : ∀ b ∈ s, B b '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
  (hdis : (s : Set T.Boundary).Pairwise (fun b c =>
    Disjoint (B b '' closedBall (0 : ThreeSpace) 1) (B c '' closedBall (0 : ThreeSpace) 1)))
  (hsphere : ∀ b ∈ s, B b '' sphere (0 : ThreeSpace) 1 = range (T.boundarySphere b))
  (x : T.core)
  (hcomponent : Ω \ ⋃ b ∈ s, B b '' ball (0 : ThreeSpace) 1 =
    (Subtype.val : T.core → M.Carrier) '' connectedComponent x)

include hfront hinside hsphere in
private theorem outer_not_mem : outer ∉ s := by
  intro hout
  let q : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hq : T.boundarySphere outer q ∈ frontier Ω := hfront.symm ▸ mem_range_self q
  have hbq : T.boundarySphere outer q ∈ B outer '' sphere (0 : ThreeSpace) 1 :=
    (hsphere outer hout).symm ▸ mem_range_self q
  exact hq.2 (hinside outer hout (image_mono sphere_subset_closedBall hbq))

include cap hfront hB hinside hdis hsphere hcomponent

theorem frontier_coreComponent_union_caps_of_finite_ball_complement :
    frontier (C.coreInclusion '' connectedComponent x ∪ ⋃ b ∈ s, range (C.cap b)) =
      range (C.coreInclusion.comp (T.coreBoundarySphere outer)) := by
  obtain ⟨_,J,hJ,hJimage,hcoreEq,_,_⟩ :=
    C.nonempty_capCore_union_caps_of_finite_ball_complement cap s B hB hinside hdis hsphere x hcomponent
  have hinc := (T.toTopological.boundary_incidence_of_finite_ball_complement_component
    cap.isCompact_carrier.isClosed outer hfront s B hB hinside hdis hsphere x hcomponent).1
  rw [← hJimage, ← J.image_frontier_of_isCompact cap.isCompact_carrier hJ, hfront]
  ext y
  constructor
  · rintro ⟨_,⟨q,rfl⟩,rfl⟩
    exact ⟨q,(hcoreEq (T.coreBoundarySphere outer q) (hinc outer (Or.inl rfl) q)).symm⟩
  · rintro ⟨q,rfl⟩
    exact ⟨T.boundarySphere outer q,mem_range_self q,
      hcoreEq (T.coreBoundarySphere outer q) (hinc outer (Or.inl rfl) q)⟩

theorem coreComponent_union_caps_inter_cap_of_finite_ball_complement :
    (C.coreInclusion '' connectedComponent x ∪ ⋃ b ∈ s, range (C.cap b)) ∩
        range (C.cap outer) = range (C.coreInclusion.comp (T.coreBoundarySphere outer)) := by
  have hnot : outer ∉ s := outer_not_mem outer hfront s B hinside hsphere
  have hinc := (T.toTopological.boundary_incidence_of_finite_ball_complement_component
    cap.isCompact_carrier.isClosed outer hfront s B hB hinside hdis hsphere x hcomponent).1
  apply Subset.antisymm
  · rintro y ⟨hy,hycap⟩
    rcases hy with hycore | hy
    · exact (C.core_cap_intersection outer).subset
        ⟨image_subset_range _ _ hycore,hycap⟩
    · obtain ⟨b,hb,hyb⟩ := mem_iUnion₂.mp hy
      exact False.elim (disjoint_left.mp (C.cap_disjoint (i := b) (j := outer) (fun he => hnot (he ▸ hb))) hyb hycap)
  · rintro y ⟨q,rfl⟩
    refine ⟨Or.inl ⟨T.coreBoundarySphere outer q,hinc outer (Or.inl rfl) q,rfl⟩,?_⟩
    refine ⟨sphereToClosedCell ((C.attaching outer).symm q),?_⟩
    exact (C.boundary_eq outer _).trans (congrArg C.coreInclusion
      (congrArg (T.coreBoundarySphere outer) ((C.attaching outer).apply_symm_apply q)))

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem isPoincareStandard_discardedComponent_of_finite_ball_complement
    {Ω : Set M.Carrier} (cap : Geometry.Neck.CapCore Ω) (outer : E.tubes.Boundary)
    (hfront : frontier Ω = range (E.tubes.boundarySphere outer))
    (s : Finset E.tubes.Boundary)
    (B : E.tubes.Boundary → PartialDiffeomorph Manifold.ThreeSpaceModel Manifold.ThreeSpaceModel ThreeSpace M.Carrier ∞)
    (hB : ∀ b ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (B b).source)
    (hinside : ∀ b ∈ s, B b '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
    (hdis : (s : Set E.tubes.Boundary).Pairwise (fun b c =>
      Disjoint (B b '' closedBall (0 : ThreeSpace) 1) (B c '' closedBall (0 : ThreeSpace) 1)))
    (hsphere : ∀ b ∈ s, B b '' sphere (0 : ThreeSpace) 1 = range (E.tubes.boundarySphere b))
    (x : E.tubes.core)
    (hcomponent : Ω \ ⋃ b ∈ s, B b '' ball (0 : ThreeSpace) 1 =
      (Subtype.val : E.tubes.core → M.Carrier) '' connectedComponent x)
    (d : E.discarded.Carrier) (hd : E.presentation (E.capping.coreInclusion x) = Sum.inr d) :
    isPoincareStandard (E.discarded.component (ConnectedComponents.mk d)).Carrier := by
  have hstd := E.capping.isPoincareStandard_component_of_finite_ball_complement
    cap outer hfront s B hB hinside hdis hsphere x hcomponent
  obtain ⟨e⟩ := E.cappedDiscardedPresentationRealization x d hd
  exact isPoincareStandard_of_diffeomorph e.val.symm hstd

end DifferentialGeometry.Topology.SphericalCutCapTransition

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

end DifferentialGeometry.Topology.SphericalCapping

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

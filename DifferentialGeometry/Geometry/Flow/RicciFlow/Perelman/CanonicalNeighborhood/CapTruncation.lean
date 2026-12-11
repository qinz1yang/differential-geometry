module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCollarDepth
public import DifferentialGeometry.Topology.Diffeomorph.FiberwiseAffine
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallComplementCylinder
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.CapCylinder
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Neck.SpatialNeckTopology
public import DifferentialGeometry.Topology.Manifold.SliceEmbedding
public import DifferentialGeometry.Topology.Manifold.SignedGraphCollar
public import DifferentialGeometry.Geometry.Neck.SphericalBarrier
import all DifferentialGeometry.Geometry.Neck.SphericalBarrier
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
public import DifferentialGeometry.Topology.Manifold.CylinderSlabBoundary
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Neck.CompactDomain

public section

open DifferentialGeometry.Geometry.Neck (exists_compactDomain_of_cylinder_slab)

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps t : ℝ} {x : M} {U : Set M}

omit [T2Space M] in
theorem LocalCap.mem_truncated_core_on_tube
    (cap : LocalCap S D eps x t U) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (q : Sphere 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    cap.tubeMap (q,s) ∈ cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c) ↔ s ≤ c := by
  constructor
  · rintro (hcore | ⟨z,hz,hzeq⟩)
    · have hzero := (cap.tube_map_mem_core_iff hs).mp hcore
      exact hzero ▸ hc.1.le
    · have heq := cap.tubeMap.injOn
        (cap.tube_domain ⟨hz.1,hz.2.1,hz.2.2.trans hc.2.le⟩)
        (cap.tube_domain ⟨mem_univ _,hs⟩) hzeq
      have hh : z.2 = s := congrArg Prod.snd heq
      exact hh ▸ (show z.2 ≤ c from hz.2.2)
  · intro hsc
    exact Or.inr ⟨(q,s),⟨mem_univ _,hs.1,hsc⟩,rfl⟩

theorem LocalCap.nonempty_capCore_truncated_core
    (cap : LocalCap S D eps x t U) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore
      (cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c))) := by
  by_cases hc0 : c = 0
  · have hsub : cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c) ⊆ cap.core.carrier := by
      rintro y ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩
      have ha0 : a = 0 := by rw [hc0] at ha; exact le_antisymm ha.2 ha.1
      exact (cap.tube_map_mem_core_iff (by rw [ha0]; exact ⟨le_rfl, zero_le_one⟩)).mpr ha0
    simpa only [union_eq_self_of_subset_right hsub] using ⟨cap.coreModel⟩
  have hcpos : 0 < c := lt_of_le_of_ne hc.1 (Ne.symm hc0)
  let A : ℝ ≃ₘ[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ c hc0).toContinuousLinearEquiv.toDiffeomorph
  let T := ((Diffeomorph.refl DifferentialGeometry.Geometry.Neck.SphereModel (Sphere 2) ∞).prodCongr A).toPartialDiffeomorph.trans cap.tubeMap
  have hT (q : Sphere 2) (a : ℝ) : T (q, a) = cap.tubeMap (q, c * a) := rfl
  have hsource : univ ×ˢ Icc (0 : ℝ) 1 ⊆ T.source := by
    intro z hz
    refine ⟨mem_univ _, cap.tube_domain ?_⟩
    exact ⟨mem_univ _, mul_nonneg hc.1 hz.2.1,
      (mul_le_mul_of_nonneg_left hz.2.2 hc.1).trans (by simpa using hc.2)⟩
  have hfront : frontier cap.core.carrier = range (fun q : Sphere 2 => T (q, 0)) := by
    rw [← cap.inner_boundary]
    ext y
    constructor
    · rintro ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩
      have ha0 : a = 0 := ha
      exact ⟨q, by simp only [hT, mul_zero, ha0]⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q, 0), ⟨mem_univ _, rfl⟩, by simp only [hT, mul_zero]⟩
  have hside (q : Sphere 2) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hm : T (q, a) ∈ cap.core.carrier) : a = 0 := by
    rw [hT] at hm
    have hca : c * a ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hc.1 ha.1,
        (mul_le_mul_of_nonneg_left ha.2 hc.1).trans (by simpa using hc.2)⟩
    exact (mul_eq_zero.mp ((cap.tube_map_mem_core_iff hca).mp hm)).resolve_left hc0
  have himage : T '' (univ ×ˢ Icc (0 : ℝ) 1) =
      cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c) := by
    ext y
    constructor
    · rintro ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩
      exact ⟨(q, c * a), ⟨mem_univ _, mul_nonneg hc.1 ha.1,
        by simpa using mul_le_mul_of_nonneg_left ha.2 hc.1⟩, rfl⟩
    · rintro ⟨⟨q, a⟩, ⟨_, ha⟩, rfl⟩
      refine ⟨(q, a / c), ⟨mem_univ _, div_nonneg ha.1 hc.1,
        (div_le_one hcpos).mpr ha.2⟩, ?_⟩
      rw [hT, mul_div_cancel₀ _ hc0]
  simpa only [himage] using DifferentialGeometry.Topology.ThreeManifold.CapCore.nonempty_union_cylinder cap.coreModel T hsource hfront hside

private theorem localCap_truncated_core_subset_interior
    (cap : LocalCap S D eps x t U) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    cap.core.carrier ⊆ interior
      (cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c)) := by
  let V := cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c)
  intro y hy
  by_cases hyint : y ∈ interior cap.core.carrier
  · exact interior_mono subset_union_left hyint
  · have hbaseNeighborhood : y ∈ interior U := cap.core_inside hy
    have hVnear : V ∈ 𝓝 y := by
      have hremove : y ∉ cap.tubeMap '' (univ ×ˢ Icc (c/2) 1) := by
        rintro ⟨q,hq,hqy⟩
        have hqcore : cap.tubeMap q ∈ cap.core.carrier := hqy.symm ▸ hy
        have heq := (cap.tube_map_mem_core_iff ⟨hq.2.1.trans' (half_pos hc.1).le,hq.2.2⟩).mp hqcore
        exact (ne_of_gt ((half_pos hc.1).trans_le hq.2.1)) heq
      have hclosed : IsClosed (cap.tubeMap '' (univ ×ˢ Icc (c/2) 1)) :=
        ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn
          (cap.tubeMap.contMDiffOn_toFun.continuousOn.mono (fun q hq =>
            cap.tube_domain ⟨hq.1,(half_pos hc.1).le.trans hq.2.1,hq.2.2⟩))).isClosed
      apply Filter.mem_of_superset ((isOpen_interior.inter hclosed.isOpen_compl).mem_nhds ⟨hbaseNeighborhood,hremove⟩)
      intro q hq
      rcases cap.union_eq.le (interior_subset hq.1) with hqcore | hqtube
      · exact Or.inl hqcore
      · obtain ⟨z,hz,rfl⟩ := cap.tube_eq.symm ▸ hqtube
        have hzhalf : z.2 < c/2 := by
          by_contra hn
          exact hq.2 ⟨z,⟨hz.1,le_of_not_gt hn,hz.2.2⟩,rfl⟩
        exact Or.inr ⟨z,⟨hz.1,hz.2.1,(hzhalf.trans (half_lt_self hc.1)).le⟩,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr hVnear

private theorem localCap_truncated_core_frontier
    (cap : LocalCap S D eps x t U) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hVc : IsCompact
      (cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c)))
    (hcoreInt : cap.core.carrier ⊆ interior
      (cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c))) :
    frontier (cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c)) =
      range (fun q : Sphere 2 => cap.tubeMap (q,c)) := by
  let V := cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c)
  have hsrc : (univ ×ˢ Icc (0 : ℝ) c : Set Geometry.Neck.Cylinder) ⊆ cap.tubeMap.source :=
    fun z hz => cap.tube_domain ⟨hz.1,hz.2.1,hz.2.2.trans hc.2.le⟩
  apply Subset.antisymm
  · intro y hy
    have hyV := hVc.isClosed.frontier_subset hy
    rcases hyV with hycore | ⟨z,hz,rfl⟩
    · exact False.elim (hy.2 (hcoreInt hycore))
    · by_cases heq : z.2 = c
      · exact ⟨z.1,by rw [← heq]⟩
      have hzlt : z.2 < c := lt_of_le_of_ne hz.2.2 heq
      by_cases hz0 : z.2 = 0
      · have hzcore := (cap.tube_map_mem_core_iff (z := z.1) ⟨hz.2.1,hz.2.2.trans hc.2.le⟩).mpr hz0
        exact False.elim (hy.2 (hcoreInt hzcore))
      have hzpos : 0 < z.2 := lt_of_le_of_ne hz.2.1 (Ne.symm hz0)
      have hopen : IsOpen (cap.tubeMap '' (univ ×ˢ Ioo (0 : ℝ) c)) :=
        cap.tubeMap.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_univ.prod isOpen_Ioo)
          (fun q hq => hsrc ⟨hq.1,hq.2.1.le,hq.2.2.le⟩)
      have hsub : cap.tubeMap '' (univ ×ˢ Ioo (0 : ℝ) c) ⊆ V :=
        fun q hq => Or.inr (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hq)
      exact False.elim (hy.2 (hopen.subset_interior_iff.mpr hsub ⟨z,⟨hz.1,hzpos,hzlt⟩,rfl⟩))
  · rintro y ⟨q,rfl⟩
    have hpoint : cap.tubeMap (q,c) ∈ V := Or.inr ⟨(q,c),⟨mem_univ _,hc.1.le,le_rfl⟩,rfl⟩
    refine ⟨subset_closure hpoint,?_⟩
    intro hInt
    have htend : ContinuousAt (fun s : ℝ => cap.tubeMap (q,s)) c :=
      (cap.tubeMap.contMDiffOn_toFun.continuousOn.continuousAt
        (cap.tubeMap.open_source.mem_nhds (hsrc ⟨mem_univ _,hc.1.le,le_rfl⟩))).comp
        (continuous_const.continuousAt.prodMk continuous_id.continuousAt)
    have hmem := htend.preimage_mem_nhds (isOpen_interior.mem_nhds hInt)
    have hR : Ioo c 1 ∈ 𝓝[>] c := Ioo_mem_nhdsGT hc.2
    have hsmall : ∀ᶠ s in 𝓝[>] c, cap.tubeMap (q,s) ∈ interior V := Filter.mem_of_superset
      (nhdsWithin_le_nhds hmem) (fun _ h => h)
    obtain ⟨s,hs,hsv⟩ := ((show ∀ᶠ s in 𝓝[>] c, s ∈ Ioo c 1 from hR).and hsmall).exists
    have hsc := (cap.mem_truncated_core_on_tube hc q ⟨hc.1.le.trans hs.1.le,hs.2.le⟩).mp (interior_subset hsv)
    exact (not_lt_of_ge hsc) hs.1

theorem LocalCap.exists_truncated_compactDomain
    (cap : LocalCap S D eps x t U) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ K : Geometry.Neck.CompactDomain M,
      K.carrier = cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c) ∧
      x ∈ interior K.carrier ∧ K.carrier ⊆ U ∧
      frontier K.carrier = range (fun q : Sphere 2 => cap.tubeMap (q,c)) := by
  have hcpos : 0 < c := hc.1
  have hc1 : c < 1 := hc.2
  let V := cap.core.carrier ∪ cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) c)
  have hsrc : (univ ×ˢ Icc (0 : ℝ) c : Set Geometry.Neck.Cylinder) ⊆ cap.tubeMap.source :=
    fun z hz => cap.tube_domain ⟨hz.1,hz.2.1,hz.2.2.trans hc.2.le⟩
  obtain ⟨T,hT⟩ := exists_compactDomain_of_cylinder_slab cap.tubeMap hc.1 hsrc
  have hVc : IsCompact V := cap.core.compact.union (hT ▸ T.compact)
  have hVU : V ⊆ U := by
    rintro y (hy | ⟨z,hz,rfl⟩)
    · exact cap.union_eq.ge (Or.inl hy)
    · exact cap.union_eq.ge (Or.inr (cap.tube_eq ▸
        ⟨z,⟨hz.1,hz.2.1,hz.2.2.trans hc.2.le⟩,rfl⟩))
  have hcoreInt : cap.core.carrier ⊆ interior V :=
    localCap_truncated_core_subset_interior cap hc
  have hfront : frontier V = range (fun q : Sphere 2 => cap.tubeMap (q,c)) :=
    localCap_truncated_core_frontier cap hc hVc hcoreInt
  have hmeet : (cap.core.carrier ∩ T.carrier).Nonempty := by
    let q := DifferentialGeometry.Topology.sphereTwoNorth
    have hm : cap.tubeMap (q,0) ∈ cap.core.carrier := (cap.tube_map_mem_core_iff ⟨le_rfl,zero_le_one⟩).mpr rfl
    exact ⟨_,hm,hT.symm ▸ ⟨(q,0),⟨mem_univ _,le_rfl,hc.1.le⟩,rfl⟩⟩
  refine ⟨{ carrier := V
            compact := hVc
            connected := by change IsConnected (cap.core.carrier ∪ _); rw [← hT]; exact cap.core.connected.union hmeet T.connected
            regular_closed := ?_
            boundary_chart := ?_ },rfl,interior_mono subset_union_left cap.center_inside,hVU,hfront⟩
  · apply Subset.antisymm (closure_minimal interior_subset hVc.isClosed)
    rintro y (hy | hy)
    · exact (closure_mono (interior_mono subset_union_left)) (cap.core.regular_closed.symm ▸ hy)
    · have hsub : T.carrier ⊆ V := fun y hy => Or.inr (hT ▸ hy)
      exact closure_mono (interior_mono hsub) (T.regular_closed.symm ▸ (hT.symm ▸ hy))
  · intro y hy
    obtain ⟨q,rfl⟩ := hfront ▸ hy
    obtain ⟨F,hF,hzero,hside⟩ := DifferentialGeometry.Topology.Manifold.exists_cylinder_slab_upper_boundary_chart cap.tubeMap hc.1 hsrc q
    have hnot : cap.tubeMap (q,c) ∉ cap.core.carrier := by
      rw [cap.tube_map_mem_core_iff ⟨hc.1.le,hc.2.le⟩]
      exact hc.1.ne'
    let F' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict F cap.core.carrierᶜ cap.core.compact.isClosed.isOpen_compl
    refine ⟨F',⟨hF,hnot⟩,hzero,?_⟩
    intro z hz
    change z ∈ V ↔ F z 0 ≤ 0
    constructor
    · rintro (hzcore | hzslab)
      · exact (hz.2 hzcore).elim
      · exact (hside z hz.1).mp hzslab
    · intro hh
      exact Or.inr ((hside z hz.1).mpr hh)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

open DifferentialGeometry.Geometry.Neck (SpatialNeck.slice_isSmoothEmbedding SpatialNeck.exists_slice_collar)

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {epsc t : ℝ} {x : M} {U : Set M}

set_option backward.isDefEq.respectTransparency false in
theorem LocalCap.exists_midpoint_spherical_barrier
    (cap : LocalCap S D epsc x t U)
    {g : SmoothRiemannianMetric ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}
    (nk : Geometry.Neck.SpatialNeck g eps p) (heps : eps < 1 / 8646)
    (hmap : ∀ z : Geometry.Neck.Cylinder, cap.tubeMap z = nk.map z)
    (A C2 : ℝ) (hA : 0 < A)
    (hscalar : ∀ y ∈ U, 4*A ≤ metricScalarAt g y ∧ metricScalarAt g y ≤ 4*C2^2*A) :
    ∃ K : Geometry.Neck.CompactDomain M,
      K.carrier = cap.core.carrier ∪ nk.map '' (univ ×ˢ Icc (0 : ℝ) (1/2)) ∧
      x ∈ interior K.carrier ∧ K.carrier ⊆ U ∧
      frontier K.carrier = range (fun y : Sphere 2 => nk.map (y,1/2)) ∧
      IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.SphereModel ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun y : Sphere 2 => nk.map (y,1/2)) ∧
      (∀ y ∈ K.carrier, 2*A < metricScalarAt g y ∧ metricScalarAt g y ≤ 8*C2^2*A) ∧
      (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
        2*A < metricScalarAt g (nk.map z) ∧ metricScalarAt g (nk.map z) ≤ 8*C2^2*A) ∧
      nk.cylindricalChart.metricCloseOn g eps
        {z : nk.cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
      (∀ y z, z ∈ Icc (-101 : ℝ) 101 → (y,z) ∈ nk.cylindricalChart.domain) ∧
      ∃ c : SmoothTwoSidedCollar DifferentialGeometry.Geometry.Neck.SphereModel ThreeManifold.CapCore.ThreeSpaceModel (fun y : Sphere 2 => nk.map (y,1/2)),
        c.radius < 1/4 ∧ ∀ q : Sphere 2 × symmetricOpenInterval c.radius,
          c.toFun q = nk.map (q.1,1/2+(q.2 : ℝ)) ∧
            (c.toFun q ∈ K.carrier ↔ (q.2 : ℝ) ≤ 0) := by
  have hfun : (cap.tubeMap : Geometry.Neck.Cylinder → M) = nk.map := funext hmap
  have hlen : (101 : ℝ) < eps⁻¹ := (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith)
  obtain ⟨K,hK,hx,hKU,hfront⟩ := cap.exists_truncated_compactDomain (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1)
  have hpU : p ∈ U := by
    have htube : cap.tubeMap (nk.center,0) ∈ cap.tube := cap.tube_eq ▸
      ⟨(nk.center,0),⟨mem_univ _,by norm_num⟩,rfl⟩
    rw [hmap,nk.center_eq] at htube
    exact cap.union_eq.ge (Or.inr htube)
  have hQ := hscalar p hpU
  have hwide : ∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Geometry.Neck.Cylinder),
      2*A < metricScalarAt g (nk.map z) ∧ metricScalarAt g (nk.map z) ≤ 8*C2^2*A := by
    intro z hz
    have hs := nk.scalar_bounds_on_image_window ⟨z,⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩,rfl⟩
    have hl : metricScalarAt g p/2 < (1-4323*eps)*metricScalarAt g p := by nlinarith [nk.Q_pos]
    have hu : (1+4323*eps)*metricScalarAt g p ≤ 2*metricScalarAt g p := by nlinarith [nk.Q_pos]
    constructor
    · exact (by linarith [hQ.1] : 2*A ≤ metricScalarAt g p/2).trans_lt (hl.trans_le hs.1)
    · nlinarith [hs.2,hQ.2]
  have hmid : (1/2 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ := by constructor <;> linarith
  have hm : ∀ y : Sphere 2, (y,(1/2 : ℝ)) ∈ nk.cylindricalChart.domain := fun y => ⟨mem_univ _,hmid⟩
  obtain ⟨c,hc,_,hcoord⟩ := exists_smoothTwoSidedCollar_of_product_chart_graph
    nk.cylindricalChart.domain nk.cylindricalChart.target nk.cylindricalChart.chart
    (fun _ => (1/2 : ℝ)) contMDiff_const hm (by norm_num : (0 : ℝ)<1/4)
  refine ⟨K,by simpa only [hfun] using hK,hx,hKU,by simpa only [hmap] using hfront,
    SpatialNeck.slice_isSmoothEmbedding nk hmid,?_,hwide,?_,?_,c,hc,?_⟩
  · intro y hy
    have h := hscalar y (hKU hy)
    have hn := mul_nonneg (sq_nonneg C2) hA.le
    constructor <;> nlinarith
  · intro z _ j hj
    exact nk.cylindricalChart_metricCloseOn z (mem_univ _) j hj
  · intro y z hz
    exact ⟨mem_univ _,by linarith [hz.1],by linarith [hz.2]⟩
  · intro q
    have heq : c.toFun q = nk.map (q.1,1/2+(q.2 : ℝ)) := (hcoord q).choose_spec
    refine ⟨heq,?_⟩
    rw [heq,hK]
    have hpoint := hmap (q.1,1/2+(q.2 : ℝ))
    rw [← hpoint]
    have hs : 1/2+(q.2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [q.2.property.1,q.2.property.2]
    rw [cap.mem_truncated_core_on_tube (by norm_num : (1/2 : ℝ) ∈ Ioo 0 1) q.1 hs]
    constructor <;> intro h <;> linarith

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

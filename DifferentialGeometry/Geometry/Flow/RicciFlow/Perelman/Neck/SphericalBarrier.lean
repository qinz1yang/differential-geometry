module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Topology.Manifold.SliceEmbedding
public import DifferentialGeometry.Topology.Manifold.SignedGraphCollar
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckCapCompactDomains
import all DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
public import DifferentialGeometry.Geometry.Neck.CompactDomain

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck (exists_compactDomain_of_cylinder_slab)

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M}

private theorem SpatialNeck.slice_isSmoothEmbedding (nk : SpatialNeck g eps p)
    {t : ℝ} (ht : t ∈ Ioo (-eps⁻¹) eps⁻¹) :
    IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ (fun y : Sphere 2 => nk.map (y,t)) := by
  have h := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isSmoothEmbedding_slice
    (I := SphereModel) (J := ThreeSpaceModel) (B := Sphere 2) (M := M) nk.map t
    (fun y => nk.domain ⟨mem_univ y, ht.1, ht.2⟩)
  exact (fun (_ : T2Space M) => h) inferInstance

omit [T2Space M] in
private theorem SpatialNeck.exists_slice_collar (nk : SpatialNeck g eps p)
    {t : ℝ} (ht : t ∈ Ioo (-eps⁻¹) eps⁻¹) :
    ∃ c : SmoothTwoSidedCollar SphereModel ThreeSpaceModel (fun y : Sphere 2 => nk.map (y,t)),
      c.radius < 1 ∧ ∀ q : Sphere 2 × symmetricOpenInterval c.radius,
        c.toFun q = nk.map (q.1,t+(q.2 : ℝ)) := by
  obtain ⟨c, hc, -, hcoord⟩ :=
    exists_smoothTwoSidedCollar_of_signed_partialDiffeomorph_graph nk.map
      (fun _ => t) contMDiff_const
      (fun y => nk.domain ⟨mem_univ y, ht.1, ht.2⟩) 1 (Or.inl rfl)
      (by norm_num : (0 : ℝ) < 1)
  exact ⟨c, hc, fun q => by simpa only [one_mul] using hcoord q⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_short_spherical_barrier
    (nk : SpatialNeck g eps p) (heps : eps < 1 / 8646)
    (A C2 : ℝ) (hA : 0 < A) (hC2 : 1 ≤ C2) (hscale : metricScalarAt g p = 4 * C2 * A) :
    ∃ K : CompactDomain M,
      K.carrier = nk.map '' (univ ×ˢ Icc (-3 : ℝ) 3) ∧ p ∈ interior K.carrier ∧
      frontier K.carrier = range (fun y : Sphere 2 => nk.map (y,-3)) ∪
        range (fun y : Sphere 2 => nk.map (y,3)) ∧
      Disjoint (range (fun y : Sphere 2 => nk.map (y,-3)))
        (range (fun y : Sphere 2 => nk.map (y,3))) ∧
      (∀ t ∈ ({-3,3} : Set ℝ), IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ (fun y : Sphere 2 => nk.map (y,t))) ∧
      (∀ y ∈ K.carrier, 2*A < metricScalarAt g y ∧ metricScalarAt g y ≤ 8*C2^2*A) ∧
      (∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Cylinder),
        2*A < metricScalarAt g (nk.map z) ∧ metricScalarAt g (nk.map z) ≤ 8*C2^2*A) ∧
      nk.cylindricalChart.metricCloseOn g eps
        {z : nk.cylindricalChart.domain | z.val.2 ∈ Icc (-101 : ℝ) 101} ∧
      (∀ y t, t ∈ Icc (-101 : ℝ) 101 → (y,t) ∈ nk.cylindricalChart.domain) ∧
      ∃ (cneg : SmoothTwoSidedCollar SphereModel ThreeSpaceModel (fun y : Sphere 2 => nk.map (y,-3)))
        (cpos : SmoothTwoSidedCollar SphereModel ThreeSpaceModel (fun y : Sphere 2 => nk.map (y,3))),
        cneg.radius < 1 ∧ cpos.radius < 1 ∧
        (∀ q : Sphere 2 × symmetricOpenInterval cneg.radius,
          cneg.toFun q = nk.map (q.1,-3-(q.2 : ℝ)) ∧ (cneg.toFun q ∈ K.carrier ↔ (q.2 : ℝ) ≤ 0)) ∧
        (∀ q : Sphere 2 × symmetricOpenInterval cpos.radius,
          cpos.toFun q = nk.map (q.1,3+(q.2 : ℝ)) ∧ (cpos.toFun q ∈ K.carrier ↔ (q.2 : ℝ) ≤ 0)) := by
  have hlen : (101 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (heps.trans (by norm_num))
  have h3 : (3 : ℝ) < eps⁻¹ := (by norm_num : (3 : ℝ) < 101).trans hlen
  have hsrc : (univ ×ˢ Icc (-3 : ℝ) 3 : Set Cylinder) ⊆ nk.map.source := by
    intro z hz
    exact nk.domain ⟨hz.1,(neg_lt_neg h3).trans_le hz.2.1,hz.2.2.trans_lt h3⟩
  obtain ⟨K,hK⟩ := exists_compactDomain_of_cylinder_slab nk.map (by norm_num : (-3 : ℝ)<3) hsrc
  have hband : ∀ z ∈ (univ ×ˢ Icc (-101 : ℝ) 101 : Set Cylinder),
      2*A < metricScalarAt (I := ThreeSpaceModel) g (nk.map z) ∧
        metricScalarAt (I := ThreeSpaceModel) g (nk.map z) ≤ 8*C2^2*A := by
    intro z hz
    have hs := nk.scalar_bounds_on_image_window
      ⟨z,⟨hz.1,by linarith only [hlen,hz.2.1],by linarith only [hlen,hz.2.2]⟩,rfl⟩
    rw [hscale] at hs
    have hp : 0 < 4*C2*A := by positivity
    have hl : 2*C2*A < (1-4323*eps)*(4*C2*A) := by
      calc
        2*C2*A = (1/2 : ℝ)*(4*C2*A) := by ring
        _ < (1-4323*eps)*(4*C2*A) :=
          mul_lt_mul_of_pos_right (by linarith only [heps]) hp
    have h2A : 2*A ≤ 2*C2*A := by
      calc
        2*A = 1*(2*A) := by ring
        _ ≤ C2*(2*A) := mul_le_mul_of_nonneg_right hC2 (by positivity)
        _ = 2*C2*A := by ring
    have hu : (1+4323*eps)*(4*C2*A) ≤ 8*C2^2*A := by
      calc
        (1+4323*eps)*(4*C2*A) ≤ (2*C2)*(4*C2*A) :=
          mul_le_mul_of_nonneg_right (by linarith only [heps,hC2]) hp.le
        _ = 8*C2^2*A := by ring
    exact ⟨h2A.trans_lt (hl.trans_le hs.1),hs.2.trans hu⟩
  have hminus : (-3 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨neg_lt_neg h3,(by norm_num : (-3 : ℝ) < 3).trans h3⟩
  have hplus : (3 : ℝ) ∈ Ioo (-eps⁻¹) eps⁻¹ :=
    ⟨(neg_lt_neg h3).trans (by norm_num : (-3 : ℝ) < 3),h3⟩
  obtain ⟨cm,hcm,hcmmap⟩ := (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.SpatialNeck.exists_slice_collar nk) hminus
  obtain ⟨cp,hcp,hcpmap⟩ := (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.SpatialNeck.exists_slice_collar nk) hplus
  refine ⟨K,hK,?_,?_,?_,?_,?_,hband,?_,?_,cm.reverse,cp,hcm,hcp,?_,?_⟩
  · rw [hK]
    have hopen := (DifferentialGeometry.Geometry.Neck.SpatialNeck.isOpen_image_openSlab nk) hminus.1.le hplus.2.le
    apply hopen.subset_interior_iff.mpr (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self))
    exact ⟨(nk.center,0),⟨mem_univ _,by norm_num⟩,nk.center_eq⟩
  · rw [hK,(DifferentialGeometry.Geometry.Neck.SpatialNeck.frontier_image_slab nk) hminus.1 hplus.2 (by norm_num)]
    ext y
    constructor
    · rintro ⟨⟨z,t⟩,⟨_,ht⟩,rfl⟩
      rcases ht with rfl | rfl
      · exact Or.inl ⟨z,rfl⟩
      · exact Or.inr ⟨z,rfl⟩
    · rintro (⟨z,rfl⟩ | ⟨z,rfl⟩)
      · exact ⟨(z,-3),⟨mem_univ _,Or.inl rfl⟩,rfl⟩
      · exact ⟨(z,3),⟨mem_univ _,Or.inr rfl⟩,rfl⟩
  · rw [disjoint_left]
    rintro y ⟨z,rfl⟩ ⟨w,hw⟩
    have hh := congrArg Prod.snd (nk.map.injOn (nk.domain ⟨mem_univ _,hplus⟩) (nk.domain ⟨mem_univ _,hminus⟩) hw)
    norm_num at hh
  · intro t ht
    rcases ht with rfl | rfl
    · exact (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.SpatialNeck.slice_isSmoothEmbedding nk) hminus
    · exact (DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn.SpatialNeck.slice_isSmoothEmbedding nk) hplus
  · rw [hK]
    rintro y ⟨z,hz,rfl⟩
    exact hband z ⟨hz.1,by constructor <;> linarith only [hz.2.1,hz.2.2]⟩
  · intro z _ j hj
    exact nk.cylindricalChart_metricCloseOn z (mem_univ _) j hj
  · intro y t ht
    exact ⟨mem_univ _,(neg_lt_neg hlen).trans_le ht.1,ht.2.trans_lt hlen⟩
  · intro q
    have hqrange : -cm.radius < (q.2 : ℝ) ∧ (q.2 : ℝ) < cm.radius := q.2.property
    have hm := hcmmap (q.1,⟨-(q.2 : ℝ),by constructor <;> linarith only [hqrange.1,hqrange.2]⟩)
    change cm.toFun (q.1,⟨-(q.2 : ℝ),_⟩) = _ ∧ _
    constructor
    · simpa only [sub_eq_add_neg] using hm
    · change cm.toFun (q.1,⟨-(q.2 : ℝ),_⟩) ∈ K.carrier ↔ (q.2 : ℝ) ≤ 0
      rw [hm,hK]
      constructor
      · rintro ⟨z,hz,hzq⟩
        have hqsrc : (q.1,-3+ -(q.2 : ℝ)) ∈ nk.map.source := nk.domain
          ⟨mem_univ _,by linarith only [hlen,hcm,hqrange.1,hqrange.2],
            by linarith only [hlen,hcm,hqrange.1,hqrange.2]⟩
        have hh := congrArg Prod.snd (nk.map.injOn (hsrc hz) hqsrc hzq)
        linarith only [hh,hz.2.1]
      · intro hq
        exact ⟨(q.1,-3+ -(q.2 : ℝ)),⟨mem_univ _,
          by constructor <;> linarith only [hq,hcm,hqrange.1,hqrange.2]⟩,rfl⟩
  · intro q
    refine ⟨hcpmap q,?_⟩
    rw [hcpmap q,hK]
    constructor
    · rintro ⟨z,hz,hzq⟩
      have hqsrc : (q.1,3+(q.2 : ℝ)) ∈ nk.map.source := nk.domain
        ⟨mem_univ _,by linarith only [hlen,hcp,q.2.property.1,q.2.property.2],
          by linarith only [hlen,hcp,q.2.property.1,q.2.property.2]⟩
      have hh := congrArg Prod.snd (nk.map.injOn (hsrc hz) hqsrc hzq)
      linarith only [hh,hz.2.2]
    · intro hq
      exact ⟨(q.1,3+(q.2 : ℝ)),⟨mem_univ _,
        by constructor <;> linarith only [hq,hcp,q.2.property.1,q.2.property.2]⟩,rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

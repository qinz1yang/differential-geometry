module

public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Neck.CompactCapGrowth
public import DifferentialGeometry.Geometry.Neck.QuarterBandPacking
public import DifferentialGeometry.Geometry.Neck.SpatialCapConnectedInterior
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Neck.SpatialFixedRecentering
public import DifferentialGeometry.Geometry.Neck.SpatialFrontierOrientation
public import DifferentialGeometry.Geometry.Neck.SpatialRegionBall
public import DifferentialGeometry.Topology.Connected.Frontier
public import DifferentialGeometry.Topology.GraphBand
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.BallSource
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreAbsorption
public import DifferentialGeometry.Topology.ThreeManifold.ProjectiveCapSphereFilling
public import DifferentialGeometry.Topology.ThreeManifold.SphereInsideBall
public import DifferentialGeometry.Topology.ThreeManifold.CapFrontier

@[expose] public section

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ}
  {p y : M} {alpha a : ℝ} {W : Set M}

private theorem SpatialNeck.image_slab_subset_of_ball_subset
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 8646)
    (q : Sphere 2) {level : ℝ} (hlevel : |level| ≤ 4) (hy : nk.map (q, level) = y)
    {V : Set M}
    (hball : riemannianBallOf g y (1000 / Real.sqrt (metricScalarAt g y)) ⊆ V) :
    nk.map '' (univ ×ˢ Icc (-4 : ℝ) 4) ⊆ V := by
  have hlen : (4 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
  have hscalar := nk.abs_scalar_ratio_sub_one_le
    (show (q, level) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ from
      ⟨mem_univ _, by constructor <;>
        linarith [(abs_le.mp hlevel).1, (abs_le.mp hlevel).2]⟩)
  rw [hy] at hscalar
  have hypos : 0 < metricScalarAt g y := by
    have hratio : 0 < metricScalarAt g y / metricScalarAt g p := by
      linarith [(abs_le.mp hscalar).1]
    exact (div_pos_iff.mp hratio).elim (fun h => h.1) (fun h => (nk.Q_pos.not_gt h.2).elim)
  have hQ : metricScalarAt g y ≤ 2 * metricScalarAt g p := by
    have hratio : metricScalarAt g y / metricScalarAt g p ≤ 2 := by
      linarith [(abs_le.mp hscalar).2]
    exact (div_le_iff₀ nk.Q_pos).mp hratio
  have hroot : Real.sqrt (metricScalarAt g y) ≤ 2 * Real.sqrt (metricScalarAt g p) := by
    nlinarith [Real.sq_sqrt hypos.le, Real.sq_sqrt nk.Q_pos.le,
      Real.sqrt_nonneg (metricScalarAt g y), Real.sqrt_nonneg (metricScalarAt g p)]
  have hepsroot : Real.sqrt (1 + eps) ≤ 2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 + eps by linarith [nk.eps_pos]),
      Real.sqrt_nonneg (1 + eps)]
  let R := 20 * Real.sqrt (1 + eps) / Real.sqrt (metricScalarAt g p)
  have hRlt : R < 1000 / Real.sqrt (metricScalarAt g y) := by
    apply (div_lt_div_iff₀ (Real.sqrt_pos.mpr nk.Q_pos) (Real.sqrt_pos.mpr hypos)).mpr
    have hp := Real.sqrt_pos.mpr nk.Q_pos
    have hq := Real.sqrt_pos.mpr hypos
    have hprod := mul_le_mul hepsroot hroot (by positivity : 0 ≤ Real.sqrt (metricScalarAt g y))
      (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hybound := nk.image_slab_subset_closedBall (by norm_num : (0 : ℝ) ≤ 4) hlen
    ⟨(q, level), ⟨mem_univ _, abs_le.mp hlevel⟩, hy⟩
  rintro z ⟨w, hw, rfl⟩
  apply hball
  have hwbound := nk.image_slab_subset_closedBall (by norm_num : (0 : ℝ) ≤ 4) hlen
    ⟨w, hw, rfl⟩
  change riemannianEDistOf g p y ≤ _ at hybound
  change riemannianEDistOf g p (nk.map w) ≤ _ at hwbound
  have hyp : riemannianEDistOf g y p ≤
      ENNReal.ofReal ((4 + 6) * Real.sqrt (1 + eps) /
        Real.sqrt (metricScalarAt g p)) := by
    rw [riemannianEDistOf_comm]
    exact hybound
  have hdist := (riemannianEDistOf_triangle g y p (nk.map w)).trans
    (add_le_add hyp hwbound)
  have hsum : ENNReal.ofReal ((4 + 6) * Real.sqrt (1 + eps) /
      Real.sqrt (metricScalarAt g p)) +
      ENNReal.ofReal ((4 + 6) * Real.sqrt (1 + eps) /
      Real.sqrt (metricScalarAt g p)) = ENNReal.ofReal R := by
    have hn : 0 ≤ (4 + 6) * Real.sqrt (1 + eps) /
        Real.sqrt (metricScalarAt g p) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_add hn hn]
    congr 1
    dsimp only [R]
    ring
  exact (hdist.trans_eq hsum).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) (Real.sqrt_pos.mpr hypos))).mpr hRlt)


private theorem SpatialNeck.exists_outward_at_coordinate_of_tolerance
    (nk : SpatialNeck g eps p) (hsmall : alpha < 1 / 11)
    (hreserve : 13000 * eps ≤ alpha) (u : Sphere 2) (ha : |a| ≤ 4)
    {W S : Set M} (hregular : closure (interior W) = W) (hS : IsClosed S)
    (hfront : frontier W = range (fun q => nk.map (q, a)) ∪ S)
    (hdisjoint : Disjoint (range (fun q => nk.map (q, a))) S) :
    ∃ out : SpatialNeck g alpha (nk.map (u, a)), out.center = u ∧
      (∀ q, out.map (q, 0) = nk.map (q, a)) ∧
      ((∀ q t, out.map (q, t) = nk.map (q, a + t)) ∨
        (∀ q t, out.map (q, t) = nk.map (q, a - t))) ∧
      ∃ r > 0, ∀ t, 0 < t → t < r → out.map (out.center, t) ∉ W := by
  obtain ⟨seed, hcenter, hmap⟩ := DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_at_coordinate nk hsmall hreserve u ha
  have htranslate := DifferentialGeometry.Geometry.Neck.SpatialNeck.translated_map_apply nk u seed hmap
  have hzero (q : Sphere 2) : seed.map (q, 0) = nk.map (q, a) := by
    simpa only [add_zero] using DifferentialGeometry.Geometry.Neck.SpatialNeck.translated_map_apply nk u seed hmap q 0
  have hrange : range (fun q => seed.map (q, 0)) = range (fun q => nk.map (q, a)) :=
    congrArg range (funext hzero)
  have hfront' : frontier W = range (fun q => seed.map (q, 0)) ∪ S := by
    rw [hrange]
    exact hfront
  have hdisjoint' : Disjoint (range (fun q => seed.map (q, 0))) S := by
    rw [hrange]
    exact hdisjoint
  obtain ⟨out, _, horient, _, _, _, _, hout⟩ :=
    seed.exists_outward_graph_orientation (fun _ => 0) contMDiff_const
      (fun _ => by norm_num) rfl hregular hS hfront' hdisjoint'
  refine ⟨out, ?_, ?_, ?_, hout⟩
  · rcases horient with rfl | rfl
    · exact hcenter
    · exact hcenter
  · intro q
    rcases horient with rfl | rfl
    · exact hzero q
    · simpa only [SpatialNeck.axialReflection_apply, neg_zero] using hzero q
  · rcases horient with rfl | rfl
    · exact Or.inl htranslate
    · right
      intro q t
      rw [SpatialNeck.axialReflection_apply, htranslate]
      rfl

private theorem SpatialNeck.exists_outward_at_coordinate_mul
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 156000)
    (u : Sphere 2) (ha : |a| ≤ 4)
    {W S : Set M} (hregular : closure (interior W) = W) (hS : IsClosed S)
    (hfront : frontier W = range (fun q => nk.map (q, a)) ∪ S)
    (hdisjoint : Disjoint (range (fun q => nk.map (q, a))) S) :
    ∃ out : SpatialNeck g (13000 * eps) (nk.map (u, a)), out.center = u ∧
      (∀ q, out.map (q, 0) = nk.map (q, a)) ∧
      ((∀ q t, out.map (q, t) = nk.map (q, a + t)) ∨
        (∀ q t, out.map (q, t) = nk.map (q, a - t))) ∧
      ∃ r > 0, ∀ t, 0 < t → t < r → out.map (out.center, t) ∉ W := by
  exact DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_outward_at_coordinate_of_tolerance nk (by linarith) le_rfl u ha
    hregular hS hfront hdisjoint


private theorem SpatialNeck.quarter_band_subset_ball_sdiff_of_outward_graph
    (nk : SpatialNeck g eps p) (heps : eps ≤ 1 / 8646)
    {V : Set M}
    (hball : riemannianBallOf g p (1000 / Real.sqrt (metricScalarAt g p)) ⊆ V)
    (f : Sphere 2 → ℝ) (hf : Continuous f) (hsmall : ∀ q, |f q| < 1 / 10)
    (hzero : f nk.center = 0) (hW : IsClosed W)
    (hfront : frontier W = range (fun q : Sphere 2 => nk.map (q, f q)))
    (hout : ∃ r > 0, ∀ a, 0 < a → a < r → nk.map (nk.center, a) ∉ W) :
    nk.map '' (univ ×ˢ Icc (1 / 8 : ℝ) (3 / 8)) ⊆ V \ W := by
  have hcap := (DifferentialGeometry.Geometry.Neck.SpatialNeck.image_slab_subset_of_ball_subset nk) heps nk.center
    (by norm_num) nk.center_eq hball
  have hlen : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ nk.eps_pos).mpr (by linarith only [nk.eps_small])
  let A := nk.map '' {z : Cylinder | f z.1 < z.2 ∧ z.2 < 1}
  have hsrc : {z : Cylinder | f z.1 < z.2 ∧ z.2 < 1} ⊆ nk.map.source := by
    intro z hz
    exact nk.domain ⟨mem_univ _, by linarith only [(abs_lt.mp (hsmall z.1)).1, hz.1, hlen], hz.2.trans hlen⟩
  have hfsrc (q : Sphere 2) : (q, f q) ∈ nk.map.source :=
    nk.domain ⟨mem_univ _, by constructor <;>
      linarith only [(abs_lt.mp (hsmall q)).1, (abs_lt.mp (hsmall q)).2, hlen]⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hconn : IsPreconnected A :=
    (DifferentialGeometry.Topology.isPreconnected_openGraphBand f (fun _ => 1) hf continuous_const
      (by intro q; linarith only [(abs_lt.mp (hsmall q)).2])).image nk.map
      (nk.map.contMDiffOn_toFun.continuousOn.mono hsrc)
  have havoid : Disjoint A (frontier Wᶜ) := by
    rw [frontier_compl, hfront, disjoint_left]
    rintro x ⟨z, hz, rfl⟩ ⟨q, hq⟩
    have he := nk.map.toPartialEquiv.injOn (hfsrc q) (hsrc hz) hq
    have hqz : q = z.1 := congrArg Prod.fst he
    have hheight := congrArg Prod.snd he
    change f q = z.2 at hheight
    rw [hqz] at hheight
    exact hz.1.ne hheight
  obtain ⟨r, hr, hrout⟩ := hout
  let b := min r 1 / 2
  have hb : 0 < b := half_pos (lt_min hr zero_lt_one)
  have hbr : b < r := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_left _ _)
  have hb1 : b < 1 := (half_lt_self (lt_min hr zero_lt_one)).trans_le (min_le_right _ _)
  have hAout : A ⊆ Wᶜ :=
    (DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
      hconn havoid ⟨nk.map (nk.center, b),
        ⟨(nk.center, b), ⟨by simpa only [hzero] using hb, hb1⟩, rfl⟩,
        hW.isOpen_compl.interior_eq.symm ▸ hrout b hb hbr⟩).trans interior_subset
  rintro x ⟨z, hz, rfl⟩
  refine ⟨hcap ⟨z, ⟨hz.1, by constructor <;>
    linarith only [hz.2.1, hz.2.2, hlen]⟩, rfl⟩, ?_⟩
  exact hAout ⟨z, ⟨by linarith only [(abs_lt.mp (hsmall z.1)).2, hz.2.1],
    by linarith only [hz.2.2]⟩, rfl⟩


private structure StaticStoppedCap (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) where
  region : Set M
  cap : DifferentialGeometry.Topology.ThreeManifold.CapCore region
  point : M
  neck : SpatialNeck g eps point
  level : ℝ
  bound : |level| ≤ 4
  frontier_eq : frontier region = range (fun q : Sphere 2 => neck.map (q, level))
  stopped : ¬ Nonempty (SpatialNeck g eps (neck.map (neck.center, level)))

private def StaticStoppedCap.center {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} (T : StaticStoppedCap g eps) : M :=
  T.neck.map (T.neck.center, T.level)

private theorem static_cap_frontier_nested_or_cover
    [PreconnectedSpace M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {W U : Set M}
    (old : DifferentialGeometry.Topology.ThreeManifold.CapCore W) {p : M}
    (nk : SpatialNeck g eps p) {level : ℝ} (hlevel : |level| ≤ 4)
    (hfront : frontier W = range (fun q : Sphere 2 => nk.map (q, level)))
    (hmake : ∃ K : Set M, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧ IsCompact K ∧
      closure (interior K) = K ∧ frontier K = range (fun q : Sphere 2 => nk.map (q, level)) ∧
      K ⊆ interior U) :
    W ⊆ interior U ∨
      ∃ K : Set M, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧ K ∩ W = frontier W ∧
        frontier K = frontier W ∧ W ∪ K = univ := by
  obtain ⟨K, hKcap, hKcompact, hKreg, hKfront, hKU⟩ := hmake
  have hW := old.closure_interior_carrier
  have hconn : IsPreconnected (interior W) :=
    (Geometry.Neck.isConnected_interior_of_compact_regular_neck_boundary nk hlevel
      old.isCompact_carrier hW hfront).isPreconnected
  let trans : Cylinder ≃ₜ Cylinder :=
    { toFun := fun z => (z.1, level + z.2)
      invFun := fun z => (z.1, z.2 - level)
      left_inv := by intro z; ext <;> simp
      right_inv := by intro z; ext <;> simp
      continuous_toFun := continuous_fst.prodMk (continuous_const.add continuous_snd)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_const) }
  let T := trans.transOpenPartialHomeomorph nk.map.toOpenPartialHomeomorph
  have hzero (q : Sphere 2) : T (q, 0) = nk.map (q, level) := by
    change nk.map (q, level + 0) = _
    rw [add_zero]
  have hsrc (q : Sphere 2) : (q, 0) ∈ T.source := by
    change (q, level + 0) ∈ nk.map.source
    rw [add_zero]
    have hlen : (4 : ℝ) < eps⁻¹ :=
      (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr (by linarith [nk.eps_small])
    exact nk.domain ⟨mem_univ _, by constructor <;>
      linarith [(abs_le.mp hlevel).1, (abs_le.mp hlevel).2]⟩
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) zero_le_one)
  have hc := DifferentialGeometry.Topology.subset_or_fill_of_shared_cylinder_boundary
    T hsrc hW hKreg hconn isClosed_empty
    (by simpa only [hzero, union_empty] using hfront)
    (by simpa only [hzero] using hKfront)
    (disjoint_empty _)
  simp only [hzero] at hc
  rcases hc with hWK | ⟨hinter, _, hfrontempty, _⟩
  · exact Or.inl (hWK.trans hKU)
  · exact Or.inr ⟨K, hKcap, hinter.trans hfront.symm, hKfront.trans hfront.symm,
      (isClopen_iff_frontier_eq_empty.mpr hfrontempty).eq_univ
        (old.nonempty_carrier.mono subset_union_left)⟩

theorem exists_compact_spatial_neck_cap_cover_alternatives_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M),
        (∀ x : M, ¬ Nonempty (SpatialNeck g eps x) →
          ∃ (K : CompactDomain M) (v : M) (nk : SpatialNeck g eps v) (a : ℝ),
            0 < metricScalarAt g x ∧ Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ |a| ≤ 4 ∧
            frontier K.carrier = range (fun q : Sphere 2 => nk.map (q, a)) ∧
            riemannianBallOf g x (1000 / Real.sqrt (metricScalarAt g x)) ⊆ interior K.carrier) →
        (∀ x : M, Nonempty (SpatialNeck g eps x)) ∨
          ∃ (K L : Set M) (p : M) (neck : SpatialNeck g eps p) (level : ℝ),
            Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K) ∧ Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore L) ∧ |level| ≤ 4 ∧
            frontier K = range (fun q : Sphere 2 => neck.map (q, level)) ∧
            L ∩ K = frontier K ∧ frontier L = frontier K ∧ K ∪ L = univ := by
  classical
  obtain ⟨eta, heta, hgrowth⟩ := exists_spatial_neck_cap_frontier_non_neck_tolerance.{u}
  refine ⟨min eta (1 / 2028000000), lt_min heta (by norm_num), ?_⟩
  intro eps heps M _ _ _ _ _ _ g hcap
  have hsmall : eps ≤ 1 / 2028000000 := heps.trans (min_le_right _ _)
  have hstep := hgrowth eps (heps.trans (min_le_left _ _)) M g
  by_cases hall : ∀ x : M, Nonempty (SpatialNeck g eps x)
  · exact Or.inl hall
  right
  by_contra hcover
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  obtain ⟨U₀, v₀, nk₀, a₀, _, hcap₀, ha₀, hf₀, hball₀⟩ :=
    hcap x (fun h => h.elim hx.false)
  obtain ⟨K₀, p₀, neck₀, level₀, hmodel₀, _, _, hbound₀, hfront₀, hstop₀⟩ :=
    hstep U₀.carrier hcap₀.some v₀ nk₀ a₀ ha₀ hf₀
  let T₀ : StaticStoppedCap g eps := ⟨K₀, hmodel₀.some, p₀, neck₀, level₀, hbound₀, hfront₀, hstop₀⟩
  have hnext (T : StaticStoppedCap g eps) :
      ∃ (T' : StaticStoppedCap g eps) (out : SpatialNeck g (13000 * eps) T.center),
        T.region ⊆ T'.region ∧
        out.map '' (univ ×ˢ Icc (1 / 8 : ℝ) (3 / 8)) ⊆ T'.region ∧
        out.map (out.center, 1 / 4) ∉ T.region := by
    obtain ⟨U, v, nk, a, _, hcU, ha, hfrontU, hball⟩ := hcap T.center T.stopped
    have hslab := T.neck.image_slab_subset_of_ball_subset
      (hsmall.trans (by norm_num) : eps ≤ 1 / 8646) T.neck.center T.bound rfl hball
    have hlevel : |T.level| < eps⁻¹ := T.bound.trans_lt
      ((lt_inv_comm₀ (by norm_num) T.neck.eps_pos).mpr (by linarith [T.neck.eps_small]))
    have hfill := DifferentialGeometry.Topology.ThreeManifold.CapCore.exists_cap_core_side_of_sphere_embedding hcU.some
      (fun q : Sphere 2 => T.neck.map (q, T.level)) (T.neck.isSmoothEmbedding_level hlevel)
      (by
        rintro z ⟨q, rfl⟩
        exact hslab ⟨(q, T.level), ⟨mem_univ _, abs_le.mp T.bound⟩, rfl⟩)
    have hsub : T.region ⊆ U.carrier := by
      rcases static_cap_frontier_nested_or_cover T.cap T.neck T.bound T.frontier_eq hfill with h | h
      · exact h.trans interior_subset
      · obtain ⟨L, hL, hmeet, hboundary, hfill⟩ := h
        exact False.elim (hcover ⟨T.region, L, T.point, T.neck, T.level,
          ⟨T.cap⟩, hL, T.bound, T.frontier_eq, hmeet, hboundary, hfill⟩)
    obtain ⟨out, _, houtzero, _, hout⟩ :=
      T.neck.exists_outward_at_coordinate_mul (hsmall.trans (by norm_num)) T.neck.center T.bound
        T.cap.closure_interior_carrier isClosed_empty
        (by simpa only [union_empty] using T.frontier_eq) (disjoint_empty _)
    have hfront : frontier T.region = range (fun q : Sphere 2 => out.map (q, 0)) := by
      rw [T.frontier_eq]
      exact congrArg range (funext houtzero).symm
    have hband := out.quarter_band_subset_ball_sdiff_of_outward_graph
      (by linarith : 13000 * eps ≤ 1 / 8646) hball
      (fun _ => 0) continuous_const (fun _ => by norm_num) rfl T.cap.isCompact_carrier.isClosed
      hfront hout
    obtain ⟨K, p, neck, level, hmodel, hUK, _, hbound, hfrontK, hstop⟩ :=
      hstep U.carrier hcU.some v nk a ha hfrontU
    let T' : StaticStoppedCap g eps := ⟨K, hmodel.some, p, neck, level, hbound, hfrontK, hstop⟩
    exact ⟨T', out, hsub.trans hUK,
      fun z hz => hUK (interior_subset (hband hz).1),
      (hband ⟨(out.center, 1 / 4), ⟨mem_univ _, by norm_num⟩, rfl⟩).2⟩
  choose next out hsub hband hfresh using hnext
  let T : ℕ → StaticStoppedCap g eps := fun n => next^[n] T₀
  have hT (n : ℕ) : T (n + 1) = next (T n) := Function.iterate_succ_apply' _ _ _
  have hmono : Monotone (fun n => (T n).region) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hT]
    exact hsub (T n)
  exact Geometry.Neck.not_exists_monotone_fresh_neck_quarter_bands_in_compact g isCompact_univ
    (by linarith : 13000 * eps ≤ 1 / 156000) (fun n => (T n).center)
    (fun n => out (T n)) (fun _ => mem_univ _) (fun n => (T n).region) hmono
    (fun n => by rw [hT]; exact hband (T n)) (fun n => hfresh (T n))

end DifferentialGeometry.Geometry.Neck

module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Neck.CollarMetricControl
public import DifferentialGeometry.Geometry.Metric.Distance.Topology
public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling
public import DifferentialGeometry.Topology.MetricSpace.Packing

@[expose] public section

open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

structure SpatialNeck (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps : ℝ) (x : M) where
  eps_pos : 0 < eps
  eps_small : eps < 1 / 11
  Q_pos : 0 < metricScalarAt g x
  cylinder : Geometry.Neck.CylinderReference
  map : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Cylinder M ∞
  center : Sphere 2
  center_eq : map (center, 0) = x
  domain : Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹ ⊆ map.source
  comparison : MetricComparisonOn (fun _ => cylinder.metric 0)
    (fun _ => scaleMetric (metricScalarAt g x) Q_pos g) map
    (Set.univ ×ˢ Set.Ioo (-eps⁻¹) eps⁻¹) {0} (⌈eps⁻¹⌉₊) eps

end DifferentialGeometry.Geometry.Neck

end

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

def SpatialNeck.scaleMetric (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    SpatialNeck (DifferentialGeometry.scaleMetric c hc g) eps p := by
  have hscalar : 0 < metricScalarAt (DifferentialGeometry.scaleMetric c hc g) p := by
    rw [metricScalarAt_scaleMetric]
    exact mul_pos (inv_pos.mpr hc) nk.Q_pos
  refine {
    eps_pos := nk.eps_pos
    eps_small := nk.eps_small
    Q_pos := hscalar
    cylinder := nk.cylinder
    map := nk.map
    center := nk.center
    center_eq := nk.center_eq
    domain := nk.domain
    comparison := ?_ }
  have hnorm : DifferentialGeometry.scaleMetric
      (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) p) hscalar
      (DifferentialGeometry.scaleMetric c hc g) =
      DifferentialGeometry.scaleMetric (metricScalarAt g p) nk.Q_pos g := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, metricScalarAt_scaleMetric]
    field_simp
  rw [hnorm]
  exact nk.comparison

@[simp] theorem SpatialNeck.scaleMetric_map (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    (nk.scaleMetric c hc).map = nk.map := rfl

@[simp] theorem SpatialNeck.scaleMetric_center (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    (nk.scaleMetric c hc).center = nk.center := rfl

@[simp] theorem SpatialNeck.scaleMetric_cylinder (nk : SpatialNeck g eps p) (c : ℝ) (hc : 0 < c) :
    (nk.scaleMetric c hc).cylinder = nk.cylinder := rfl

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open Set
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps eta : ℝ} {x v : M}

theorem SpatialNeck.strip_subset_source
    (neck : SpatialNeck g eps x) :
    Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ neck.map.source := by
  refine (Set.prod_mono (subset_refl _) ?_).trans neck.domain
  intro t ht
  have hone : (1 : ℝ) < eps⁻¹ :=
    (one_lt_inv₀ neck.eps_pos).mpr (lt_trans neck.eps_small (by norm_num))
  exact ⟨lt_of_lt_of_le (neg_lt_neg hone) ht.1, lt_of_le_of_lt ht.2 hone⟩

theorem SpatialNeck.centralSlice_eq_range
    (neck : SpatialNeck g eps x) :
    neck.map '' (Set.univ ×ˢ ({0} : Set ℝ)) =
      Set.range (fun c : Sphere 2 => neck.map (c, (0 : ℝ))) := by
  ext w
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq2 : q.2 = 0 := Set.mem_singleton_iff.mp hq.2
    refine ⟨q.1, ?_⟩
    rw [← hq2]
  · rintro ⟨c, rfl⟩
    exact ⟨(c, 0), ⟨trivial, rfl⟩, rfl⟩

theorem SpatialNeck.mem_source (nk : SpatialNeck g eta v) (θ : Sphere 2) {t : ℝ}
    (ht : |t| < eta⁻¹) : ((θ, t) : Cylinder) ∈ nk.map.source :=
  nk.domain ⟨mem_univ _, abs_lt.mp ht⟩

theorem SpatialNeck.map_inj (nk : SpatialNeck g eta v) {z w : Cylinder}
    (hz : z ∈ nk.map.source) (hw : w ∈ nk.map.source) (h : nk.map z = nk.map w) : z = w :=
  nk.map.toPartialEquiv.injOn hz hw h

end DifferentialGeometry.Geometry.Neck

namespace DifferentialGeometry.Geometry.Neck

open Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

private theorem _root_.DifferentialGeometry.Geometry.Neck.central_sphere_edist_lt_of_round_edist_lt
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}
    (nk : SpatialNeck g eps x) {p q : Sphere 2} {r : ℝ}
    (hpq : riemannianEDistOf (roundMetric (E := ThreeSpace) (n := 2)) p q < ENNReal.ofReal r) :
    riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
      (nk.map (p, 0)) (nk.map (q, 0)) < ENNReal.ofReal (4 * r) := by
  obtain ⟨gamma, hstart, hend, hgamma, hlength⟩ :=
    exists_lt_of_edistOf_lt (roundMetric (E := ThreeSpace) (n := 2)) hpq
  have hcyl : ContMDiffOn 𝓘(ℝ, ℝ) Neck.CylinderModel 1 (fun s => (gamma s, (0 : ℝ))) (Icc (0 : ℝ) 1) :=
    hgamma.prodMk contMDiffOn_const
  have hinside : ∀ s ∈ Icc (0 : ℝ) 1,
      (gamma s, (0 : ℝ)) ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
    intro s _
    exact ⟨mem_univ _, neg_lt_zero.mpr (inv_pos.mpr nk.eps_pos), inv_pos.mpr nk.eps_pos⟩
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1
      ((nk.map : Cylinder → M) ∘ (fun s => (gamma s, (0 : ℝ)))) (Icc (0 : ℝ) 1) :=
    (nk.map.contMDiffOn_toFun.of_le (by simp)).comp hcyl (fun s hs => nk.domain (hinside s hs))
  have hdist := edistOf_le_metricPathELength
    (scaleMetric (metricScalarAt g x) nk.Q_pos g) (by norm_num : (0 : ℝ) ≤ 1) hcomp
  simp only [Function.comp_apply, hstart, hend] at hdist
  have hupper := (DifferentialGeometry.Geometry.Metric.Collar.collar_pathELength_bounds nk.cylinder _ nk.map nk.comparison rfl
    nk.eps_pos.le (by norm_num) nk.domain hcyl hinside).2
  have htrans := nk.cylinder.transverse_length_le 0 hgamma
  have hsqrt : Real.sqrt (2 : ℝ) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hsqrt' : Real.sqrt (1 + eps) ≤ 2 :=
    (Real.sqrt_le_iff).mpr ⟨by norm_num, by linarith only [nk.eps_small]⟩
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (1 + eps)) *
        (ENNReal.ofReal (Real.sqrt 2) *
          metricPathELength (roundMetric (E := ThreeSpace) (n := 2)) gamma 0 1) :=
      hdist.trans (hupper.trans (mul_le_mul' le_rfl htrans))
    _ ≤ ENNReal.ofReal (4 : ℝ) *
        metricPathELength (roundMetric (E := ThreeSpace) (n := 2)) gamma 0 1 := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      calc
        Real.sqrt (1 + eps) * Real.sqrt 2 ≤ 2 * 2 :=
          mul_le_mul hsqrt' hsqrt (Real.sqrt_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    _ < ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal r :=
      (ENNReal.mul_lt_mul_iff_right (by norm_num) ENNReal.ofReal_ne_top).mpr hlength
    _ = _ := (ENNReal.ofReal_mul (by norm_num)).symm

private theorem _root_.DifferentialGeometry.Geometry.Neck.exists_round_sphere_net {r : ℝ} (hr : 0 < r) :
    ∃ A : Finset (Sphere 2), ∀ p : Sphere 2, ∃ q ∈ A,
      riemannianEDistOf (roundMetric (E := ThreeSpace) (n := 2)) p q < ENNReal.ofReal r := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [ThreeSpace] : 1 < Module.finrank ℝ ThreeSpace)) (0 : ThreeSpace)
      (by norm_num : (0 : ℝ) ≤ 1))
  let g := roundMetric (E := ThreeSpace) (n := 2)
  let m : MetricSpace (Sphere 2) :=
    let _ : PseudoMetricSpace (Sphere 2) := g.toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace (Sphere 2)
  let _ : MetricSpace (Sphere 2) := m
  let e : PseudoEMetricSpace (Sphere 2) :=
    @PseudoMetricSpace.toPseudoEMetricSpace (Sphere 2) m.toPseudoMetricSpace
  let _ : PseudoEMetricSpace (Sphere 2) := e
  let _ : WeakPseudoEMetricSpace (Sphere 2) :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace (Sphere 2) e
  let _ : EDist (Sphere 2) := e.toEDist
  obtain ⟨A, hA⟩ := (isCompact_univ : IsCompact (univ : Set (Sphere 2))).elim_finite_subcover
    (fun q => Metric.eball q (ENNReal.ofReal r)) (fun _ => Metric.isOpen_eball) (by
      intro p _
      exact mem_iUnion.mpr ⟨p, by simpa only [Metric.mem_eball, edist_self] using ENNReal.ofReal_pos.mpr hr⟩)
  refine ⟨A, fun p => ?_⟩
  obtain ⟨q, hq⟩ := mem_iUnion.mp (hA (mem_univ p))
  obtain ⟨hqA, hpq⟩ := mem_iUnion.mp hq
  exact ⟨q, hqA, hpq⟩

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_uniform_central_sphere_cover {eta : ℝ} (heta : 0 < eta) :
    ∃ A : Finset (Sphere 2), ∀ {M : Type*} [TopologicalSpace M]
      [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
      {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x) (p : Sphere 2), ∃ q ∈ A,
        riemannianEDistOf (scaleMetric (metricScalarAt g x) nk.Q_pos g)
          (nk.map (p, 0)) (nk.map (q, 0)) < ENNReal.ofReal eta := by
  obtain ⟨A, hA⟩ := exists_round_sphere_net (show 0 < eta / 4 by positivity)
  refine ⟨A, fun {_} _ _ _ {_} {_} {_} nk p => ?_⟩
  obtain ⟨q, hqA, hpq⟩ := hA p
  refine ⟨q, hqA, ?_⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using
    central_sphere_edist_lt_of_round_edist_lt nk hpq

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_uniform_central_sphere_packing_bound {eta : ℝ} (heta : 0 < eta) :
    ∃ N : ℕ, ∀ {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
      {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}
      (nk : SpatialNeck g eps x),
      (∀ y z : M, edist y z = riemannianEDistOf g y z) →
      ∀ S : Finset M, (S : Set M) ⊆ nk.map '' (univ ×ˢ {(0 : ℝ)}) →
        (S : Set M).Pairwise (fun y z => eta ≤ Real.sqrt (metricScalarAt g x) * dist y z) →
        S.card ≤ N := by
  classical
  obtain ⟨A, hA⟩ := exists_uniform_central_sphere_cover (show 0 < eta / 3 by positivity)
  refine ⟨A.card, fun {M} _ _ _ {g} {eps} {x} nk hmetric S hS hsep => ?_⟩
  have hspos : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr nk.Q_pos
  let A' : Finset M := A.image (fun q => nk.map (q, 0))
  have hcover : ∀ y ∈ S, ∃ q ∈ A',
      dist y q < (eta / 3) / Real.sqrt (metricScalarAt g x) := by
    intro y hy
    obtain ⟨⟨p, z⟩, ⟨_, hz⟩, hpy⟩ := hS hy
    have hz0 : z = 0 := hz
    subst z
    obtain ⟨q, hqA, hpq⟩ := hA nk p
    rw [edistOf_scale, ← hmetric, edist_dist,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), hpy] at hpq
    exact ⟨nk.map (q, 0), Finset.mem_image.mpr ⟨q, hqA, rfl⟩, (lt_div_iff₀' hspos).mpr
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp hpq)⟩
  have hsep' : ∀ y ∈ S, ∀ z ∈ S, y ≠ z →
      3 * ((eta / 3) / Real.sqrt (metricScalarAt g x)) ≤ dist y z := by
    intro y hy z hz hyz
    have h := hsep hy hz hyz
    have h3 : 3 * ((eta / 3) / Real.sqrt (metricScalarAt g x)) =
        eta / Real.sqrt (metricScalarAt g x) := by
      field_simp
    rw [h3]
    exact (div_le_iff₀' hspos).mpr h
  exact le_trans
    (DifferentialGeometry.Topology.Finset.card_le_of_cover_ball_of_separated hcover hsep')
    Finset.card_image_le


open Set
open _root_.DifferentialGeometry.Topology.Manifold
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {x : M}

omit [T2Space M] in
theorem SpatialNeck.isCompact_image_slab
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps a b : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (ha : -eps⁻¹ < a) (hb : b < eps⁻¹) :
    IsCompact (nk.map '' (univ ×ˢ Icc a b)) := by
  apply (isCompact_univ.prod isCompact_Icc).image_of_continuousOn
  apply nk.map.contMDiffOn_toFun.continuousOn.mono
  intro y hy
  exact nk.domain ⟨hy.1, ha.trans_le hy.2.1, hy.2.2.trans_lt hb⟩

omit [T2Space M] in
theorem SpatialNeck.isOpen_image_openSlab
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps a b : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (ha : -eps⁻¹ ≤ a) (hb : b ≤ eps⁻¹) :
    IsOpen (nk.map '' (univ ×ˢ Ioo a b)) := by
  apply nk.map.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod isOpen_Ioo)
  intro y hy
  exact nk.domain ⟨hy.1, ha.trans_lt hy.2.1, hy.2.2.trans_le hb⟩

theorem SpatialNeck.frontier_image_slab
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps a b : ℝ} {x : M}
    (nk : SpatialNeck g eps x) (ha : -eps⁻¹ < a) (hb : b < eps⁻¹) (hab : a ≤ b) :
    frontier (nk.map '' (univ ×ˢ Icc a b)) = nk.map '' (univ ×ˢ ({a, b} : Set ℝ)) := by
  have hsub : univ ×ˢ Icc a b ⊆ nk.map.source := by
    intro y hy
    exact nk.domain ⟨hy.1, ha.trans_le hy.2.1, hy.2.2.trans_lt hb⟩
  have h := nk.map.toOpenPartialHomeomorph.image_frontier_of_subset_source hsub
    (isClosed_univ.prod isClosed_Icc) ((SpatialNeck.isCompact_image_slab nk) ha hb).isClosed
  rw [frontier_univ_prod_eq, frontier_Icc hab] at h
  exact h.symm

end DifferentialGeometry.Geometry.Neck

module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Geodesic.Completion
public import DifferentialGeometry.Geometry.Metric.Convergence.MetricComparisonTower
public import DifferentialGeometry.Geometry.Metric.Comparison.DistanceScaling

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal
open Filter Set

namespace DifferentialGeometry.Geometry.Comparison.Ends

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

def _root_.DifferentialGeometry.Geometry.EndRay.EventuallyEqual
    {E : UniformSpace.Completion W} (a b : DifferentialGeometry.Geometry.EndRay E) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
    ∀ s ∈ Set.Ioc 0 d, a.point s = b.point s

structure GlobalNeckTube (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W] where
  map : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞
  source_eq : map.source = Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  target_eq : map.target = Set.univ

namespace GlobalNeckTube

def height (T : GlobalNeckTube W) (x : W) : ℝ := (T.map.symm x).2

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem continuous_height (T : GlobalNeckTube W) : Continuous T.height := by
  have h : Continuous (T.map.symm : W → Neck.Cylinder) := by
    rw [← continuousOn_univ]
    change ContinuousOn T.map.invFun Set.univ
    simpa only [T.target_eq] using T.map.contMDiffOn_invFun.continuousOn
  exact continuous_snd.comp h

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem height_mem (T : GlobalNeckTube W) (x : W) : T.height x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx : x ∈ T.map.target := by rw [T.target_eq]; trivial
  have h := T.map.toPartialEquiv.map_target hx
  rw [T.source_eq] at h
  exact h.2

def sectionSet (T : GlobalNeckTube W) (q : ℝ) : Set W :=
  T.map '' (Set.univ ×ˢ ({q} : Set ℝ))

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem mem_sectionSet_iff (T : GlobalNeckTube W) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (x : W) : x ∈ T.sectionSet q ↔ T.height x = q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyq : y.2 = q := hy.2
    have hys : y ∈ T.map.source := by
      rw [T.source_eq]
      exact ⟨Set.mem_univ _, hyq.symm ▸ hq⟩
    change (T.map.invFun (T.map y)).2 = q
    rw [T.map.left_inv' hys]
    exact hyq
  · intro hx
    refine ⟨T.map.symm x, ⟨Set.mem_univ _, hx⟩, ?_⟩
    exact T.map.right_inv' (by rw [T.target_eq]; trivial)

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem isCompact_slab (T : GlobalNeckTube W) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsCompact (T.map '' (Set.univ ×ˢ Set.Icc a b)) := by
  apply ((isCompact_univ : IsCompact (Set.univ : Set (Sphere 2))).prod isCompact_Icc).image_of_continuousOn
  apply T.map.contMDiffOn_toFun.continuousOn.mono
  intro x hx
  rw [T.source_eq]
  exact ⟨Set.mem_univ _, ha.trans_le hx.2.1, hx.2.2.trans_lt hb⟩

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem path_meets_section (T : GlobalNeckTube W) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (c : ℝ → W)
    (hc : ContinuousOn c (Set.Icc (0 : ℝ) 1))
    (hstart : T.height (c 0) < q) (hend : q < T.height (c 1)) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, c s ∈ T.sectionSet q := by
  have hh : ContinuousOn (T.height ∘ c) (Set.Icc (0 : ℝ) 1) :=
    T.continuous_height.comp_continuousOn hc
  obtain ⟨s, hs, hsq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hh
    ⟨hstart.le, hend.le⟩
  exact ⟨s, hs, (T.mem_sectionSet_iff hq (c s)).2 hsq⟩

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem range_sectionMap (T : GlobalNeckTube W) (q : ℝ) :
    Set.range (fun p : Sphere 2 => T.map (p, q)) = T.sectionSet q := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(p, q), ⟨Set.mem_univ _, rfl⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.1, ?_⟩
    rw [← hy.2]

end GlobalNeckTube

structure GlobalNeckCrossSection
    (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞) (subend : ℕ → Set W)
    (axis : ℝ → W) (axisLength : ℝ) where
  tube : GlobalNeckTube W
  center_eq : ∀ p : Sphere 2, tube.map (p, 1 / 2) = F (p, 0)
  deep_side : ∃ i, ∀ x ∈ subend i, tube.height x < 1 / 2
  crossingParameter : ℝ
  crossing_mem : crossingParameter ∈ Set.Ioc 0 axisLength
  axis_crosses : ∃ p : Sphere 2, F (p, 0) = axis crossingParameter

omit [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem GlobalNeckCrossSection.path_meets_center
    {F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞} {subend : ℕ → Set W}
    {axis : ℝ → W} {axisLength : ℝ}
    (G : GlobalNeckCrossSection F subend axis axisLength) (c : ℝ → W)
    (hc : ContinuousOn c (Set.Icc (0 : ℝ) 1))
    (hstart : G.tube.height (c 0) < 1 / 2) (hend : 1 / 2 < G.tube.height (c 1)) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, c s ∈ Set.range (fun p : Sphere 2 => F (p, 0)) := by
  obtain ⟨s, hs, y, hy, heq⟩ := G.tube.path_meets_section
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1) c hc hstart hend
  have hpair : (y.1, (1 / 2 : ℝ)) = y := Prod.ext rfl hy.2.symm
  exact ⟨s, hs, y.1, (G.center_eq y.1).symm.trans
    ((congrArg G.tube.map hpair).trans heq)⟩

structure FiniteHorn
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) where
  intrinsic : ∀ x y : W, dist x y = Neck.metricDistance g x y
  endpoint : UniformSpace.Completion W
  endpoint_missing : ∀ x : W, (x : UniformSpace.Completion W) ≠ endpoint
  axial : EndRay endpoint
  tube : GlobalNeckTube W
  subend : ℕ → Set W
  cutHeight : ℕ → ℝ
  cut_height_mem : ∀ i, cutHeight i ∈ Set.Ioo (0 : ℝ) 1
  cut_height_zero : Filter.Tendsto cutHeight Filter.atTop (nhds 0)
  subend_eq : ∀ i, subend i = {x | tube.height x < cutHeight i}
  open_subend : ∀ i, IsOpen (subend i)
  connected_subend : ∀ i, IsConnected (subend i)
  nested : ∀ i, subend (i + 1) ⊆ subend i
  cofinal_axial : ∀ i, ∃ d : ℝ, 0 < d ∧ d ≤ axial.length ∧
    ∀ s ∈ Set.Ioc 0 d, axial.point s ∈ subend i
  ambient : Type u
  [ambientMetric : MetricSpace ambient]
  [ambient_complete : CompleteSpace ambient]
  inclusion : W → ambient
  inclusion_continuous : Continuous inclusion
  inclusion_injective : Function.Injective inclusion
  ambientEnd : ambient
  ambient_axial : ∀ s ∈ Set.Ioc 0 axial.length, dist (inclusion (axial.point s)) ambientEnd = s
  local_distance : ∀ x : W, ∃ U ∈ nhds x, ∀ y ∈ U, ∀ z ∈ U,
    dist (inclusion y) (inclusion z) = dist y z
  outerFrontier : Set ambient
  frontier_eq : outerFrontier = frontier (Set.range inclusion) \ {ambientEnd}
  inclusion_isOpenEmbedding : Topology.IsOpenEmbedding inclusion
  frontier_far : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ outerFrontier, δ ≤ dist z ambientEnd
  deep_capture : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ambient, z ≠ ambientEnd →
    dist z ambientEnd < δ → z ∈ Set.range inclusion
  nonnegative : SecLower g 0 Set.univ
  curvature_diverges : ∀ C : ℝ, ∃ i, ∀ x ∈ subend i, C < metricScalarAt g x
  curvature_distance_lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ subend 0,
    c ≤ metricScalarAt g x * dist (x : UniformSpace.Completion W) endpoint ^ 2
  neckPrecision : ℝ
  neck_precision_pos : 0 < neckPrecision
  neck_precision_small : neckPrecision < 1 / 11
  collarDepth : ℝ
  collar_depth_pos : 0 < collarDepth
  cylindrical_tail : ∃ i,
    ∀ x ∈ subend i, ∃ (cyl : Neck.CylinderReference)
      (F : PartialDiffeomorph Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Neck.Cylinder W ∞) (p : Sphere 2),
      F (p, 0) = x ∧
      Nonempty (GlobalNeckCrossSection F subend axial.point axial.length) ∧
      Set.univ ×ˢ Set.Icc (-collarDepth) collarDepth ⊆ F.source ∧
      ∃ hQ : 0 < metricScalarAt g x,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => cyl.metric 0)
          (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
          (Set.univ ×ˢ Set.Icc (-collarDepth) collarDepth)
          {0} (⌈neckPrecision⁻¹⌉₊) neckPrecision)
  ambient_end_isometry : ∃ i, (∀ x ∈ subend i, ∀ y ∈ subend i,
      dist x y = dist (inclusion x) (inclusion y)) ∧
    ∀ x ∈ subend i, dist (x : UniformSpace.Completion W) endpoint =
      dist (inclusion x) ambientEnd


namespace FiniteHorn

omit [SigmaCompactSpace W] in
theorem eventually_radial_mem_of_rescaled_distance_le
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {d : ℕ → ℝ}
    {a b lambda delta : ℝ} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    (ha1 : a < 1) (h1b : 1 < b) (hlambda : 0 < lambda)
    (hda : delta < lambda / 2 * (1 - a)) (hdb : delta < lambda / 2 * (b - 1))
    (hd : ∀ i, d i ∈ Ioc 0 ray.length)
    (hQ : ∀ i, 0 < metricScalarAt g (ray.point (d i)))
    (hscale : Tendsto (fun i => Real.sqrt
      (metricScalarAt g (ray.point (d i)) * d i ^ 2)) atTop (𝓝 lambda)) :
    ∀ᶠ i in atTop, ∀ w : W,
      Neck.metricDistance (scaleMetric (metricScalarAt g (ray.point (d i))) (hQ i) g)
        (ray.point (d i)) w ≤ delta →
      dist (w : UniformSpace.Completion W) H.endpoint / d i ∈ Ioo a b := by
  have hdist_eq : ∀ {Q r : ℝ} (hQ : 0 < Q), 0 < r → ∀ x y : W,
      Neck.metricDistance (scaleMetric Q hQ g) x y =
        Real.sqrt (Q * r ^ 2) * (dist x y / r) := by
    intro Q r hQ hr x y
    rw [Neck.metricDistance, edistOf_scale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg Q)]
    change Real.sqrt Q * Neck.metricDistance g x y = _
    rw [← H.intrinsic, Real.sqrt_mul hQ.le, Real.sqrt_sq hr.le]
    field_simp
  have hradial : ∀ {Q r : ℝ} (hQ : 0 < Q), r ∈ Ioc 0 ray.length → ∀ w : W,
      |dist (w : UniformSpace.Completion W) H.endpoint / r - 1| ≤
        Neck.metricDistance (scaleMetric Q hQ g) (ray.point r) w /
          Real.sqrt (Q * r ^ 2) := by
    intro Q r hQ hr w
    have hroot : 0 < Real.sqrt (Q * r ^ 2) := Real.sqrt_pos.mpr (mul_pos hQ (sq_pos_of_pos hr.1))
    have ht := abs_dist_sub_le (w : UniformSpace.Completion W)
      (ray.point r : UniformSpace.Completion W) H.endpoint
    rw [UniformSpace.Completion.dist_eq, ray.radial r hr, dist_comm w (ray.point r)] at ht
    rw [hdist_eq hQ hr.1, mul_div_cancel_left₀ _ hroot.ne']
    rw [show dist (w : UniformSpace.Completion W) H.endpoint / r - 1 =
      (dist (w : UniformSpace.Completion W) H.endpoint - r) / r by
        field_simp [hr.1.ne'],
      abs_div, abs_of_pos hr.1]
    exact div_le_div_of_nonneg_right ht hr.1.le
  filter_upwards [hscale.eventually (eventually_gt_nhds (by linarith : lambda / 2 < lambda))]
    with i hi
  intro w hw
  have hs : 0 < Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) :=
    lt_trans (by positivity : 0 < lambda / 2) hi
  have hr := hradial (hQ i) (hd i) w
  have hb := ((le_div_iff₀ hs).mp hr).trans hw
  have hda' : delta < Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) * (1 - a) :=
    hda.trans (mul_lt_mul_of_pos_right hi (by linarith))
  have hdb' : delta < Real.sqrt (metricScalarAt g (ray.point (d i)) * d i ^ 2) * (b - 1) :=
    hdb.trans (mul_lt_mul_of_pos_right hi (by linarith))
  have h1 : |dist (w : UniformSpace.Completion W) H.endpoint / d i - 1| < 1 - a :=
    lt_of_mul_lt_mul_right (by rw [mul_comm (1 - a)]; exact lt_of_le_of_lt hb hda') hs.le
  have h2 : |dist (w : UniformSpace.Completion W) H.endpoint / d i - 1| < b - 1 :=
    lt_of_mul_lt_mul_right (by rw [mul_comm (b - 1)]; exact lt_of_le_of_lt hb hdb') hs.le
  obtain ⟨hlo1, hhi1⟩ := abs_lt.mp h1
  obtain ⟨hlo2, hhi2⟩ := abs_lt.mp h2
  exact ⟨by linarith, by linarith⟩

omit [SigmaCompactSpace W] in
theorem exists_finiteHorn_neck_precision_eq_of_le {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : FiniteHorn g) {alpha : ℝ} (halpha : 0 < alpha) (hsmall : alpha < 1 / 11)
    (hle : H.neckPrecision ≤ alpha) :
    ∃ H' : FiniteHorn g, H'.neckPrecision = alpha ∧ H'.collarDepth = H.collarDepth := by
  have horder : Nat.ceil alpha⁻¹ ≤ Nat.ceil H.neckPrecision⁻¹ :=
    Nat.ceil_le_ceil (inv_anti₀ H.neck_precision_pos hle)
  refine ⟨{ H with
    neckPrecision := alpha
    neck_precision_pos := halpha
    neck_precision_small := hsmall
    cylindrical_tail := ?_ }, rfl, rfl⟩
  obtain ⟨i, hi⟩ := H.cylindrical_tail
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨cyl, F, p, hcenter, hcross, hsource, hQ, hcmp⟩ := hi x hx
  obtain ⟨cmp⟩ := hcmp
  exact ⟨cyl, F, p, hcenter, hcross, hsource, hQ,
    ⟨DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono cmp (subset_refl _) horder hle⟩⟩

omit [SigmaCompactSpace W] in
theorem exists_finiteHorn_collar_depth_eq_of_le {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : FiniteHorn g) {collar : ℝ} (hcollar : 0 < collar) (hle : collar ≤ H.collarDepth) :
    ∃ H' : FiniteHorn g, H'.collarDepth = collar ∧ H'.neckPrecision = H.neckPrecision := by
  have hsource : (Set.univ : Set (Sphere 2)) ×ˢ Set.Icc (-collar) collar ⊆
      (Set.univ : Set (Sphere 2)) ×ˢ Set.Icc (-H.collarDepth) H.collarDepth := by
    rintro ⟨a, b⟩ ⟨-, hb⟩
    exact ⟨trivial, Set.Icc_subset_Icc (by linarith) hle hb⟩
  refine ⟨{ H with
    collarDepth := collar
    collar_depth_pos := hcollar
    cylindrical_tail := ?_ }, rfl, rfl⟩
  obtain ⟨i, hi⟩ := H.cylindrical_tail
  refine ⟨i, fun x hx => ?_⟩
  obtain ⟨cyl, F, p, hcenter, hcross, hsource', hQ, hcmp⟩ := hi x hx
  obtain ⟨cmp⟩ := hcmp
  exact ⟨cyl, F, p, hcenter, hcross, Set.Subset.trans hsource hsource', hQ,
    ⟨DifferentialGeometry.Geometry.Neck.MetricComparisonOn.mono cmp hsource le_rfl le_rfl⟩⟩

omit [SigmaCompactSpace W] in
theorem rescaled_distance_eq_radial_scale_mul
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g) {Q r : ℝ}
    (hQ : 0 < Q) (hr : 0 < r) (x y : W) :
    Neck.metricDistance (scaleMetric Q hQ g) x y =
      Real.sqrt (Q * r ^ 2) * (dist x y / r) := by
  rw [Neck.metricDistance, edistOf_scale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg Q)]
  change Real.sqrt Q * Neck.metricDistance g x y = _
  rw [← H.intrinsic, Real.sqrt_mul hQ.le, Real.sqrt_sq hr.le]
  field_simp

omit [SigmaCompactSpace W] in
theorem rescaled_distance_to_ray_le_of_radial_le
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    {Q r b : ℝ} (hQ : 0 < Q) (hr : r ∈ Ioc 0 ray.length) (w : W)
    (hw : dist (w : UniformSpace.Completion W) H.endpoint / r ≤ b) :
    Neck.metricDistance (scaleMetric Q hQ g) (ray.point r) w ≤
      (1 + b) * Real.sqrt (Q * r ^ 2) := by
  have hrad : dist (w : UniformSpace.Completion W) H.endpoint ≤ b * r :=
    (div_le_iff₀ hr.1).mp hw
  have ht := dist_triangle (ray.point r : UniformSpace.Completion W) H.endpoint
    (w : UniformSpace.Completion W)
  rw [UniformSpace.Completion.dist_eq, ray.radial r hr,
    dist_comm H.endpoint (w : UniformSpace.Completion W)] at ht
  have hbound : dist (ray.point r) w / r ≤ 1 + b := by
    rw [div_le_iff₀ hr.1]
    nlinarith
  rw [rescaled_distance_eq_radial_scale_mul H hQ hr.1]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg (Q * r ^ 2))

omit [SigmaCompactSpace W] in
theorem radial_ratio_sub_one_le_rescaled_distance
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    {Q r : ℝ} (hQ : 0 < Q) (hr : r ∈ Ioc 0 ray.length) (w : W) :
    |dist (w : UniformSpace.Completion W) H.endpoint / r - 1| ≤
      Neck.metricDistance (scaleMetric Q hQ g) (ray.point r) w / Real.sqrt (Q * r ^ 2) := by
  have hroot : 0 < Real.sqrt (Q * r ^ 2) := Real.sqrt_pos.mpr (mul_pos hQ (sq_pos_of_pos hr.1))
  have ht := abs_dist_sub_le (w : UniformSpace.Completion W)
    (ray.point r : UniformSpace.Completion W) H.endpoint
  rw [UniformSpace.Completion.dist_eq, ray.radial r hr, dist_comm w (ray.point r)] at ht
  rw [rescaled_distance_eq_radial_scale_mul H hQ hr.1,
    mul_div_cancel_left₀ _ hroot.ne']
  rw [show dist (w : UniformSpace.Completion W) H.endpoint / r - 1 =
    (dist (w : UniformSpace.Completion W) H.endpoint - r) / r by
      field_simp [hr.1.ne'],
    abs_div, abs_of_pos hr.1]
  exact div_le_div_of_nonneg_right ht hr.1.le

omit [SigmaCompactSpace W] in
theorem radial_ratio_mem_Ioo_of_rescaled_distance_lt
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : FiniteHorn g) (ray : EndRay H.endpoint)
    {Q r c η : ℝ} (hQ : 0 < Q) (hr : r ∈ Ioc 0 ray.length)
    (hη : 0 < η) (hlower : c ≤ Q * r ^ 2) (w : W)
    (hw : Neck.metricDistance (scaleMetric Q hQ g) (ray.point r) w < η * Real.sqrt c) :
    dist (w : UniformSpace.Completion W) H.endpoint / r ∈ Ioo (1 - η) (1 + η) := by
  have hroot : 0 < Real.sqrt (Q * r ^ 2) := Real.sqrt_pos.mpr (mul_pos hQ (sq_pos_of_pos hr.1))
  have hsmall : Neck.metricDistance (scaleMetric Q hQ g) (ray.point r) w /
      Real.sqrt (Q * r ^ 2) < η := by
    rw [div_lt_iff₀ hroot]
    exact hw.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hlower) hη.le)
  have h := (radial_ratio_sub_one_le_rescaled_distance H ray hQ hr w).trans_lt hsmall
  obtain ⟨hlo, hhi⟩ := abs_lt.mp h
  exact ⟨by linarith, by linarith⟩

end FiniteHorn

omit [SigmaCompactSpace W] in
theorem exists_finiteHorn_neck_precision_eq_iff_le {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {alpha : ℝ}
    (halpha : 0 < alpha) (hsmall : alpha < 1 / 11) :
    (∃ H : FiniteHorn g, H.neckPrecision = alpha) ↔
      ∃ H : FiniteHorn g, H.neckPrecision ≤ alpha :=
  ⟨fun ⟨H, hH⟩ => ⟨H, hH.le⟩,
    fun ⟨H, hH⟩ => (FiniteHorn.exists_finiteHorn_neck_precision_eq_of_le H halpha hsmall hH).imp
      fun _ h => h.1⟩

omit [SigmaCompactSpace W] in
theorem exists_finiteHorn_collar_depth_eq_iff_le {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} {collar : ℝ}
    (hcollar : 0 < collar) :
    (∃ H : FiniteHorn g, H.collarDepth = collar) ↔
      ∃ H : FiniteHorn g, collar ≤ H.collarDepth :=
  ⟨fun ⟨H, hH⟩ => ⟨H, hH.symm.le⟩,
    fun ⟨H, hH⟩ => (FiniteHorn.exists_finiteHorn_collar_depth_eq_of_le H hcollar hH).imp fun _ h => h.1⟩

end DifferentialGeometry.Geometry.Comparison.Ends

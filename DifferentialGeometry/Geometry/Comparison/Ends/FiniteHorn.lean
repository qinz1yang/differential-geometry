module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Geodesic.Completion

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

def _root_.DifferentialGeometry.Geometry.EndRay.EventuallyEqual
    {E : UniformSpace.Completion W} (a b : DifferentialGeometry.Geometry.EndRay E) : Prop :=
  ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
    ∀ s ∈ Set.Ioc 0 d, a.point s = b.point s

structure GlobalNeckTube (W : Type u) [MetricSpace W] [ChartedSpace ThreeSpace W] where
  map : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞
  source_eq : map.source = Set.univ ×ˢ Set.Ioo (0 : ℝ) 1
  target_eq : map.target = Set.univ

namespace GlobalNeckTube

def height (T : GlobalNeckTube W) (x : W) : ℝ := (T.map.symm x).2

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem continuous_height (T : GlobalNeckTube W) : Continuous T.height := by
  have h : Continuous (T.map.symm : W → Cylinder) := by
    rw [← continuousOn_univ]
    change ContinuousOn T.map.invFun Set.univ
    simpa only [T.target_eq] using T.map.contMDiffOn_invFun.continuousOn
  exact continuous_snd.comp h

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem height_mem (T : GlobalNeckTube W) (x : W) : T.height x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hx : x ∈ T.map.target := by rw [T.target_eq]; trivial
  have h := T.map.toPartialEquiv.map_target hx
  rw [T.source_eq] at h
  exact h.2

def sectionSet (T : GlobalNeckTube W) (q : ℝ) : Set W :=
  T.map '' (Set.univ ×ˢ ({q} : Set ℝ))

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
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

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem isCompact_slab (T : GlobalNeckTube W) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsCompact (T.map '' (Set.univ ×ˢ Set.Icc a b)) := by
  apply ((isCompact_univ : IsCompact (Set.univ : Set (Sphere 2))).prod isCompact_Icc).image_of_continuousOn
  apply T.map.contMDiffOn_toFun.continuousOn.mono
  intro x hx
  rw [T.source_eq]
  exact ⟨Set.mem_univ _, ha.trans_le hx.2.1, hx.2.2.trans_lt hb⟩

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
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

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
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
    (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞) (subend : ℕ → Set W)
    (axis : ℝ → W) (axisLength : ℝ) where
  tube : GlobalNeckTube W
  center_eq : ∀ p : Sphere 2, tube.map (p, 1 / 2) = F (p, 0)
  deep_side : ∃ i, ∀ x ∈ subend i, tube.height x < 1 / 2
  crossingParameter : ℝ
  crossing_mem : crossingParameter ∈ Set.Ioc 0 axisLength
  axis_crosses : ∃ p : Sphere 2, F (p, 0) = axis crossingParameter

omit [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] [SigmaCompactSpace W] in
theorem GlobalNeckCrossSection.path_meets_center
    {F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞} {subend : ℕ → Set W}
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
    (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W) where
  intrinsic : ∀ x y : W, dist x y = Metric.metricDistance g x y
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
    ∀ x ∈ subend i, ∃ (cyl : CylinderReference)
      (F : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder W ∞) (p : Sphere 2),
      F (p, 0) = x ∧
      Nonempty (GlobalNeckCrossSection F subend axial.point axial.length) ∧
      Set.univ ×ˢ Set.Icc (-collarDepth) collarDepth ⊆ F.source ∧
      ∃ hQ : 0 < metricScalarAt g x,
        Nonempty (Metric.Comparison.MetricComparisonOn (fun _ => cyl.metric 0)
          (fun _ => scaleMetric (metricScalarAt g x) hQ g) F
          (Set.univ ×ˢ Set.Icc (-collarDepth) collarDepth)
          {0} (⌈neckPrecision⁻¹⌉₊) neckPrecision)
  ambient_end_isometry : ∃ i, (∀ x ∈ subend i, ∀ y ∈ subend i,
      dist x y = dist (inclusion x) (inclusion y)) ∧
    ∀ x ∈ subend i, dist (x : UniformSpace.Completion W) endpoint =
      dist (inclusion x) ambientEnd


end DifferentialGeometry.Geometry.Neck

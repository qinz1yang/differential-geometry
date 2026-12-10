module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.Homotopy.LoopModel

public section

noncomputable section

open Bundle Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Comparison.Ends

universe u

theorem not_completeSpace_of_nonempty_finiteHorn {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (h : Nonempty (FiniteHorn g)) : ¬ CompleteSpace W := by
  rintro hcomplete
  obtain ⟨H⟩ := h
  let e : UniformSpace.Completion W → W := UniformSpace.Completion.extension id
  have hcoe : ∀ x : W, e (x : UniformSpace.Completion W) = x := fun x =>
    UniformSpace.Completion.extension_coe uniformContinuous_id x
  have hfix : (fun z : UniformSpace.Completion W =>
      ((e z : W) : UniformSpace.Completion W)) = id :=
    DenseRange.equalizer UniformSpace.Completion.denseRange_coe
      ((UniformSpace.Completion.uniformContinuous_coe W).continuous.comp
        (UniformSpace.Completion.continuous_extension (f := id)))
      continuous_id (funext fun x => by simpa using hcoe x)
  exact H.endpoint_missing (e H.endpoint) (congrFun hfix H.endpoint)

theorem not_nonempty_finiteHorn_of_completeSpace {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    [CompleteSpace W]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} :
    ¬ Nonempty (FiniteHorn g) :=
  fun h => not_completeSpace_of_nonempty_finiteHorn h inferInstance

namespace FiniteHorn

theorem exists_axial_metricScalarAt_gt {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : FiniteHorn g) (C : ℝ) :
    ∃ s ∈ Set.Ioc 0 H.axial.length, C < metricScalarAt g (H.axial.point s) := by
  obtain ⟨i, hi⟩ := H.curvature_diverges C
  obtain ⟨d, hd, hdle, htail⟩ := H.cofinal_axial i
  exact ⟨d / 2, ⟨by linarith, by linarith⟩, hi _ (htail _ ⟨by linarith, by linarith⟩)⟩

end FiniteHorn

theorem exists_metricScalarAt_gt_of_nonempty_finiteHorn {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (h : Nonempty (FiniteHorn g)) (C : ℝ) : ∃ x : W, C < metricScalarAt g x := by
  obtain ⟨H⟩ := h
  obtain ⟨s, _hs, hsc⟩ := FiniteHorn.exists_axial_metricScalarAt_gt H C
  exact ⟨H.axial.point s, hsc⟩

theorem exists_metricScalarAt_ne_zero_of_finiteHorn {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : FiniteHorn g) : ∃ x : W, metricScalarAt g x ≠ 0 := by
  obtain ⟨i, hi⟩ := H.curvature_diverges 0
  obtain ⟨d, hd, _hdle, hmem⟩ := H.cofinal_axial i
  exact ⟨H.axial.point (d / 2),
    ne_of_gt (hi _ (hmem (d / 2) ⟨by linarith, by linarith⟩))⟩

theorem not_nonempty_finiteHorn_of_ricciTensor_eq_zero {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W)
    (hric : ∀ x (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      ricciTensor g x v w = 0) :
    ¬ Nonempty (FiniteHorn g) := by
  rintro ⟨H⟩
  obtain ⟨i, hi⟩ := H.curvature_diverges 0
  obtain ⟨d, hd, hdle, htail⟩ := H.cofinal_axial i
  have hs : d / 2 ∈ Set.Ioc (0 : ℝ) d := ⟨by linarith, by linarith⟩
  have hmem : H.axial.point (d / 2) ∈ H.subend i := htail (d / 2) hs
  have hpos : 0 < metricScalarAt g (H.axial.point (d / 2)) := hi _ hmem
  have hzero : metricScalarAt g (H.axial.point (d / 2)) = 0 :=
    metricScalarAt_eq_zero_of_ricciTensor_eq_zero g _ (hric _)
  rw [hzero] at hpos
  exact lt_irrefl 0 hpos

theorem not_nonempty_finiteHorn_euclideanMetric :
    ¬ Nonempty (FiniteHorn (DifferentialGeometry.euclideanMetric (E := ThreeSpace))) :=
  not_nonempty_finiteHorn_of_ricciTensor_eq_zero (DifferentialGeometry.euclideanMetric (E := ThreeSpace))
    (fun x v w => DifferentialGeometry.Geometry.euclideanMetric_ricciTensor x v w)

theorem not_nonempty_finiteHorn_of_compactSpace {W : Type u} [MetricSpace W]
    [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]
    [CompactSpace W]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} :
    ¬ Nonempty (FiniteHorn g) := by
  rintro ⟨H⟩
  obtain ⟨d, hd, -, htail⟩ := H.cofinal_axial 0
  have hne : (Set.univ : Set W).Nonempty := ⟨H.axial.point (d / 2), Set.mem_univ _⟩
  obtain ⟨x, -, hmax⟩ := isCompact_univ.exists_isMaxOn hne
    (metricScalar_smooth g).continuous.continuousOn
  obtain ⟨i, hi⟩ := H.curvature_diverges (metricScalarAt g x)
  obtain ⟨d', hd', -, htail'⟩ := H.cofinal_axial i
  have hs : d' / 2 ∈ Set.Ioc (0 : ℝ) d' := ⟨by linarith, by linarith⟩
  have hlt : metricScalarAt g x < metricScalarAt g (H.axial.point (d' / 2)) :=
    hi _ (htail' (d' / 2) hs)
  have hle : metricScalarAt g (H.axial.point (d' / 2)) ≤ metricScalarAt g x :=
    hmax (Set.mem_univ _)
  linarith

theorem not_nonempty_finiteHorn_roundSphere_three :
    ¬ Nonempty (FiniteHorn (DifferentialGeometry.Geometry.roundMetric
      (E := EuclideanSpace ℝ (Fin 4)) (n := 3))) :=
  not_nonempty_finiteHorn_of_compactSpace

end DifferentialGeometry.Geometry.Comparison.Ends

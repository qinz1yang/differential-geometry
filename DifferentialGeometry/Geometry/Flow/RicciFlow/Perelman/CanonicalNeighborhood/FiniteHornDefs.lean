module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Neck.CylinderReference
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Metric.ConeChart.Defs
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Metric.ConeDistance

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u


variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

attribute [local instance] Comparison.Ends.FiniteHorn.ambientMetric

namespace FiniteHorn

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndGeometry {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : Comparison.Ends.FiniteHorn g) where
  unique_endpoint : (⋂ i, closure ((fun x : W => (x : UniformSpace.Completion W)) '' H.subend i)) =
    {H.endpoint}
  intrinsic_ambient : ∃ i, (∀ x ∈ H.subend i, ∀ y ∈ H.subend i,
    dist x y = dist (H.inclusion x) (H.inclusion y)) ∧
    ∀ x ∈ H.subend i, dist (x : UniformSpace.Completion W) H.endpoint =
      dist (H.inclusion x) H.ambientEnd
  rays : ∃ i, ∀ x ∈ H.subend i, ∃ a : EndRay H.endpoint, a.point a.length = x
  frontier_escape : ∀ w : ℕ → W,
    Filter.Tendsto (fun i => (w i : UniformSpace.Completion W)) Filter.atTop (nhds H.endpoint) →
    ∀ R : ℝ, 0 < R → ∀ᶠ i in Filter.atTop, ∀ z ∈ H.outerFrontier,
      R * dist (w i : UniformSpace.Completion W) H.endpoint < dist (H.inclusion (w i)) z

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.RayApproximation {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : Comparison.Ends.FiniteHorn g)
    (a b : EndRay H.endpoint) (lo hi : Fin 2 → ℝ) where
  targetIndex : ℕ
  armIndex : ℕ
  connectorIndex : ℕ
  target_buffer : closure (H.subend targetIndex) ⊆ H.subend armIndex
  arm_buffer : closure (H.subend armIndex) ⊆ H.subend connectorIndex
  target_mem : (∀ s ∈ Set.Icc (lo 0) (hi 0), a.point s ∈ H.subend targetIndex) ∧
    (∀ t ∈ Set.Icc (lo 1) (hi 1), b.point t ∈ H.subend targetIndex)
  base : ℕ → W
  arm : Fin 2 → ℕ → ℝ → W
  length : Fin 2 → ℕ → ℝ
  length_pos : ∀ k i, 0 < length k i
  arm_smooth : ∀ k i, ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (arm k i) (Set.Icc 0 (length k i))
  arm_mem : ∀ k i s, s ∈ Set.Icc 0 (length k i) → arm k i s ∈ H.subend armIndex
  parameter : Fin 2 → ℕ → ℝ → ℝ
  starts : ∀ k i, arm k i 0 = base i
  minimizing : ∀ k i s, s ∈ Set.Icc 0 (length k i) → ∀ t ∈ Set.Icc 0 (length k i),
    dist (arm k i s) (arm k i t) = |s - t|
  parameter_mono : ∀ k i, MonotoneOn (parameter k i) (Set.Icc (lo k) (hi k))
  parameter_mem : ∀ k i s, s ∈ Set.Icc (lo k) (hi k) → parameter k i s ∈ Set.Icc 0 (length k i)
  connectors : ∀ i, ∀ s ∈ Set.Icc 0 (length 0 i), ∀ t ∈ Set.Icc 0 (length 1 i),
    ∃ c : ℝ → W, c 0 = arm 0 i s ∧
      c 1 = arm 1 i t ∧
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ c (Set.Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, c u ∈ H.subend connectorIndex) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        dist (c u) (c v) = |u - v| *
          dist (arm 0 i s) (arm 1 i t)
  uniform : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in Filter.atTop,
    dist (base i : UniformSpace.Completion W) H.endpoint < eta ∧
    ∀ s ∈ Set.Icc (lo 0) (hi 0), ∀ t ∈ Set.Icc (lo 1) (hi 1),
      |parameter 0 i s - s| < eta ∧ |parameter 1 i t - t| < eta ∧
      dist (arm 0 i (parameter 0 i s)) (a.point s) < eta ∧
      dist (arm 1 i (parameter 1 i t)) (b.point t) < eta ∧
      |dist (arm 0 i (parameter 0 i s)) (arm 1 i (parameter 1 i t)) -
        dist (a.point s) (b.point t)| < eta

end FiniteHorn

def endComparisonAngle {E : UniformSpace.Completion W} (a b : EndRay E) (s t : ℝ) : ℝ :=
  Real.arccos ((s ^ 2 + t ^ 2 - dist (a.point s) (b.point t) ^ 2) / (2 * s * t))

namespace FiniteHorn

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndAngles {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : Comparison.Ends.FiniteHorn g) where
  angle : EndRay H.endpoint → EndRay H.endpoint → ℝ
  range : ∀ a b, angle a b ∈ Set.Icc 0 Real.pi
  limit : ∀ a b, ∀ eta : ℝ, 0 < eta → ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
    ∀ s ∈ Set.Ioc 0 d, ∀ t ∈ Set.Ioc 0 d, |endComparisonAngle a b s t - angle a b| < eta
  monotone : ∀ a b : EndRay H.endpoint, ∃ d : ℝ, 0 < d ∧ d ≤ min a.length b.length ∧
    ∀ s s' t t', 0 < s → s ≤ s' → s' ≤ d → 0 < t → t ≤ t' → t' ≤ d →
      endComparisonAngle a b s' t' ≤ endComparisonAngle a b s t
  self : ∀ a, angle a a = 0
  symm : ∀ a b, angle a b = angle b a
  triangle : ∀ a b c, angle a c ≤ angle a b + angle b c
  quotient : Type u
  [metric : MetricSpace quotient]
  classOf : EndRay H.endpoint → quotient
  onto : Function.Surjective classOf
  distance : ∀ a b, dist (classOf a) (classOf b) = angle a b
  eventual_eq : ∀ a b, a.EventuallyEqual b → classOf a = classOf b

attribute [local instance] Comparison.Ends.FiniteHorn.EndAngles.metric

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.AnnularConvergence {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : Comparison.Ends.FiniteHorn g)
    (angles : Comparison.Ends.FiniteHorn.EndAngles H) (ray : EndRay H.endpoint) (d : ℕ → ℝ) where
  relation : ℝ → ℝ → ℕ → Set ((ℝ × UniformSpace.Completion angles.quotient) × W)
  error : ℝ → ℝ → ℕ → ℝ
  error_pos : ∀ a b i, 0 < error a b i
  error_zero : ∀ a b, 0 < a → a < b → Filter.Tendsto (error a b) Filter.atTop (nhds 0)
  annuli : ∀ a b, 0 < a → a < b → ∀ᶠ i in Filter.atTop,
    IsCompact {w : W | a ≤ dist (w : UniformSpace.Completion W) H.endpoint / d i ∧
      dist (w : UniformSpace.Completion W) H.endpoint / d i ≤ b} ∧
    (∀ x w, (x, w) ∈ relation a b i → x.1 ∈ Set.Icc a b ∧
      dist (w : UniformSpace.Completion W) H.endpoint / d i ∈ Set.Icc a b) ∧
    (∀ x : ℝ × UniformSpace.Completion angles.quotient, x.1 ∈ Set.Icc a b →
      ∃ y w, (y, w) ∈ relation a b i ∧ Metric.coneDistance x y < error a b i) ∧
    (∀ w : W, dist (w : UniformSpace.Completion W) H.endpoint / d i ∈ Set.Icc a b →
      ∃ x z, (x, z) ∈ relation a b i ∧ dist w z / d i < error a b i) ∧
    (∀ x w y z, (x, w) ∈ relation a b i → (y, z) ∈ relation a b i →
      |Metric.coneDistance x y - dist w z / d i| < error a b i) ∧
    (∀ x w, (x, w) ∈ relation a b i →
      |x.1 - dist (w : UniformSpace.Completion W) H.endpoint / d i| < error a b i) ∧
    (a < 1 → 1 < b →
      (((1, (angles.classOf ray : UniformSpace.Completion angles.quotient)), ray.point (d i))) ∈
        relation a b i)

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : Comparison.Ends.FiniteHorn g)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) where
  sphere : ℕ → Sphere 2 → W
  embedding : ∀ i, _root_.Topology.IsEmbedding (sphere i)
  smooth : ∀ i, ContMDiff Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (sphere i)
  diameter_bound : ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in Filter.atTop, ∀ x ∈ Set.range (sphere i),
    dist (ray.point (d i)) x ≤ L / Real.sqrt (metricScalarAt g (ray.point (d i)))
  radial_barrier : ∀ eta : ℝ, 0 < eta → eta < 1 / 10 → ∀ᶠ i in Filter.atTop,
    ∀ c : C(Set.Icc (0 : ℝ) 1, W),
      dist (c ⟨0, by simp⟩ : UniformSpace.Completion W) H.endpoint / d i < 1 - eta →
      1 + eta < dist (c ⟨1, by simp⟩ : UniformSpace.Completion W) H.endpoint / d i →
      ∃ t, c t ∈ Set.range (sphere i)

structure _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.NeckSectionBarrier {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : Comparison.Ends.FiniteHorn g)
    (ray : EndRay H.endpoint) (d : ℕ → ℝ) where
  tube : ℕ → Comparison.Ends.GlobalNeckTube W
  section_diameter : ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in Filter.atTop,
    ∀ x ∈ (tube i).sectionSet (1 / 2),
      dist (ray.point (d i)) x ≤ L / Real.sqrt (metricScalarAt g (ray.point (d i)))
  separates : ∀ eta : ℝ, 0 < eta → eta < 1 / 10 → ∀ᶠ i in Filter.atTop,
    ∀ c : C(Set.Icc (0 : ℝ) 1, W),
      dist (c ⟨0, by simp⟩ : UniformSpace.Completion W) H.endpoint / d i < 1 - eta →
      1 + eta < dist (c ⟨1, by simp⟩ : UniformSpace.Completion W) H.endpoint / d i →
      ∃ t, c t ∈ (tube i).sectionSet (1 / 2)

end FiniteHorn

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

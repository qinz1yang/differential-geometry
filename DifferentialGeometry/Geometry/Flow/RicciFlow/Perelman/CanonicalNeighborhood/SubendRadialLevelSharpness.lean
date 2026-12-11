module

public import DifferentialGeometry.Analysis.Sequences.MultiplicativeDensity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RadialLevelCalibration
public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHornRayLength
public import DifferentialGeometry.Topology.MetricSpace.RadialSet
import all Mathlib.Data.Nat.Find

@[expose] public section


set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ W]

def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.SubendRadialLevelInner (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (rho : ℕ → ℝ) : Prop :=
  (∀ i, 0 < rho i) ∧
    ∀ i, ∀ x : W, dist (x : UniformSpace.Completion W) H.endpoint < rho i → x ∈ H.subend i

def _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.SubendRadialLevelSharpness (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (rho : ℕ → ℝ) : Prop :=
  ∀ i, H.subend i ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint ≤ rho i}

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.not_subendRadialLevelCalibration {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (rho : ℕ → ℝ) : ¬ SubendRadialLevelCalibration g H rho := by
  intro h
  obtain ⟨x, _, hx⟩ := h.2.1 0 H.endpoint (by simpa using h.1 0)
  exact H.endpoint_missing x hx

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subendRadialLevelInner_of_subendRadialLevelCalibration {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {rho : ℕ → ℝ} (h : SubendRadialLevelCalibration g H rho) :
    SubendRadialLevelInner g H rho := by
  refine ⟨h.1, fun i x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := h.2.1 i (x : UniformSpace.Completion W) hx
  rwa [UniformSpace.Completion.coe_inj.mp hyx] at hy

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subendRadialLevelSharpness_of_subendRadialLevelCalibration {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {rho : ℕ → ℝ} (h : SubendRadialLevelCalibration g H rho) :
    SubendRadialLevelSharpness g H rho :=
  fun i x hx => h.2.2.1 i (x : UniformSpace.Completion W) ⟨x, hx, rfl⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialLevelDensity_of_subendRadialLevelCalibration {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {rho : ℕ → ℝ} (h : SubendRadialLevelCalibration g H rho) :
    RadialLevelDensity rho :=
  h.2.2.2

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_subendRadialLevelInner (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) :
    ∃ rho : ℕ → ℝ, SubendRadialLevelInner g H rho := by
  classical
  choose rho hrho hball using fun i => DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finiteHorn_ball_subset_subend g H i
  exact ⟨rho, hrho, hball⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subendRadialNesting_of_inner_sharpness_density {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {rho : ℕ → ℝ} (hinner : SubendRadialLevelInner g H rho)
    (hsharp : SubendRadialLevelSharpness g H rho) (hdense : RadialLevelDensity rho) :
    SubendRadialNesting g H rho := by
  intro e he he10
  filter_upwards [hdense e he he10] with i hi
  obtain ⟨j, hlo, hhi⟩ := hi
  exact ⟨j, fun x hx => hinner.2 j x (lt_of_lt_of_le hx hlo),
    fun x hx => lt_of_le_of_lt (hsharp j hx) hhi⟩

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.subendRadialLevelInner_raySubendScale (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) : SubendRadialLevelInner g H (raySubendScale g H ray) :=
  ⟨fun i => raySubendScale_pos g H ray i,
    fun i _ hx => mem_subend_of_lt_raySubendScale g H ray i hx⟩

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.raySubendScale_mem_Ioc (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) (i : ℕ) :
    raySubendScale g H ray i ∈ Set.Ioc 0 ray.length :=
  ⟨raySubendScale_pos g H ray i, raySubendScale_le_length g H ray i⟩

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.antitone_raySubendScale (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W) (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (ray : Geometry.EndRay H.endpoint) : Antitone (fun i => raySubendScale g H ray i) := by
  intro i j hij
  refine csSup_le (raySubendScale_set_nonempty g H ray j) (fun R hR => ?_)
  have hmono : H.subend j ⊆ H.subend i := antitone_nat_of_succ_le H.nested hij
  exact le_csSup (raySubendScale_set_bddAbove g H ray i)
    ⟨hR.1, fun x hx => hmono (hR.2 x hx)⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialLevelDensity_raySubendScale_of_ratio_tendsto_one {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {ray : Geometry.EndRay H.endpoint}
    (hratio : Filter.Tendsto (fun j : ℕ =>
      raySubendScale g H ray j / raySubendScale g H ray (j + 1)) Filter.atTop (nhds 1)) :
    RadialLevelDensity (raySubendScale g H ray) :=
  radialLevelDensity_of_ratio_tendsto_one (fun i => raySubendScale_pos g H ray i)
    (antitone_raySubendScale g H ray) (tendsto_raySubendScale_zero g H ray) hratio

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rayLength_le_of_subendRadialLevelSharpness {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    {H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g} {rho : ℕ → ℝ} (h : SubendRadialLevelSharpness g H rho) :
    ∀ i, ∀ a : Geometry.EndRay H.endpoint, a.point a.length ∈ H.subend i → a.length ≤ rho i := by
  intro i a ha
  have hthis : dist (a.point a.length : UniformSpace.Completion W) H.endpoint ≤ rho i := h i ha
  rwa [a.radial a.length ⟨a.length_pos, le_rfl⟩] at hthis

theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.exists_hrays_of_endGeometry {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g)
    (endData : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.EndGeometry H) :
    ∃ i₀, ∀ i, i₀ ≤ i → ∀ x ∈ H.subend i,
      ∃ a : Geometry.EndRay H.endpoint, a.point a.length = x := by
  obtain ⟨i₀, hi₀⟩ := endData.rays
  exact ⟨i₀, fun i hi x hx => hi₀ x (antitone_nat_of_succ_le H.nested hi hx)⟩

variable [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_barriers_of_inner_sharpness_density {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W}
    (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint) (rho : ℕ → ℝ)
    (hd : ∀ i, rho i ∈ Set.Ioc 0 ray.length)
    (hzero : Filter.Tendsto rho Filter.atTop (nhds 0))
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (rho i)) * rho i ^ 2)
      Filter.atTop Filter.atTop)
    (hinner : SubendRadialLevelInner g H rho) (hsharp : SubendRadialLevelSharpness g H rho)
    (hdense : RadialLevelDensity rho) : Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray rho) :=
  finite_horn_barriers_of_subendRadialNesting H ray rho hd hzero hlarge
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subendRadialNesting_of_inner_sharpness_density hinner hsharp hdense)

variable [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_barriers_of_raySubendScale_sharpness_density
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (raySubendScale g H ray i)) *
      raySubendScale g H ray i ^ 2) Filter.atTop Filter.atTop)
    (hsharp : SubendRadialLevelSharpness g H (raySubendScale g H ray))
    (hdense : RadialLevelDensity (raySubendScale g H ray)) :
    Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray (raySubendScale g H ray)) :=
  finite_horn_barriers_of_inner_sharpness_density H ray _ (raySubendScale_mem_Ioc g H ray)
    (tendsto_raySubendScale_zero g H ray) hlarge
    (subendRadialLevelInner_raySubendScale g H ray) hsharp hdense

variable [SigmaCompactSpace W] in
theorem _root_.DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.finite_horn_barriers_of_raySubendScale_sharpness_ratio
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel W} (H : DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn g) (ray : Geometry.EndRay H.endpoint)
    (hlarge : Filter.Tendsto (fun i => metricScalarAt g (ray.point (raySubendScale g H ray i)) *
      raySubendScale g H ray i ^ 2) Filter.atTop Filter.atTop)
    (hsharp : SubendRadialLevelSharpness g H (raySubendScale g H ray))
    (hratio : Filter.Tendsto (fun j : ℕ =>
      raySubendScale g H ray j / raySubendScale g H ray (j + 1)) Filter.atTop (nhds 1)) :
    Nonempty (DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn.HornBarriers H ray (raySubendScale g H ray)) :=
  finite_horn_barriers_of_raySubendScale_sharpness_density H ray hlarge hsharp
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.radialLevelDensity_raySubendScale_of_ratio_tendsto_one hratio)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

module

public import DifferentialGeometry.Geometry.Comparison.Ends.FiniteHorn
public import DifferentialGeometry.Geometry.Geodesic.Completion
public import DifferentialGeometry.Topology.MetricSpace.RadialSet

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Neck

universe u

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W]

theorem _root_.DifferentialGeometry.Geometry.Neck.subendRadialLevelSharpness_of_forall_rayLength_le {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    {H : Geometry.Neck.FiniteHorn g} {rho : ℕ → ℝ} {i₀ : ℕ}
    (hrays : ∀ i, i₀ ≤ i → ∀ x ∈ H.subend i,
      ∃ a : Geometry.EndRay H.endpoint, a.point a.length = x)
    (hlen : ∀ i, i₀ ≤ i → ∀ a : Geometry.EndRay H.endpoint, a.point a.length ∈ H.subend i →
      a.length ≤ rho i) :
    ∀ i, i₀ ≤ i → H.subend i ⊆
      {x : W | dist (x : UniformSpace.Completion W) H.endpoint ≤ rho i} := by
  intro i hi x hx
  obtain ⟨a, ha⟩ := hrays i hi x hx
  have hle : a.length ≤ rho i := hlen i hi a (by rwa [ha])
  have hthis : dist (a.point a.length : UniformSpace.Completion W) H.endpoint ≤ rho i := by
    rwa [a.radial a.length ⟨a.length_pos, le_rfl⟩]
  change dist (x : UniformSpace.Completion W) H.endpoint ≤ rho i
  rwa [← ha]

private def _root_.DifferentialGeometry.Geometry.Neck.endRayToRay {E : UniformSpace.Completion W} (a : Geometry.EndRay E) :
    DifferentialGeometry.Topology.Ray E where
  length := a.length
  length_pos := a.length_pos
  point := fun s => (a.point s : UniformSpace.Completion W)
  radial := a.radial

omit [ChartedSpace ThreeSpace W] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ W] in
private theorem _root_.DifferentialGeometry.Geometry.Neck.length_eq_of_ray_point_eq_endRay {E : UniformSpace.Completion W}
    {a : DifferentialGeometry.Topology.Ray E} {b : Geometry.EndRay E}
    (h : a.point a.length = (b.point b.length : UniformSpace.Completion W)) :
    a.length = b.length := by
  have ha := a.radial a.length ⟨a.length_pos, le_rfl⟩
  have hb := b.radial b.length ⟨b.length_pos, le_rfl⟩
  rw [h] at ha
  exact ha.symm.trans hb
theorem _root_.DifferentialGeometry.Geometry.Neck.subend_subset_closedBall_iff_forall_rayLength_le {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel W}
    {H : Geometry.Neck.FiniteHorn g} {i : ℕ} {r : ℝ}
    (hrays : ∀ x ∈ H.subend i, ∃ a : Geometry.EndRay H.endpoint, a.point a.length = x) :
    H.subend i ⊆ {x : W | dist (x : UniformSpace.Completion W) H.endpoint ≤ r} ↔
      ∀ a : Geometry.EndRay H.endpoint, a.point a.length ∈ H.subend i → a.length ≤ r := by
  have hrays' : ∀ y ∈ (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i,
      ∃ a : DifferentialGeometry.Topology.Ray H.endpoint, a.point a.length = y := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨a, ha⟩ := hrays x hx
    exact ⟨endRayToRay a, by
      change (a.point a.length : UniformSpace.Completion W) = (x : UniformSpace.Completion W)
      rw [ha]⟩
  constructor
  · intro h a ha
    have hL : (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i ⊆
        Metric.closedBall H.endpoint r := by
      rintro y ⟨x, hx, rfl⟩
      exact h hx
    have hR := (DifferentialGeometry.Topology.subset_closedBall_iff_forall_rayLength_le
      (S := (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i) hrays').1 hL
    have hgen := hR (endRayToRay a) ⟨a.point a.length, ha, rfl⟩
    simpa only [endRayToRay] using hgen
  · intro h x hx
    have hR : ∀ a : DifferentialGeometry.Topology.Ray H.endpoint,
        a.point a.length ∈ (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i →
          a.length ≤ r := by
      intro a ha
      rcases ha with ⟨y, hy, hay⟩
      obtain ⟨b, hb⟩ := hrays y hy
      have hlen : a.length = b.length :=
        length_eq_of_ray_point_eq_endRay (hay.symm.trans (by rw [hb]))
      rw [hlen]
      exact h b (by rwa [hb])
    have hL := (DifferentialGeometry.Topology.subset_closedBall_iff_forall_rayLength_le
      (S := (fun x : W => (x : UniformSpace.Completion W)) '' H.subend i) hrays').2 hR
    exact hL ⟨x, hx, rfl⟩

end DifferentialGeometry.Geometry.Neck

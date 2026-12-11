module

public import DifferentialGeometry.Geometry.Comparison.Volume.LargeTriggerSeed
public import DifferentialGeometry.Geometry.Metric.Volume.RestrictOpenBall
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume

@[expose] public section

open DifferentialGeometry.Geometry.Comparison

set_option autoImplicit false

noncomputable section
open Set Filter TopologicalSpace MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric
universe u

open scoped TopologicalSpace.Opens

private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : BorelSpace U := ⟨rfl⟩

theorem ballVolume_restrictOpen_of_buffer
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric ThreeModel M) (U : Opens M) (x : U)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsub : riemannianClosedBallOf g (x : M) R ⊆ U) :
    DifferentialGeometry.Geometry.Measure.ballVolume (g.restrictOpen U) x r = DifferentialGeometry.Geometry.Measure.ballVolume g (x : M) r := by
  simpa only [DifferentialGeometry.Geometry.Measure.ballVolume] using
    ballVolume_restrictOpen_of_closedBall_subset g U x hr hrR hsub

theorem seed_volume_on_open_ball (v : ℝ) (hv : 0 < v) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
        (g : SmoothRiemannianMetric ThreeModel M) (p : M) {a b : ℝ},
        0 < b → b ≤ a →
        (∀ q ∈ riemannianBallOf g p a, SectionalBoundedBelowAt g q (-(a ^ 2)⁻¹)) →
        ENNReal.ofReal (v * a ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume g p a →
        ∀ (U : Opens M), (U : Set M) = riemannianBallOf g p (2 * b) →
        ∀ hp : p ∈ U, ∀ ρ : ℝ, 0 < ρ → ρ ≤ b / 16 →
        ∀ x ∈ riemannianClosedBallOf (g.restrictOpen U) ⟨p, hp⟩ ρ,
          ENNReal.ofReal (κ * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (g.restrictOpen U) x ρ := by
  obtain ⟨κ, hκ, hvol⟩ := exists_local_ball_volume_lower_bound_of_volume_test.{u} v hv
  refine ⟨κ, hκ, ?_⟩
  intro M _ _ _ _ _ g p a b hb hba hsec hseed U hU hp ρ hρ hρb x hx
  have ha : 0 < a := hb.trans_le hba
  have hpx : riemannianEDistOf g p (x : M) ≤ ENNReal.ofReal ρ :=
    (riemannianEDistOf_le_restrictOpen g U ⟨p, hp⟩ x).trans hx
  have hρa : ρ < a / 8 := by linarith
  have hpx' : riemannianEDistOf g p (x : M) < ENNReal.ofReal (a / 8) :=
    hpx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hρa)
  have hpp : p ∈ riemannianBallOf g p (a / 8) := by
    change riemannianEDistOf g p p < ENNReal.ofReal (a / 8)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hsub : riemannianClosedBallOf g (x : M) b ⊆ U := by
    intro y hy
    rw [hU]
    calc riemannianEDistOf g p y
        ≤ riemannianEDistOf g p (x : M) + riemannianEDistOf g (x : M) y :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal ρ + ENNReal.ofReal b := add_le_add hpx hy
      _ = ENNReal.ofReal (ρ + b) := (ENNReal.ofReal_add hρ.le hb.le).symm
      _ < ENNReal.ofReal (2 * b) := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  rw [show DifferentialGeometry.Geometry.Measure.ballVolume (g.restrictOpen U) x ρ = DifferentialGeometry.Geometry.Measure.ballVolume g (x : M) ρ by
    simpa only [DifferentialGeometry.Geometry.Measure.ballVolume] using
      ballVolume_restrictOpen_of_closedBall_subset g U x hρ (by linarith : ρ < b) hsub]
  have h := hvol M g p a ha hsec hseed p hpp x hpx' ρ hρ hρa.le
  simpa only [DifferentialGeometry.Geometry.Measure.ballVolume, ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hρ.le] using h

end DifferentialGeometry.Geometry.Metric

module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (∞ : ℕ∞ω) M]
  [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceBallVolume : MeasurableSpace M := borel M

theorem riemannianVolumeMeasure_ball_eq_of_transitive_isometry
    {G : Type*} [Group G] [MulAction G M]
    (g : SmoothRiemannianMetric I M)
    (hiso : ∀ (a : G) (y z : M),
      riemannianEDistOf g (a • y) (a • z) = riemannianEDistOf g y z)
    (hvol : ∀ a : G, MeasurePreserving (fun y : M => a • y)
      (riemannianVolumeMeasure I M g) (riemannianVolumeMeasure I M g))
    (htrans : ∀ p q : M, ∃ a : G, a • p = q)
    (p q : M) (r : ℝ) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p r) =
      riemannianVolumeMeasure I M g (riemannianBallOf g q r) := by
  obtain ⟨a, ha⟩ := htrans p q
  obtain ⟨b, hb⟩ := htrans q p
  have hpreA : (fun y : M => a • y) ⁻¹' riemannianBallOf g q r =
      riemannianBallOf g p r := by
    ext y
    change riemannianEDistOf g q (a • y) < ENNReal.ofReal r ↔
      riemannianEDistOf g p y < ENNReal.ofReal r
    rw [← ha, hiso a p y]
  have hpreB : (fun y : M => b • y) ⁻¹' riemannianBallOf g p r =
      riemannianBallOf g q r := by
    ext y
    change riemannianEDistOf g p (b • y) < ENNReal.ofReal r ↔
      riemannianEDistOf g q y < ENNReal.ofReal r
    rw [← hb, hiso b q y]
  apply le_antisymm
  · rw [← hpreA]
    exact MeasurePreserving.measure_preimage_le (hvol a) _
  · rw [← hpreB]
    exact MeasurePreserving.measure_preimage_le (hvol b) _

end DifferentialGeometry.Geometry.Measure

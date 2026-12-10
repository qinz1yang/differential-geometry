module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
public import DifferentialGeometry.Geometry.Neck.StaticCap
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section
open Set Function Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Manifold.Attachment
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry

open DifferentialGeometry.Geometry.Neck.StaticCap
local instance Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticWindow.quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
local instance Geometry.Flow.RicciFlow.Surgery.StandardCap.CanonicalStaticWindow.quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (RicciFlow.Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k}
  {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}

namespace RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

variable (w : CanonicalStaticInsertionWitness d A hA D m ε)

include w in
theorem accuracy_pos : 0 < ε :=
  ENNReal.ofReal_pos.mp (bot_le.trans_lt w.properties.window_close)

def window : C(standardCapWindow D, InsertionQuotient (inv_pos.mpr d.precision_pos)) :=
  ⟨w.data.windowMap, w.properties.window_embedding.contMDiff.continuous⟩

theorem window_smooth : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ w.window :=
  w.properties.window_embedding

theorem window_tip (hx : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ standardCapWindow D) :
    w.window ⟨0, hx⟩ = w.data.tip :=
  w.properties.window_pointed

def windowMetric : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (standardCapWindow D) :=
  pullbackMetricOfInjectiveLocalDiffeomorph
    (scaleMetric (metricScalarAt g x₀) d.scalar_pos w.data.outMetric)
    w.data.windowMap w.properties.window_local w.properties.window_embedding.isEmbedding.injective

theorem window_inner (x : standardCapWindow D) (V W : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    w.windowMetric.inner x V W = metricScalarAt g x₀ *
      w.data.outMetric.inner (w.window x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel w.window x V)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel w.window x W) := by
  unfold windowMetric
  erw [pullbackMetricOfInjectiveLocalDiffeomorph_inner, scaleMetric_inner]
  rfl

theorem window_closeness :
    metricDerivNormSupOn {x : standardCapWindow D | ‖x.val‖ < D} m w.windowMetric
      (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (standardCapWindow D)) < ε := by
  have h := w.properties.window_close
  change metricDerivENormSupOn
    {x : standardCapWindow D | (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x.val).toReal < D} m
    w.windowMetric (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
      (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal ε at h
  simp only [StandardCap.distance_zero] at h
  have hε : 0 < ε := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  have hb : BddAbove {r : ℝ | ∃ j : ℕ, j ≤ m ∧ ∃ x : standardCapWindow D,
      x ∈ {x : standardCapWindow D | ‖x.val‖ < D} ∧
      metricDerivNorm j w.windowMetric (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) x = r} := by
    refine ⟨ε, ?_⟩
    rintro r ⟨j, hj, x, hx, rfl⟩
    exact (metricDerivNorm_lt_of_sup_lt _ _ _ _ _ h hj hx).le
  rw [metricDerivENormSupOn_eq_ofReal_of_bddAbove _ _ _ _ _ hb] at h
  rw [standardCapMetric_eq_metric]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp h

end RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
end DifferentialGeometry

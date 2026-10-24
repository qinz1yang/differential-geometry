import DifferentialGeometry.Geometry.Connection.Realization.SmoothSectionsLocal
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventData
import DifferentialGeometry.Geometry.Metric.CurveVariation.WeakLength
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.IteratedComponents
import DifferentialGeometry.Geometry.Metric.CurveVariation.Comparison
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.ThreeManifold.EventData
import Mathlib
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.LocalExtension

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

universe u
variable (P : OrientedThreeStage.{u})

private theorem localFrame_euclidean_eq_chartVector (p x : P.Carrier)
    (hx : x ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet)
    (i : Fin 3) :
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).localFrame
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i x = P.chartVector p x i := by
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  change _ = (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).symmL ℝ x _
  rw [Trivialization.symmL_apply _ hx]
  simp [Trivialization.basisAt]

theorem MetricSmoothUpTo.toSmoothMetricFamilyUpTo {g : ℝ → P.Metric} {J : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) :
    SmoothMetricFamilyUpTo (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g J := by
  intro p t ht
  obtain ⟨U, hU, hpU, hUb, V, hV, htV, A, hA, heq⟩ := hg p t ht
  refine ⟨U, hU, hpU, hUb, V, hV, htV, A, hA, ?_⟩
  intro s hs x hx i j
  rw [localFrame_euclidean_eq_chartVector P p x (hUb hx),
    localFrame_euclidean_eq_chartVector P p x (hUb hx)]
  exact heq s hs x hx i j

theorem MetricSmoothUpTo.exists_covariantComponent_extension
    {g : ℝ → P.Metric} {J : Set ℝ} (hg : P.MetricSmoothUpTo g J)
    (gRef : P.Metric) (p : P.Carrier) {t : ℝ} (ht : t ∈ J) (a : ℕ) :
    let e := trivializationAt ThreeSpace (TangentSpace ThreeModel) p
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let frame := e.localFrame b
    let chr := fun x => christoffelSymbolInFrame (leviCivitaConnectionOfMetric gRef)
      frame (e.isLocalFrameOn_localFrame_baseSet ThreeModel 1 b) x
    ∃ U : Set P.Carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ e.baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∃ A : ℝ × P.Carrier → (Fin (2 + a) → Fin 3) → ℝ,
          (∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q => A q n) (V ×ˢ U)) ∧
          ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ n,
            A (s, x) n = iterCovComp (I := ThreeModel) frame chr
              (frameComp0S (metricTensorField (g s)) frame) a x n := by
  intro e b frame chr
  exact SmoothMetricFamily.exists_covariantComponent_extension (I := ThreeModel) b
    (hg.toSmoothMetricFamilyUpTo P) gRef p ht a

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage

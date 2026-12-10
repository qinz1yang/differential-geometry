module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.LocalExtension
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Coordinates.Connection DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (P : OrientedThreeStage.{u})

private theorem localFrame_euclidean_eq_chartVector (p x : P.Carrier)
    (hx : x ∈ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet)
    (i : Fin 3) :
    (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).localFrame
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i x = P.chartVector p x i := by
  rw [Trivialization.localFrame_apply_of_mem_baseSet _ _ hx]
  change _ = (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).symmL ℝ x _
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
    let e := trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let frame := e.localFrame b
    let chr := fun x => christoffelSymbolInFrame (leviCivitaConnection gRef)
      frame (e.isLocalFrameOn_localFrame_baseSet DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 b) x
    ∃ U : Set P.Carrier, IsOpen U ∧ p ∈ U ∧ U ⊆ e.baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
        ∃ A : ℝ × P.Carrier → (Fin (2 + a) → Fin 3) → ℝ,
          (∀ n, ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q => A q n) (V ×ˢ U)) ∧
          ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ n,
            A (s, x) n = iterCovComp (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) frame chr
              (frameComp0S (metricTensorField (g s)) frame) a x n := by
  intro e b frame chr
  exact Convergence.CovariantDerivative.exists_covariantComponent_extension (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) b
    (hg.toSmoothMetricFamilyUpTo P) gRef p ht a

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

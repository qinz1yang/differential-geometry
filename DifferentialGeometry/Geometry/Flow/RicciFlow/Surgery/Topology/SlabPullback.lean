module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness

@[expose] public section

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Metric.Coordinates
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

variable {P : OrientedThreeStage.{u}} {Q : OrientedThreeStage.{v}} {a s : ℝ}

theorem pullback_smoothUpTo
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.Carrier) :
    P.MetricSmoothUpTo
      (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (G.flow.metric t) φ) (Ico a s) := by
  let h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier :=
    fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (G.flow.metric t) φ
  have hj : ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (DifferentialGeometry.Topology.Manifold.Background.ThreeModel.prod 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)) ∞
      (fun q : ℝ × Q.Carrier => (⟨q.2, (G.flow.metric q.1).inner q.2⟩ :
        TotalSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace →L[ℝ] ℝ)
          (fun x => TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x →L[ℝ] ℝ)))
      (Ico a s ×ˢ (Set.univ : Set Q.Carrier)) := G.smoothUpTo.jointContMDiffOn
  have hgram : ∀ (x₀ : P.Carrier) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ) ∞
        (fun q : ℝ × P.Carrier =>
          chartGramMatrix (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (h q.1) x₀ q.2 i j)
        (Ico a s ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace
          (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x₀).baseSet) := by
    intro x₀ i j
    exact DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback
      G.flow.metric (Ico a s) hj h (fun x => φ x) φ.contMDiff
      (fun t _ x v w => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner
        (G.flow.metric t) φ x v w) x₀ i j
  have hjoint := DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on h (Ico a s) hgram
  intro p t ht
  obtain ⟨b, htb, hbs⟩ := exists_between ht.2
  have hab : a < b := ht.1.trans_lt htb
  obtain ⟨U, hU, hpU, hUbase, V, hV, htV, A, hA, hEq⟩ :=
    MetricSmoothUpTo.of_contMDiffOn_Ico P h hab hbs hjoint p t ⟨ht.1, htb.le⟩
  refine ⟨U, hU, hpU, hUbase, V ∩ Iio b, hV.inter isOpen_Iio,
    ⟨htV, htb⟩, A, ?_, ?_⟩
  · intro i j
    exact (hA i j).mono (Set.prod_mono inter_subset_left subset_rfl)
  · intro r hr x hx i j
    exact hEq r ⟨hr.1.1, hr.2.1, hr.1.2.le⟩ x hx i j

def IncomingSlab.pullback
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.Carrier) :
    P.IncomingSlab a s where
  lt := G.lt
  flow := G.flow.pullback φ
  equation := G.equation.pullback G.flow φ
  smoothUpTo := pullback_smoothUpTo G φ

@[simp] theorem IncomingSlab.pullback_flow
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.Carrier) :
    (G.pullback φ).flow = G.flow.pullback φ := rfl

theorem IncomingSlab.pullback_metric
    (G : Q.IncomingSlab a s)
    (φ : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.Carrier) (t : ℝ) :
    (G.pullback φ).flow.metric t =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (G.flow.metric t) φ := rfl

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

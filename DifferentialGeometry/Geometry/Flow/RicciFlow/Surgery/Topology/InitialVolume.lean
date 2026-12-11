module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.InitialVolume
public import DifferentialGeometry.Geometry.Comparison.Volume.PullbackBallVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.History
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification


universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}

theorem riemannianBallOf_volume_eq (A : InitialIdentification P g H)
    (x : P.Carrier) (r : ℝ) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x r) =
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0)
        (riemannianBallOf (H.initialMetric 0) (A.map x) r) := by
  have hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (H.initialMetric 0) A.map = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact A.metric_eq y v w
  simpa only [hmetric] using
    DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross
      (H.initialMetric 0) A.map x r

private theorem riemannianBallOf_volume_lower_bound (A : InitialIdentification P g H)
    {κ ρ : ℝ}
    (hvolume : ∀ x : P.Carrier, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier g (riemannianBallOf g x r)) :
    ∀ x : (H.stage 0).Carrier, ∀ r : ℝ, 0 < r → r ≤ ρ →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0)
          (riemannianBallOf (H.initialMetric 0) x r) := by
  intro x r hr hρ
  obtain ⟨y, rfl⟩ := A.map.surjective x
  exact (hvolume y r hr hρ).trans_eq (A.riemannianBallOf_volume_eq y r)

end DifferentialGeometry.RicciFlow.Surgery.Topology.InitialIdentification

namespace DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

theorem exists_initial_small_ball_volume_lower_bound
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧
      ∀ (H : EventData.ObservedHistory.{u}) (_ : InitialIdentification P g H),
        ∀ x : (H.stage 0).Carrier, ∀ r : ℝ, 0 < r → r ≤ ρ →
          ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0)
              (riemannianBallOf (H.initialMetric 0) x r) := by
  obtain ⟨ρ, κ, hρ, hκ, hvolume⟩ :=
    DifferentialGeometry.Geometry.Comparison.Volume.exists_uniform_small_ball_volume_lower_bound g
  refine ⟨ρ, κ, hρ, hκ, ?_⟩
  intro H A
  apply A.riemannianBallOf_volume_lower_bound
  intro x r hr hrρ
  simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin] using hvolume x r hr hrρ

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

noncomputable section
open Set Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_initial_ball_volume_lower_bound_of_isometry
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ τ ρ κ : ℝ, 0 < τ ∧ 0 < ρ ∧ 0 < κ ∧
      ∀ {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ} (G : Q.IncomingSlab 0 s)
        (φ : P.Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.Carrier),
        (∀ x : P.Carrier, ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          (G.flow.metric 0).inner (φ x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel φ x w) = g.inner x v w) →
        ∀ t ∈ Ico (0 : ℝ) s, t ≤ τ → ∀ x : Q.Carrier,
          ∀ r : ℝ, 0 < r → r ≤ ρ →
            ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
              Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier (G.flow.metric t)
                (riemannianBallOf (G.flow.metric t) x r) := by
  obtain ⟨τ, ρ, κ, hτ, hρ, hκ, hbound⟩ :=
    DifferentialGeometry.RicciFlow.exists_uniform_initial_ball_volume_lower_bound g
  refine ⟨τ, ρ, κ, hτ, hρ, hκ, ?_⟩
  intro Q s G φ hmetric t ht htτ x r hr hrρ
  let S := G.flow.pullback φ
  have hS : IsSolutionOn S _ := G.equation.pullback G.flow φ
  have hinit : S.metric 0 = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    exact hmetric y v w
  have hslab : Icc (0 : ℝ) t ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 s G.lt).carrier :=
    fun u hu => ⟨hu.1, hu.2.trans_lt ht.2⟩
  have hregular : Ioo (0 : ℝ) t ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 s G.lt).regular :=
    fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have hgram := fun (x₀ : P.Carrier) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) =>
    (DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback G.flow.metric (Ico (0 : ℝ) s)
      G.smoothUpTo.jointContMDiffOn S.metric φ φ.contMDiff
      (fun u _ y v w => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner _ φ y v w) x₀ i j).mono
      (_root_.Set.prod_mono hslab subset_rfl)
  obtain ⟨y, rfl⟩ := φ.surjective x
  have hv := hbound S hS hinit hslab hregular hgram t ⟨ht.1, le_rfl⟩ htτ y r hr hrρ
  have hvolume := DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross
    (G.flow.metric t) φ y r
  apply (show ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (S.metric t)
      (riemannianBallOf (S.metric t) y r) from by
      simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin] using hv).trans_eq
  exact hvolume

theorem exists_uniform_initial_ball_volume_lower_bound
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ τ ρ κ : ℝ, 0 < τ ∧ 0 < ρ ∧ 0 < κ ∧
      ∀ {s : ℝ} (G : P.IncomingSlab 0 s), G.flow.metric 0 = g →
        ∀ t ∈ Ico (0 : ℝ) s, t ≤ τ → ∀ x : P.Carrier,
          ∀ r : ℝ, 0 < r → r ≤ ρ →
            ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
              Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier (G.flow.metric t)
                (riemannianBallOf (G.flow.metric t) x r) := by
  obtain ⟨τ, ρ, κ, hτ, hρ, hκ, hbound⟩ :=
    exists_uniform_initial_ball_volume_lower_bound_of_isometry P g
  refine ⟨τ, ρ, κ, hτ, hρ, hκ, ?_⟩
  intro s G hinit
  apply hbound G (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier ∞)
  intro x v w
  change (G.flow.metric 0).inner x
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (id : P.Carrier → P.Carrier) x v)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (id : P.Carrier → P.Carrier) x w) = g.inner x v w
  rw [mfderiv_id, hinit]
  rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

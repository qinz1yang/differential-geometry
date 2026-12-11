module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowPointTimeSlack
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTimeWindowContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SliverForwardComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalWitnessTimeRestrict
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingBaseSliceBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingTracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionDepthInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionMaximalDepth
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitNeckAlternatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionLocalLimitDepthSchedule
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionBoundedCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ParabolicTerminalBallFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalBackwardFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.ReducedVolumeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowAction

open DifferentialGeometry.Analysis.TimeInterval

@[expose] public section

section CrossingBadPointSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.exists_crossing_bad_point_terminal
    (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    {p : CutoffParameters} (records : ∀ i, GeometricCutoffRecord H.toHistory i p)
    {ε C1 C2 qcan τmin θ Dcap θcap ζ ζ' ς : ℝ} {Ctime Cgrad : ℝ≥0}
    (hζ : 0 < ζ) (hζ' : 0 < ζ') (hς : 0 < ς) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico (H.time (Fin.last H.eventCount)) s)
    (hext : ∃ η₀ : ℝ, 0 < η₀ ∧ t₀ + η₀ < s ∧
      G.DerivativeBoundBefore (2 * Ctime) (2 * qcan) (t₀ + η₀))
    (hfail : ¬ ∃ η : ℝ, 0 < η ∧ G.CanonicalBoundsOn ε C1 C2 qcan τmin Ctime Cgrad t₀ η
      fun y t => G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) < θ ∧
        ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t Dcap θcap) :
    ∃ η : ℝ, 0 < η ∧ t₀ + η < s ∧
      G.DerivativeBoundBefore (2 * Ctime) (2 * qcan) (t₀ + η) ∧
      (∀ t ∈ Icc t₀ (t₀ + η), ∀ x : (H.stage (Fin.last H.eventCount)).Carrier,
        G.flow.scalar t x * η ≤ ζ ∧ |G.flow.scalar t x - G.flow.scalar t₀ x| ≤ ζ' ∧
        ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          (G.flow.metric t).inner x v v ≤
            Real.exp 1 * (G.flow.metric t₀).inner x v v ∧
          (G.flow.metric t₀).inner x v v ≤
            Real.exp 1 * (G.flow.metric t).inner x v v) ∧
      (∃ S : ℝ, 0 < S ∧ (∀ i b, ((records i).static b).neck.scale ≤ S) ∧ S * η ≤ ς) ∧
      ∃ (y : (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ),
        H.time (Fin.last H.eventCount) < t ∧ t₀ ≤ t ∧ t < t₀ + η ∧
        qcan < G.flow.scalar t y ∧
        G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) < θ ∧
        ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t Dcap θcap ∧
        ¬ ((τmin ≤ G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) →
              ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε) ∧
            |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤
              Ctime * G.flow.scalar t y ^ 2 ∧
            ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
              |Evolution.Curvature.scalarDifferential G.flow t y v| ≤
                Cgrad * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
                  Real.sqrt ((G.flow.metric t).inner y v v)) := by
  obtain ⟨η₀, hη₀, -, hder⟩ := hext
  obtain ⟨K₀, hK₀⟩ := G.exists_forall_Icc_riemannNorm_le (b := t₀) ht₀.2
  have hK : ∀ x, G.riemannNorm t₀ x ≤ max K₀ 1 :=
    fun x => (hK₀ t₀ ⟨ht₀.1, le_rfl⟩ x).trans (le_max_left _ _)
  obtain ⟨η₁, hη₁, -, hη₁s, hsl⟩ :=
    G.exists_sliver_forward_comparison (lt_max_of_lt_right one_pos) hζ ht₀ hK
  obtain ⟨δ, hδ, -, hclose⟩ := G.exists_forall_Icc_scalar_riemannNorm_metric_close ht₀ hζ'
  obtain ⟨S, hS, hSle⟩ := H.exists_forall_neck_scale_le records
  let η : ℝ := min (min η₀ η₁) (min δ (ς / S))
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hηS : η ≤ ς / S := (min_le_right _ _).trans (min_le_right _ _)
  have hηpos : 0 < η := lt_min (lt_min hη₀ hη₁) (lt_min hδ (div_pos hς hS))
  refine ⟨η, hηpos, by linarith only [hηη₁, hη₁s],
    G.derivativeBoundBefore_mono (by linarith only [hηη₀]) hder,
    fun t ht x => ?_, ⟨S, hS, hSle, ?_⟩, ?_⟩
  · have ht₁ : t ∈ Icc t₀ (t₀ + η₁) := ⟨ht.1, ht.2.trans (by linarith only [ht.2, hηη₁])⟩
    obtain ⟨-, hR, hmet, -⟩ := hsl t ht₁
    refine ⟨?_, ?_, fun v => hmet x v⟩
    · obtain ⟨-, hRη⟩ := hR x
      rcases le_total 0 (G.flow.scalar t x) with h0 | h0
      · exact (mul_le_mul_of_nonneg_left hηη₁ h0).trans hRη
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 hηpos.le).trans hζ.le
    · have hmax : max (H.time (Fin.last H.eventCount)) (t₀ - δ) ≤ t₀ :=
        max_le ht₀.1 (by linarith only [hδ])
      exact (hclose t ⟨hmax.trans ht.1, by linarith only [ht.2, hηδ]⟩ t₀
        ⟨hmax, by linarith only [hδ]⟩ x).1
  · have := (le_div_iff₀ hS).mp hηS
    linarith only [this]
  · have hnot : ¬ G.CanonicalBoundsOn ε C1 C2 qcan τmin Ctime Cgrad t₀ η
        fun y t => G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) < θ ∧
          ¬ H.CapWindowPoint records (Fin.last H.eventCount) y t Dcap θcap :=
      fun hb => hfail ⟨η, hηpos, hb⟩
    simp only [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.CanonicalBoundsOn, not_forall, exists_prop] at hnot
    obtain ⟨y, t, hat, ht0, htη, -, hR, ⟨hθ, hcwp⟩, hbad⟩ := hnot
    exact ⟨y, t, hat, ht0, htη, hR, hθ, hcwp, hbad⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end CrossingBadPointSource

section CrossingClauseTransportSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem canonical_clauses_of_base_eq {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D D' : RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hbase : S = F)
    (hD : D.carrier ⊆ D'.carrier) {ε C1 C2 τ a t : ℝ} {Ctime Cgrad : ℝ≥0} {x : M}
    (hwit : τ ≤ S.scalar t x * (t - a) →
      ∃ W : CanonicalWitness S D ε C1 C2 x t, W.capTubeHasNeckChart ε)
    (hder : |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ Ctime * S.scalar t x ^ 2)
    (hgrad : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      |Evolution.Curvature.scalarDifferential S t x v| ≤
        Cgrad * S.scalar t x * Real.sqrt (S.scalar t x) *
          Real.sqrt ((S.metric t).inner x v v)) :
    (τ ≤ F.scalar t x * (t - a) →
        ∃ W : CanonicalWitness F D' ε C1 C2 x t, W.capTubeHasNeckChart ε) ∧
      |derivWithin (fun v => F.scalar v x) (Iic t) t| ≤ Ctime * F.scalar t x ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        |Evolution.Curvature.scalarDifferential F t x v| ≤
          Cgrad * F.scalar t x * Real.sqrt (F.scalar t x) *
            Real.sqrt ((F.metric t).inner x v v) := by
  obtain ⟨b⟩ := F
  subst hbase
  refine ⟨fun hage => ?_, hder, hgrad⟩
  obtain ⟨W, hW⟩ := hwit hage
  exact ⟨W.timeRestrict hD, hW.timeRestrict hD⟩

private theorem canonical_clauses_upgrade {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {D : RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    {ε C C1 C2 τ₀ τmin a t : ℝ} {Ctime Cgrad : ℝ≥0} {x : M} (h1 : C ≤ C1) (h2 : C ≤ C2)
    (h3 : C ≤ Ctime) (h4 : C ≤ Cgrad) (hτ : τ₀ ≤ τmin)
    (hwit : τ₀ ≤ S.scalar t x * (t - a) →
      ∃ W : CanonicalWitness S D ε C C x t, W.capTubeHasNeckChart ε)
    (hder : |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ C * S.scalar t x ^ 2)
    (hgrad : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
      |Evolution.Curvature.scalarDifferential S t x v| ≤
        C * S.scalar t x * Real.sqrt (S.scalar t x) *
          Real.sqrt ((S.metric t).inner x v v)) :
    (τmin ≤ S.scalar t x * (t - a) →
        ∃ W : CanonicalWitness S D ε C1 C2 x t, W.capTubeHasNeckChart ε) ∧
      |derivWithin (fun v => S.scalar v x) (Iic t) t| ≤ Ctime * S.scalar t x ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        |Evolution.Curvature.scalarDifferential S t x v| ≤
          Cgrad * S.scalar t x * Real.sqrt (S.scalar t x) *
            Real.sqrt ((S.metric t).inner x v v) := by
  refine ⟨fun hage => ?_, hder.trans (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)),
    fun v => (hgrad v).trans ?_⟩
  · obtain ⟨W, hW⟩ := hwit (hτ.trans hage)
    exact ⟨W.enlargeConstants h1 h2, hW.enlarge_constants h1 h2⟩
  · have hnn : 0 ≤ S.scalar t x * Real.sqrt (S.scalar t x) *
        Real.sqrt ((S.metric t).inner x v v) := by
      refine mul_nonneg ?_ (Real.sqrt_nonneg _)
      rcases le_total 0 (S.scalar t x) with hR | hR
      · exact mul_nonneg hR (Real.sqrt_nonneg _)
      · rw [Real.sqrt_eq_zero'.mpr hR, mul_zero]
    calc C * S.scalar t x * Real.sqrt (S.scalar t x) * Real.sqrt ((S.metric t).inner x v v)
        = C * (S.scalar t x * Real.sqrt (S.scalar t x) *
          Real.sqrt ((S.metric t).inner x v v)) := by ring
      _ ≤ Cgrad * (S.scalar t x * Real.sqrt (S.scalar t x) *
          Real.sqrt ((S.metric t).inner x v v)) := mul_le_mul_of_nonneg_right h4 hnn
      _ = _ := by ring

private theorem canonical_clauses_of_closedPrefixAt {K : EventData.ObservedHistory.{u}}
    {τ : Icc (0 : ℝ) K.horizon} (hlt : K.time (K.activeStage τ) < τ)
    (k : Fin (K.eventCount + 1)) (hk : K.activeStage τ = k) {D : RealTimeInterval}
    (F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := (K.stage k).Carrier))
    (hF : ∀ v, F.metric v = K.stageMetric k v) (hD : Icc (K.time k) (τ : ℝ) ⊆ D.carrier)
    (ŷ : (K.stage (K.activeStage τ)).Carrier) (y : (K.stage k).Carrier) (hy : HEq ŷ y)
    {ε C1 C2 τmin : ℝ} {Ctime Cgrad : ℝ≥0}
    (hwit : τmin ≤ (K.closedPrefixAt τ hlt).flow.scalar τ ŷ *
        ((τ : ℝ) - K.time (K.activeStage τ)) →
      ∃ W : CanonicalWitness (K.closedPrefixAt τ hlt).flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed _ _ (K.closedPrefixAt τ hlt).lt.le) ε C1 C2 ŷ τ,
        W.capTubeHasNeckChart ε)
    (hder : |derivWithin (fun v => (K.closedPrefixAt τ hlt).flow.scalar v ŷ) (Iic (τ : ℝ)) τ| ≤
      Ctime * (K.closedPrefixAt τ hlt).flow.scalar τ ŷ ^ 2)
    (hgrad : ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ŷ,
      |Evolution.Curvature.scalarDifferential (K.closedPrefixAt τ hlt).flow τ ŷ v| ≤
        Cgrad * (K.closedPrefixAt τ hlt).flow.scalar τ ŷ *
          Real.sqrt ((K.closedPrefixAt τ hlt).flow.scalar τ ŷ) *
          Real.sqrt (((K.closedPrefixAt τ hlt).flow.metric τ).inner ŷ v v)) :
    (τmin ≤ F.scalar τ y * ((τ : ℝ) - K.time k) →
        ∃ W : CanonicalWitness F D ε C1 C2 y τ, W.capTubeHasNeckChart ε) ∧
      |derivWithin (fun v => F.scalar v y) (Iic (τ : ℝ)) τ| ≤ Ctime * F.scalar τ y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential F τ y v| ≤
          Cgrad * F.scalar τ y * Real.sqrt (F.scalar τ y) *
            Real.sqrt ((F.metric τ).inner y v v) := by
  subst hk
  cases hy
  have hbase : (K.closedPrefixAt τ hlt).flow = F := by
    change DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.mk _ = DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.mk _
    congr 1
    funext v
    rw [K.closedPrefixAt_metric τ hlt v, hF v]
  exact canonical_clauses_of_base_eq _ F hbase hD hwit hder hgrad

theorem RetainedCoreHistory.canonical_clauses_of_extendAt
    (H : RetainedCoreHistory.{u}) (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (ŷ : ((H.extendAt hend G hG hat hts).toHistory.stageAt
      (H.extendAtTime hend G hG hat hts)).Carrier) (hy : HEq ŷ y)
    (hlt : (H.extendAt hend G hG hat hts).toHistory.time
      ((H.extendAt hend G hG hat hts).toHistory.activeStage (H.extendAtTime hend G hG hat hts)) <
        (H.extendAtTime hend G hG hat hts : ℝ))
    {ε C C1 C2 τ₀ τmin : ℝ} {Ctime Cgrad : ℝ≥0} (h1 : C ≤ C1) (h2 : C ≤ C2)
    (h3 : C ≤ Ctime) (h4 : C ≤ Cgrad) (hτ : τ₀ ≤ τmin) :
    (τ₀ ≤ ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
          (H.extendAtTime hend G hG hat hts) hlt).flow.scalar t ŷ *
        (t - (H.extendAt hend G hG hat hts).toHistory.time
          ((H.extendAt hend G hG hat hts).toHistory.activeStage
            (H.extendAtTime hend G hG hat hts))) →
      ∃ W : CanonicalWitness ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
          (H.extendAtTime hend G hG hat hts) hlt).flow
          (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed _ _ ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
            (H.extendAtTime hend G hG hat hts) hlt).lt.le) ε C C ŷ t,
        W.capTubeHasNeckChart ε) →
    |derivWithin (fun v => ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
        (H.extendAtTime hend G hG hat hts) hlt).flow.scalar v ŷ) (Iic t) t| ≤
      C * ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
        (H.extendAtTime hend G hG hat hts) hlt).flow.scalar t ŷ ^ 2 →
    (∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ŷ,
      |Evolution.Curvature.scalarDifferential
          ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
            (H.extendAtTime hend G hG hat hts) hlt).flow t ŷ v| ≤
        C * ((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
            (H.extendAtTime hend G hG hat hts) hlt).flow.scalar t ŷ *
          Real.sqrt (((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
            (H.extendAtTime hend G hG hat hts) hlt).flow.scalar t ŷ) *
          Real.sqrt ((((H.extendAt hend G hG hat hts).toHistory.closedPrefixAt
            (H.extendAtTime hend G hG hat hts) hlt).flow.metric t).inner ŷ v v)) →
    (τmin ≤ G.flow.scalar t y * (t - H.time (Fin.last H.eventCount)) →
        ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ε C1 C2 y t, W.capTubeHasNeckChart ε) ∧
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y,
        |Evolution.Curvature.scalarDifferential G.flow t y v| ≤
          Cgrad * G.flow.scalar t y * Real.sqrt (G.flow.scalar t y) *
            Real.sqrt ((G.flow.metric t).inner y v v) := by
  intro hwit hder hgrad
  obtain ⟨hwit', hder', hgrad'⟩ :=
    canonical_clauses_upgrade _ h1 h2 h3 h4 hτ hwit hder hgrad
  have hk := H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
    (H.extendAtTime hend G hG hat hts) hat.le
  exact canonical_clauses_of_closedPrefixAt (D := (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt)) hlt (Fin.last H.eventCount) hk G.flow
    (fun v => (H.stageMetric_extendHorizon_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      hat v).symm)
    (fun v hv => ⟨hv.1, hv.2.trans_lt hts⟩) ŷ y hy hwit' hder' hgrad'

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end CrossingClauseTransportSource

section CrossingTimeZeroBoundSource

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem scalar_ball_bound_extendAt_iff (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (ŷ : ((H.extendAt hend G hG hat hts).toHistory.stageAt
      (H.extendAtTime hend G hG hat hts)).Carrier) (hŷ : HEq ŷ y) (ρ M : ℝ) :
    (∀ x ∈ riemannianBallOf ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) ŷ ρ,
      metricScalarAt ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage
          (H.extendAtTime hend G hG hat hts)) (H.extendAtTime hend G hG hat hts)) x ≤ M) ↔
      ∀ x ∈ riemannianBallOf (G.flow.metric t) y ρ, G.flow.scalar t x ≤ M := by
  let τ := H.extendAtTime hend G hG hat hts
  let g : ∀ k : Fin (H.eventCount + 1), (H.stage k).Metric :=
    fun k => (H.extendAt hend G hG hat hts).toHistory.stageMetric k τ
  let P : Fin (H.eventCount + 1) → Prop := fun k =>
    ∀ z : (H.stage k).Carrier, HEq z y →
      ((∀ x ∈ riemannianBallOf (g k) z ρ, metricScalarAt (g k) x ≤ M) ↔
        ∀ x ∈ riemannianBallOf (G.flow.metric t) y ρ, G.flow.scalar t x ≤ M)
  have hlast : (H.extendAt hend G hG hat hts).toHistory.activeStage τ =
      Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      τ hat.le
  have hmet : g (Fin.last H.eventCount) = G.flow.metric t :=
    H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
      ⟨hat.le, le_rfl⟩
  have hbound : P (Fin.last H.eventCount) := by
    intro z hz
    obtain rfl := eq_of_heq hz
    rw [hmet]
    rfl
  exact (Eq.mpr (congrArg P hlast) hbound) ŷ hŷ

variable {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
  {B ε C1 C2 τmin θ κ C1s C2s Cs : ℝ} {Ctime Cgrad : ℝ≥0} {phi : ℝ → ℝ}
  {D θcap qcan qs η t₀ t s : ℕ → ℝ} {p₀ p : ℕ → CutoffParameters} {δb ρb : ℕ → ℝ}
  {H : ℕ → RetainedCoreHistory.{u}}
  {records : ∀ n i, GeometricCutoffRecord (H n).toHistory i (p n)}
  {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
    ((H n).time (Fin.last (H n).eventCount)) (s n)}
  {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
  (hε : 0 < ε) (hεcone : ε ≤ coneAccuracy)
  (hκ : 0 < κ) (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (hθ : 0 < θ)
  (hCs : 1 ≤ Cs) (hCt : 0 < Ctime)
  (hH : ∀ n, (H n).InCutoffClass (P₀ := P₀) g₀ B (p₀ n) (δb n) (ρb n))
  (hG : ∀ n, (H n).IsContinuationSlab B (Fin.last (H n).eventCount) (G n))
  (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n))
  (hq : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n ∧ qcan n ≤ qs n ∧ qs n ≤ Cs * qcan n)
  (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
    D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
  (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale)
  (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
  (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
    Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
  (hslabs : ∀ n,
    (H n).EventSlabsCanonical ε C1 C2 (qcan n) τmin (Fin.last (H n).eventCount) ∧
    (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount) ∧
    (H n).EventSlabsGradient Cgrad (qcan n) (Fin.last (H n).eventCount) ∧
    (H n).EventSlabsSpatiallyCanonical ε C1s C2s (qs n) (Fin.last (H n).eventCount) ∧
    (H n).NoncollapsedBefore κ ε ((H n).time (Fin.last (H n).eventCount)))
  (hbefore : ∀ n, t₀ n ∈ Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∧
    (G n).CanonicalBefore ε C1 C2 (qcan n) τmin (t₀ n) ∧
    (G n).DerivativeBoundBefore Ctime (qcan n) (t₀ n) ∧
    (G n).GradientBoundBefore Cgrad (qcan n) (t₀ n) ∧
    (G n).SpatiallyCanonicalBefore ε C1s C2s (qs n) (t₀ n) ∧
    (H n).TerminalNoncollapsedBefore (hH n).2.1 (G n) (hG n).2 κ ε (t₀ n))
  (hsliver : ∀ n, 0 < η n ∧ t₀ n + η n < s n ∧
    (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t₀ n + η n) ∧
    (∀ t' ∈ Icc (t₀ n) (t₀ n + η n), ∀ x, (G n).flow.scalar t' x * η n ≤ 1 / ((n : ℝ) + 1) ∧
      |(G n).flow.scalar t' x - (G n).flow.scalar (t₀ n) x| ≤ qcan n / 4 ∧
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        ((G n).flow.metric t').inner x v v ≤
          Real.exp 1 * ((G n).flow.metric (t₀ n)).inner x v v ∧
        ((G n).flow.metric (t₀ n)).inner x v v ≤
          Real.exp 1 * ((G n).flow.metric t').inner x v v) ∧
    ∀ i b, ((records n i).static b).neck.scale * η n ≤ 1 / ((n : ℝ) + 2))
  (hbad : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n ∧ t₀ n ≤ t n ∧
    t n < t₀ n + η n ∧ qcan n < (G n).flow.scalar (t n) (y n) ∧
    (G n).flow.scalar (t n) (y n) * (t n - (H n).time (Fin.last (H n).eventCount)) < θ ∧
    ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n) (D n) (θcap n))

include hphi hH hG hrec hq hpar hscale hθcap hpinch hslabs hsliver hbad in
theorem exists_eventually_isTracedRegion_extendAt_of_scalar_le_on_ball {A T Q : ℝ}
    (hA : 0 < A) (hT : 0 < T) (hQ : 2 ≤ Q) (hstep : 4 * (Ctime : ℝ) * Q * T ≤ 1) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ ŷ : ∀ n, (((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
          ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.stageAt
          ((H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
            ((hbad n).2.2.1.trans (hsliver n).2.1))).Carrier,
      (∀ n, HEq (ŷ n) (y n)) → ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n)) →
        ((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
          ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.isTracedRegion
          ((H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
            ((hbad n).2.2.1.trans (hsliver n).2.1)) (ŷ n)
          (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))
          (T / (G n).flow.scalar (t n) (y n)) (K₀ * (G n).flow.scalar (t n) (y n)) := by
  obtain ⟨K₀, hK₀, hev⟩ :=
    exists_eventually_isTracedRegion_extendAt_of_scalar_le_along_traces hphi (fun n => (hH n).1)
      (fun n => (hH n).2.1) (fun n => (hG n).2) hrec (fun n => (hq n).1) hpar hscale hθcap hpinch
      (fun n => (hslabs n).2.1) (fun n => (hbad n).1)
      (fun n => (hbad n).2.2.1.trans (hsliver n).2.1)
      (fun n => (G n).derivativeBoundBefore_mono (hbad n).2.2.1.le (hsliver n).2.2.1)
      (fun n => (hbad n).2.2.2.1) (fun n => (hbad n).2.2.2.2.2)
      (A := A) (T := T) (Q := Q) hA hT (by linarith)
  have hRt := tendsto_scalar_mul_time_atTop_of_inCutoffClass (B := fun _ => B) hH G
    (fun n => (hG n).2) y (fun n => ⟨(hbad n).1.le, (hbad n).2.2.1.trans (hsliver n).2.1⟩)
    (tendsto_scalar_at_bad_point_atTop hq hbad)
  refine ⟨K₀, hK₀, fun ŷ hŷ => ?_⟩
  filter_upwards [hev, hRt.eventually_gt_atTop T] with n hn hRtn hQn
  have hR0 : 0 < (G n).flow.scalar (t n) (y n) :=
    (lt_of_lt_of_le (by positivity) (hq n).1).trans (hbad n).2.2.2.1
  have hut0 : 0 ≤ t n - T / (G n).flow.scalar (t n) (y n) := by
    rw [sub_nonneg, div_le_iff₀ hR0]
    linarith
  let uu : Icc (0 : ℝ) ((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
      ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.horizon :=
    ⟨t n - T / (G n).flow.scalar (t n) (y n), hut0,
      show t n - T / (G n).flow.scalar (t n) (y n) ≤ t n from sub_le_self _ (div_pos hT hR0).le⟩
  refine hn (ŷ n) (hŷ n) uu rfl ?_
  have hdin := (H n).derivativeBound_inputs_extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
    ((hbad n).2.2.1.trans (hsliver n).2.1)
    (by linarith [(hq n).1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (hslabs n).2.1
    ((G n).derivativeBoundBefore_mono (hbad n).2.2.1.le (hsliver n).2.2.1)
  have hball := (RetainedCoreHistory.scalar_ball_bound_extendAt_iff (H n) (hH n).2.1 (G n)
    (hG n).2 (hbad n).1 ((hbad n).2.2.1.trans (hsliver n).2.1) (y n) (ŷ n) (hŷ n)
    (A / Real.sqrt ((G n).flow.scalar (t n) (y n))) (Q * (G n).flow.scalar (t n) (y n))).mpr hQn
  have hstep' : 2 * ((2 * Ctime : ℝ≥0) : ℝ) * Q * T ≤ 1 := by
    push_cast
    linarith
  have hut : uu ≤ (H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
      ((hbad n).2.2.1.trans (hsliver n).2.1) :=
    show t n - T / (G n).flow.scalar (t n) (y n) ≤ t n from sub_le_self _ (div_pos hT hR0).le
  exact RetainedCoreHistory.scalar_le_two_mul_along_backward_traces_of_scalar_le_on_ball
    ((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1 ((hbad n).2.2.1.trans (hsliver n).2.1))
    (Ctime := 2 * Ctime) (qcan := 2 * qcan n) hR0 (by linarith) hstep' rfl hut hdin.1 hdin.2.1
    hdin.2.2 (by nlinarith [(hbad n).2.2.2.1]) (ŷ n) hball

include hε hεcone hκ hphi hCs hH hG hrec hq hpar hscale hθcap hpinch hslabs hbefore hsliver
  hbad in
theorem exists_depth_schedule_isTracedRegion_extendAt :
    ∃ τs : ℕ → ℝ, (∀ k, 0 < τs k) ∧ (∀ k, τs k ≤ 1 / 8) ∧
      ∀ ŷ : ∀ n, (((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
          ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.stageAt
          ((H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
            ((hbad n).2.2.1.trans (hsliver n).2.1))).Carrier,
      (∀ n, HEq (ŷ n) (y n)) → ∀ k : ℕ, ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ n in atTop,
        ((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
          ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.isTracedRegion
          ((H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
            ((hbad n).2.2.1.trans (hsliver n).2.1)) (ŷ n)
          (((k + 3 : ℕ) : ℝ) / Real.sqrt ((G n).flow.scalar (t n) (y n)))
          (τs k / (G n).flow.scalar (t n) (y n)) (K₀ * (G n).flow.scalar (t n) (y n)) := by
  choose Q hQ1 hQev using fun k : ℕ =>
    eventually_scalar_le_on_normalized_ball_at_base hε hεcone hκ hphi hCs hH hG hrec hq hpar
      hθcap hpinch hslabs hbefore hsliver hbad ((k + 3 : ℕ) : ℝ) (by positivity)
  have hC0 : (0 : ℝ) ≤ Ctime := Ctime.coe_nonneg
  refine ⟨fun k => 1 / (4 * ((Ctime : ℝ) + 1) * max (Q k) 2), fun k => by positivity,
    fun k => ?_, fun ŷ hŷ k => ?_⟩
  · have h2 := le_max_right (Q k) 2
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hQ2 := le_max_right (Q k) 2
  have hstep : 4 * (Ctime : ℝ) * max (Q k) 2 *
      (1 / (4 * ((Ctime : ℝ) + 1) * max (Q k) 2)) ≤ 1 := by
    rw [show 4 * (Ctime : ℝ) * max (Q k) 2 * (1 / (4 * ((Ctime : ℝ) + 1) * max (Q k) 2)) =
      (Ctime : ℝ) / ((Ctime : ℝ) + 1) by field_simp]
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨K₀, hK₀, hev⟩ := exists_eventually_isTracedRegion_extendAt_of_scalar_le_on_ball hphi hH
    hG hrec hq hpar hscale hθcap hpinch hslabs hsliver hbad (A := ((k + 3 : ℕ) : ℝ))
    (by positivity) (by positivity) hQ2 hstep
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hev ŷ hŷ, hQev k] with n hn hQn
  exact hn fun z hz => (hQn z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    ((lt_of_lt_of_le (by positivity) (hq n).1).trans (hbad n).2.2.2.1).le)

include hε hεcone hκ hphi hCs hH hG hrec hq hpar hscale hθcap hpinch hslabs hbefore hsliver
  hbad in
theorem exists_subseq_scalar_le_on_normalized_balls_at_base
    (hεX : ε ≤ crossingNeckAccuracy.{u}) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ z ∈ riemannianBallOf ((G (σ (ψ i))).flow.metric (t (σ (ψ i)))) (y (σ (ψ i)))
          (A / Real.sqrt ((G (σ (ψ i))).flow.scalar (t (σ (ψ i))) (y (σ (ψ i))))),
        (G (σ (ψ i))).flow.scalar (t (σ (ψ i))) z ≤
          C₀ * (G (σ (ψ i))).flow.scalar (t (σ (ψ i))) (y (σ (ψ i))) := by
  have hRpos : ∀ n, 0 < (G n).flow.scalar (t n) (y n) := fun n =>
    (lt_of_lt_of_le (by positivity) (hq n).1).trans (hbad n).2.2.2.1
  have hlast : ∀ n, ((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
      ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.activeStage
      ((H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
        ((hbad n).2.2.1.trans (hsliver n).2.1)) = Fin.last (H n).eventCount := fun n =>
    (H n).activeStage_extendHorizon_eq_last ((hH n).2.1 ▸ (hbad n).1.le)
      ((G n).closedPrefix (t n) (hbad n).1 ((hbad n).2.2.1.trans (hsliver n).2.1)) (hG n).2 _
      (hbad n).1.le
  let ŷ : ∀ n, (((H n).extendAt (hH n).2.1 (G n) (hG n).2 (hbad n).1
      ((hbad n).2.2.1.trans (hsliver n).2.1)).toHistory.stageAt
      ((H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
        ((hbad n).2.2.1.trans (hsliver n).2.1))).Carrier := fun n =>
    cast (congrArg (fun k => ((H n).stage k).Carrier) (hlast n).symm) (y n)
  have hŷ : ∀ n, HEq (ŷ n) (y n) := fun n => cast_heq _ _
  obtain ⟨τs, hτs, hτs8, htr⟩ := exists_depth_schedule_isTracedRegion_extendAt hε hεcone hκ hphi
    hCs hH hG hrec hq hpar hscale hθcap hpinch hslabs hbefore hsliver hbad
  have hRσ : Tendsto (fun m => (G (σ m)).flow.scalar (t (σ m)) (y (σ m))) atTop atTop :=
    (tendsto_scalar_at_bad_point_atTop hq hbad).comp hσ.tendsto_atTop
  have hgap : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * (t n - t₀ n)) atTop (𝓝 0) := by
    have hup : ∀ n, (G n).flow.scalar (t n) (y n) * (t n - t₀ n) ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have h1 := ((hsliver n).2.2.2.1 (t n) ⟨(hbad n).2.1, (hbad n).2.2.1.le⟩ (y n)).1
      have hgap : t n - t₀ n ≤ η n := by linarith [(hbad n).2.2.1]
      exact (mul_le_mul_of_nonneg_left hgap (hRpos n).le).trans h1
    have hlow : ∀ n, 0 ≤ (G n).flow.scalar (t n) (y n) * (t n - t₀ n) := fun n =>
      mul_nonneg (hRpos n).le (sub_nonneg.mpr (hbad n).2.1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat hlow hup
  obtain ⟨ψ, hψ, C₀, hC₀, hball⟩ :=
    EventData.ObservedHistory.exists_subseq_scalar_le_on_normalized_balls_of_depth_schedule
      (fun m => ((H (σ m)).extendAt (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1
        ((hbad (σ m)).2.2.1.trans (hsliver (σ m)).2.1)).toHistory)
      (fun m => (H (σ m)).extendAtTime (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1
        ((hbad (σ m)).2.2.1.trans (hsliver (σ m)).2.1))
      (fun m => ŷ (σ m)) (fun m => (G (σ m)).flow.scalar (t (σ m)) (y (σ m)))
      (fun m => hRpos (σ m)) hRσ τs hτs (fun k => (hτs8 k).trans (by norm_num))
      (fun k => (htr ŷ hŷ k).imp fun _ hK => ⟨hK.1, hσ.tendsto_atTop.eventually hK.2⟩)
      hκ hε (t₀ := fun m => t₀ (σ m)) (hgap.comp hσ.tendsto_atTop)
      (fun m v p r hv hr hb => (H (σ m)).volume_ge_extendAt_of_terminalNoncollapsedBefore
        (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1
        ((hbad (σ m)).2.2.1.trans (hsliver (σ m)).2.1) (hslabs (σ m)).2.2.2.2
        (hbefore (σ m)).2.2.2.2.2 v p r hv hr hb) hphi
      (fun m v _ x => (H (σ m)).curvatureOperatorLowerBoundAt_extendAt_of_pinched
        (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1
        ((hbad (σ m)).2.2.1.trans (hsliver (σ m)).2.1) (hpinch (σ m)).1 (hpinch (σ m)).2 v x)
      hε hεX (Cq := Cs) (qs := fun m => qs (σ m))
      (fun m => ((hq (σ m)).2.2.trans (mul_le_mul_of_nonneg_left (hbad (σ m)).2.2.2.1.le
        (by linarith))).trans_eq (mul_comm _ _))
      (fun m v hv hvk p hpq => (H (σ m)).exists_spatialCanonicalWitness_extendAt_of_before
        (hH (σ m)).2.1 (G (σ m)) (hG (σ m)).2 (hbad (σ m)).1
        ((hbad (σ m)).2.2.1.trans (hsliver (σ m)).2.1) (hslabs (σ m)).2.2.2.1
        (hbefore (σ m)).2.2.2.2.1 v hv hvk p hpq)
  refine ⟨ψ, hψ, C₀, hC₀, fun A hA => ?_⟩
  filter_upwards [hball A hA] with i hi
  exact (RetainedCoreHistory.scalar_ball_bound_extendAt_iff (H (σ (ψ i))) (hH (σ (ψ i))).2.1
    (G (σ (ψ i))) (hG (σ (ψ i))).2 (hbad (σ (ψ i))).1
    ((hbad (σ (ψ i))).2.2.1.trans (hsliver (σ (ψ i))).2.1) (y (σ (ψ i))) (ŷ (σ (ψ i)))
    (hŷ (σ (ψ i))) _ _).mp hi

include hε hεcone hκ hphi hCs hH hG hrec hq hpar hscale hθcap hpinch hslabs hbefore hsliver
  hbad in
theorem exists_subseq_depthExtendable_pos (hεX : ε ≤ crossingNeckAccuracy.{u}) (σ : ℕ → ℕ)
    (hσ : StrictMono σ) :
    let K : ℕ → RetainedCoreHistory.{u} := fun n => (H n).extendAt (hH n).2.1 (G n) (hG n).2
      (hbad n).1 ((hbad n).2.2.1.trans (hsliver n).2.1)
    let τ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon := fun n =>
      (H n).extendAtTime (hH n).2.1 (G n) (hG n).2 (hbad n).1
        ((hbad n).2.2.1.trans (hsliver n).2.1)
    ∀ ŷ : ∀ n, ((K n).toHistory.stageAt (τ n)).Carrier, (∀ n, HEq (ŷ n) (y n)) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ T₀ : ℝ, 0 < T₀ ∧
      EventData.ObservedHistory.DepthExtendable (fun n => (K n).toHistory) τ ŷ
        (fun n => (G n).flow.scalar (t n) (y n)) (σ ∘ ψ) T₀ := by
  intro K τ ŷ hŷ
  obtain ⟨ψ, hψ, C₀, -, hball⟩ := exists_subseq_scalar_le_on_normalized_balls_at_base hε hεcone
    hκ hphi hCs hH hG hrec hq hpar hscale hθcap hpinch hslabs hbefore hsliver hbad hεX σ hσ
  have hC0 : (0 : ℝ) ≤ Ctime := Ctime.coe_nonneg
  refine ⟨ψ, hψ, 1 / (4 * ((Ctime : ℝ) + 1) * max C₀ 2), by positivity, fun A hA => ?_⟩
  have hQ2 := le_max_right C₀ 2
  have hstep : 4 * (Ctime : ℝ) * max C₀ 2 * (1 / (4 * ((Ctime : ℝ) + 1) * max C₀ 2)) ≤ 1 := by
    rw [show 4 * (Ctime : ℝ) * max C₀ 2 * (1 / (4 * ((Ctime : ℝ) + 1) * max C₀ 2)) =
      (Ctime : ℝ) / ((Ctime : ℝ) + 1) by field_simp]
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨K₀, hK₀, hev⟩ := exists_eventually_isTracedRegion_extendAt_of_scalar_le_on_ball hphi hH
    hG hrec hq hpar hscale hθcap hpinch hslabs hsliver hbad (A := A) hA (by positivity) hQ2 hstep
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hball A hA, (hσ.comp hψ).tendsto_atTop.eventually (hev ŷ hŷ)] with i hi hn
  exact hn fun z hz => (hi z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    ((lt_of_lt_of_le (by positivity) (hq (σ (ψ i))).1).trans (hbad (σ (ψ i))).2.2.2.1).le)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end CrossingTimeZeroBoundSource

section ParabolicTerminalBallAlternativeSource

noncomputable section
open Set Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_uniform_parabolically_controlled_incoming_ball_or_recent_cap
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    {θ : ℝ} (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 4) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ^ 2 ≤ θ ∧
    ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
      {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
      (x : G.terminalRegularOpen) {r q Q : ℝ} {C : ℝ≥0} (hQ : 1 ≤ Q),
    G.flow.metric (H.time last) = H.initialMetric last →
    0 < r → IsCompact (riemannianClosedBallOf L.metric x r) →
    0 < q → q ≤ Q →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y ∈ riemannianClosedBallOf L.metric x r, ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) →
    (Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) Phi) →
    (∀ y ∈ riemannianClosedBallOf L.metric x r, metricScalarAt L.metric y ≤ (3 / 2 : ℝ) * Q) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      s - θ / Q < H.time j.succ) →
    ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records j).static b).neck.scale / 2 ≤
          metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z)) →
    H.time first ≤ s - θ / Q →
    6 * C * θ ≤ 1 →
    α / Real.sqrt Q < r →
    let K := riemannianClosedBallOf L.metric x r
    (∃ (p : H.backwardSurvivorIncomingFootprint first last hle G K)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := H.backwardSurvivorIncomingFootprint first last hle G K)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K p = x ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      IsSolutionOn S (RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (zero_le_one.trans hQ)))) ∧
      S.metric s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          S.metric t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        S.metric t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∃ B : Noncollapsing.FlowMetricBall (D := (RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (zero_le_one.trans hQ))))) S ⟨s, sub_le_self s (div_nonneg hθ.le (zero_le_one.trans hQ)), le_rfl⟩,
        B.center = p ∧ B.radius = α / Real.sqrt Q ∧ B.IsParabolicallyRmControlled ∧
        B.set = riemannianBallOf (S.metric s) p (α / Real.sqrt Q) ∧
        H.backwardSurvivorIncomingFootprintMap first last hle G K '' B.set =
          riemannianBallOf L.metric x (α / Real.sqrt Q) ∧
        B.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric x (α / Real.sqrt Q)) ∧
        IsCompact (riemannianClosedBallOf (S.metric s) p (α / Real.sqrt Q))) ∨
      ∃ y ∈ K, ∃ (j : Fin H.eventCount), first ≤ j.castSucc ∧
        ∃ (hl : j.succ ≤ last) (A : Surgery.Topology.BackwardPointTrace H j.succ last hl y.val)
          (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
          ¬ Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val) ∧
          (H.event j).transition.trace.presentation ((H.event j).transition.trace.capping.cap b.val z) =
            Sum.inl (A.point j.succ le_rfl hl) ∧
          A.point j.succ le_rfl hl = ((records j).static b).inclusion (((records j).static b).witness.cap z) ∧
          metricScalarAt (H.event j).outputMetric (A.point j.succ le_rfl hl) < 2 * Q ∧
          ((records j).static b).neck.scale < 4 * Q ∧
          0 < ((records j).static b).neck.scale * (s - H.time j.succ) ∧
          ((records j).static b).neck.scale * (s - H.time j.succ) < 4 * θ ∧
          ((records j).static b).neck.scale * (s - H.time j.succ) < 1 := by
  obtain ⟨α, hα, hα1, hαθ, hball⟩ :=
    exists_uniform_parabolically_controlled_incoming_terminal_ball_radius hPhi hθ
  refine ⟨α, hα, hα1, hαθ, ?_⟩
  intro H first last hle s G L x r q Q C hQ hinit hr hcompact hq hqQ
    hbound hfinal hpinch hpinchFinal hscalar hcrossTime parameters records hcap hc hbudget hradius
  let K := riemannianClosedBallOf L.metric x r
  rcases H.backward_traces_on_set_or_recent_presented_cap first last hle G L hinit K
    hq hqQ hθsmall hbudget hcrossTime hscalar (fun j hf hl => hbound j hf.le hl) hfinal
    (fun j _ _ => (records j).old_eq_retained) (fun j _ _ => (records j).static) hcap with
    htraces | hcapbirth
  · left
    apply hball H first last hle G L x hQ hinit hr hcompact hq hqQ
      hbound hfinal hpinch hpinchFinal _ htraces hc hbudget hradius
    intro y hy
    have hQpos : 0 < Q := zero_lt_one.trans_le hQ
    linarith only [hscalar y hy, hQpos]
  · obtain ⟨y, hy, j, hf, hl, A, b, z, hrest⟩ := hcapbirth
    exact Or.inr ⟨y, hy, j, hf, hl, A, b, z, hrest⟩

theorem exists_uniform_parabolically_controlled_ball_or_recent_cap_of_spatial_rm_bound
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    {θ : ℝ} (hθ : 0 < θ) (hθsmall : θ ≤ 1 / 4) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ α ^ 2 ≤ θ ∧
    ∀ (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
      {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
      (x : G.terminalRegularOpen) {r q : ℝ} {C : ℝ≥0} (hr : 0 < r),
    r ≤ 1 → let Q := 16 / r ^ 2;
    G.flow.metric (H.time last) = H.initialMetric last →
    IsCompact (riemannianClosedBallOf L.metric x (r / 2)) →
    0 < q → q ≤ Q →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y ∈ riemannianClosedBallOf L.metric x (r / 2), ∀ t ∈ Ioo (H.time last) s, q < G.flow.scalar t y.val →
      |derivWithin (fun v => G.flow.scalar v y.val) (Iic t) t| ≤ C * G.flow.scalar t y.val ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) →
    (Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) Phi) →
    (∀ y ∈ riemannianBallOf L.metric x r,
      r ^ 4 * normSq0S L.metric y 4 (metricRm04At L.metric y) ≤ 1) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      s - θ / Q < H.time j.succ) →
    ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H j parameters),
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((records j).static b).neck.scale / 2 ≤
          metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z)) →
    H.time first ≤ s - θ / Q →
    6 * C * θ ≤ 1 →
    let K := riemannianClosedBallOf L.metric x (r / 2)
    (∃ (p : H.backwardSurvivorIncomingFootprint first last hle G K)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := H.backwardSurvivorIncomingFootprint first last hle G K)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K p = x ∧
      range (H.backwardSurvivorIncomingFootprintMap first last hle G K) = interior K ∧
      IsSolutionOn S (RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (by positivity : 0 ≤ Q)))) ∧
      S.metric s = localPullMetric L.metric
        (H.backwardSurvivorIncomingFootprintMap first last hle G K)
        (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          S.metric t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        S.metric t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∃ B : Noncollapsing.FlowMetricBall (D := (RealTimeInterval.closed (s - θ / Q) s (sub_le_self s (div_nonneg hθ.le (by positivity : 0 ≤ Q))))) S ⟨s, sub_le_self s (div_nonneg hθ.le (by positivity : 0 ≤ Q)), le_rfl⟩,
        B.center = p ∧ B.radius = α * r / 4 ∧ B.IsParabolicallyRmControlled ∧
        B.set = riemannianBallOf (S.metric s) p (α * r / 4) ∧
        H.backwardSurvivorIncomingFootprintMap first last hle G K '' B.set =
          riemannianBallOf L.metric x (α * r / 4) ∧
        B.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen L.metric
          (riemannianBallOf L.metric x (α * r / 4)) ∧
        IsCompact (riemannianClosedBallOf (S.metric s) p (α * r / 4))) ∨
      ∃ y ∈ K, ∃ (j : Fin H.eventCount), first ≤ j.castSucc ∧
        ∃ (hl : j.succ ≤ last) (A : Surgery.Topology.BackwardPointTrace H j.succ last hl y.val)
          (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
          ¬ Nonempty (Surgery.Topology.BackwardPointTrace H first last hle y.val) ∧
          (H.event j).transition.trace.presentation ((H.event j).transition.trace.capping.cap b.val z) =
            Sum.inl (A.point j.succ le_rfl hl) ∧
          A.point j.succ le_rfl hl = ((records j).static b).inclusion (((records j).static b).witness.cap z) ∧
          metricScalarAt (H.event j).outputMetric (A.point j.succ le_rfl hl) < 2 * Q ∧
          ((records j).static b).neck.scale < 4 * Q ∧
          0 < ((records j).static b).neck.scale * (s - H.time j.succ) ∧
          ((records j).static b).neck.scale * (s - H.time j.succ) < 4 * θ ∧
          ((records j).static b).neck.scale * (s - H.time j.succ) < 1 := by
  obtain ⟨α, hα, hα1, hαθ, htest⟩ :=
    exists_uniform_parabolically_controlled_incoming_ball_or_recent_cap hPhi hθ hθsmall
  refine ⟨α, hα, hα1, hαθ, ?_⟩
  intro H first last hle s G L x r q C hr hr1
  dsimp only
  intro hinit hcompact hq hqQ hbound hfinal hpinch hpinchFinal hRm hcrossTime parameters records hcap hc hbudget
  let Q := 16 / r ^ 2
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    apply (le_div_iff₀ hr2).mpr
    nlinarith only [hr, hr1]
  have hroot : Real.sqrt Q = 4 / r := by
    dsimp [Q]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16), Real.sqrt_sq hr.le]
    norm_num
  have hrad : α / Real.sqrt Q = α * r / 4 := by
    rw [hroot]
    exact div_div_eq_mul_div α 4 r
  have hradius : α / Real.sqrt Q < r / 2 := by
    rw [hrad]
    nlinarith only [hα1, hr]
  have hscalar : ∀ y ∈ riemannianClosedBallOf L.metric x (r / 2),
      metricScalarAt L.metric y ≤ (3 / 2 : ℝ) * Q := by
    intro y hy
    have hyball : y ∈ riemannianBallOf L.metric x r :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith only [hr]))
    have hs := scalar_abs_le_div_sq_of_rm_bound L.metric y hr.ne' (hRm y hyball)
    have hsc : metricScalarAt L.metric y ≤ 9 / r ^ 2 := by
      apply (le_abs_self _).trans
      norm_num only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, Nat.reducePow, OfNat.ofNat] at hs ⊢
      exact hs
    have h9 : 9 / r ^ 2 ≤ (3 / 2 : ℝ) * Q := by
      dsimp [Q]
      field_simp
      norm_num
    exact hsc.trans h9
  have h := htest H first last hle G L x hQ hinit (half_pos hr) hcompact hq hqQ
    hbound hfinal hpinch hpinchFinal hscalar hcrossTime parameters records hcap hc hbudget hradius
  simpa only [Q, hrad] using h

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

end ParabolicTerminalBallAlternativeSource

section RegularMinimizerEndpointBarrierSource

set_option autoImplicit false
noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def HistoryScalarDerivativeBoundBefore (H : RetainedCoreHistory.{u})
    (Ctime : ℝ≥0) (qcan t : ℝ) : Prop :=
  ∀ (j : Fin (H.eventCount + 1)) (y : (H.stage j).Carrier),
    ∀ s ∈ Ioo (H.time j) (H.toHistory.stageEndTime j), s < t →
      qcan < metricScalarAt (H.toHistory.stageMetric j s) y →
      |derivWithin (fun z => metricScalarAt (H.toHistory.stageMetric j z) y) (Iic s) s| ≤
        Ctime * metricScalarAt (H.toHistory.stageMetric j s) y ^ 2

theorem exists_uniform_regularMinimizerEndpoint_of_regularizedCost_lt
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ (E A r₀ qcan Λ ρ : ℝ) (Ctime : ℝ≥0), 0 < r₀ → 0 < qcan → 0 < Λ → 0 < ρ →
    ∃ (δ₀ ε₀ R₀ : ℝ) (m₀ : ℕ), 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < R₀ ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ ε₀ → R₀ ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder →
      p₀.recenterConstant ≤ Λ → δbound ≤ δ₀ → ρbound ≤ ρ →
    ∀ (H : RetainedCoreHistory.{u}), Nonempty (InitialIdentification P₀ g₀ H.toHistory) →
      H.hasCanonicalCutoffRecords p₀ δbound ρbound →
    ∀ (t : Icc (0 : ℝ) H.toHistory.horizon), HistoryScalarDerivativeBoundBefore H Ctime qcan t →
    ∀ (p : (H.toHistory.stageAt t).Carrier), H.toHistory.isParabolicallyRmControlledBall t p r₀ →
    ∀ (first : Fin (H.eventCount + 1)) (hle : first ≤ H.toHistory.activeStage t) (v : ℝ),
      v ≤ E →
    ∀ q : (H.stage first).Carrier,
      H.toHistory.regularizedCost first (H.toHistory.activeStage t) hle t (3 / a₀) 0 v p q <
        (A : WithTop ℝ) →
      q ∈ H.toHistory.regularMinimizerEndpoints first (H.toHistory.activeStage t) hle t
        (3 / a₀) v p := by
  obtain ⟨a₀, ha₀, hinitial⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  refine ⟨a₀, ha₀, ?_⟩
  intro E A r₀ qcan Λ ρ Ctime hr₀ hqcan hΛ hρ
  obtain ⟨m₀, R₀, ε₀, δ₀, hR₀, hε₀, hδ₀, hbarrier⟩ :=
    EventData.ObservedHistory.exists_uniform_regularCrossing_minimizer_of_regularizedCost_lt_of_derivative_before.{u}
      A (max E 0) r₀ qcan a₀ Λ ρ Ctime (le_max_right E 0) hr₀ hqcan ha₀ hΛ hρ
  refine ⟨δ₀, ε₀, R₀, m₀, hδ₀, hε₀, hR₀, ?_⟩
  intro p₀ δbound ρbound haccuracy₀ hradius₀ horder₀ hrecenter₀ hδbound hρbound H hid hrecords
    t hderiv p hball first hle v hvE q hcost
  obtain ⟨identification⟩ := hid
  obtain ⟨parameters, -, hradius, horder, haccuracy, hrecenter, records, hcanonical, hdelta,
    hneck⟩ := hrecords
  have hstart := hinitial H.toHistory identification
  obtain ⟨-, -, gamma, hgamma, -, hrecent, hold, -, hmin, hregular⟩ :=
    hbarrier H.toHistory parameters (horder ▸ horder₀) (hradius ▸ hradius₀)
      (haccuracy ▸ haccuracy₀) (hrecenter ▸ hrecenter₀) (fun j => (hdelta j).trans hδbound)
      (fun j => (hneck j).trans hρbound) records hstart.1 hstart.2 t hderiv p hball first hle v
      (hvE.trans (le_max_left E 0)) (fun i _ _ b => hcanonical i b) q hcost
  exact ⟨gamma, hgamma, hrecent, hold, hregular, hmin⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end RegularMinimizerEndpointBarrierSource

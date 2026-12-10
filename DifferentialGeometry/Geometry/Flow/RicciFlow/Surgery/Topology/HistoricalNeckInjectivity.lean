module

public import DifferentialGeometry.Geometry.Neck.NormalizedFootprint
public import DifferentialGeometry.Geometry.Neck.NormalizedLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorInitialCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Compactness.Limits.LocalConeExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryTerminalVolume
public import DifferentialGeometry.Geometry.Neck.InjectivityRadius
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section
open Set Bundle Manifold
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

theorem exists_complete_historical_footprint_metric_with_injectivity :
    ∃ η : ℝ, 0 < η ∧
      ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
        {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc},
        ∀ {δ₀ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k),
          δ₀ ≤ eps → ⌈eps⁻¹⌉₊ ≤ k → ∀ a : ℝ, 24 < a → 4*a < eps⁻¹ →
          (∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
            Nonempty (BackwardPointTrace H first i.castSucc hle x.val)) →
          let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
          ∀ (p : H.backwardSurvivorFootprintInterior first i hle K),
            H.backwardSurvivorFootprintMap first i hle K p = N.center →
          ∀ g₀ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
              (H.backwardSurvivorFootprintInterior first i hle K),
            g₀ = scaleMetric N.scale N.scale_pos
              (localPullMetric (H.event i).terminal.metric
                (H.backwardSurvivorFootprintMap first i hle K)
                (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)) →
            IsCompact (riemannianClosedBallOf g₀ p (2*a)) →
            (∀ x ∈ riemannianClosedBallOf g₀ p (2*a),
              CurvatureOperator.Derivatives.curvDerivNormSq 0 g₀ x ≤ (8 * Real.sqrt 3)^2) →
            ∃ (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                (H.backwardSurvivorFootprintInterior first i hle K))
              (U : Set (H.backwardSurvivorFootprintInterior first i hle K)),
              RiemannianMetricComplete g' ∧ IsOpen U ∧
              riemannianClosedBallOf g₀ p (2*a) ⊆ U ∧
              (∀ x ∈ U, g'.inner x = g₀.inner x) ∧
              (∀ x (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), g₀.inner x v v ≤ g'.inner x v v) ∧
              (∀ m : ℕ, ∀ x ∈ U, CurvatureOperator.Derivatives.curvDerivNorm m g' x = CurvatureOperator.Derivatives.curvDerivNorm m g₀ x) ∧
              (∀ r : ℝ, 0 ≤ r → r < 2*a →
                riemannianClosedBallOf g' p r = riemannianClosedBallOf g₀ p r) ∧
              ∀ x ∈ riemannianClosedBallOf g' p (a / 8),
                Set.InjOn (fun v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x =>
                  DifferentialGeometry.Geometry.Exponential.expMap g' x v)
                  {v | Real.sqrt (g'.inner x v v) < η} := by
  obtain ⟨η,hη,hinj⟩ :=
    Geometry.Neck.exists_complete_metric_extension_with_injectivity_of_normalizedNeck.{u}
      (K := (8 * Real.sqrt 3)^2) (ρ := 1/4) (by norm_num) (by
        have hs : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith)
  refine ⟨η,hη,?_⟩
  intro H i first hle δ₀ eps k N hprecision hk a ha hfit htrace
  dsimp only
  intro p hp g₀ hg₀ hcpt hcurv
  obtain ⟨hδ',N',hsmall',hscale,_,hcenter,_,_⟩ :=
    N.exists_historical_footprint_neck hprecision a ha hfit htrace
  let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let f := H.backwardSurvivorFootprintMap first i hle K
  have hcenter' : N'.center = p :=
    H.backwardSurvivorFootprintMap_injective first i hle K (hcenter.trans hp.symm)
  have hscaled : scaleMetric N'.scale N'.scale_pos
      (localPullMetric (H.event i).terminal.metric f
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)) = g₀ := by
    simpa only [hscale] using hg₀.symm
  have hinv : (2 / a)⁻¹ = a / 2 := by field_simp
  have hk' : ⌈(2 / a)⁻¹⌉₊ ≤ k := by
    apply (Nat.ceil_mono (show (2 / a)⁻¹ ≤ eps⁻¹ by rw [hinv]; linarith)).trans hk
  have hfit' : 2 * (a / 8) + (1/4 : ℝ) < (2 / a)⁻¹ := by rw [hinv]; linarith
  clear hg₀
  subst g₀
  subst p
  exact hinj (M := H.backwardSurvivorFootprintInterior first i hle K)
    (g := localPullMetric (H.event i).terminal.metric f
      (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K))
    (eps := 2/a) N' le_rfl hsmall' hk' (a := a/8) (R := 2*a)
    (by linarith : 0 < a/8) hfit' (by linarith : a/8+(1/4 : ℝ) ≤ 2*a) hcpt hcurv

end DifferentialGeometry.RicciFlow.Surgery.Topology

section HistoricalTerminalCompactnessMerge

noncomputable section
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Bundle Manifold Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

private theorem exists_local_metric_limit_on_original_balls
    (X : PointedRiemannianSeq.{u, 0, 0} (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel))
    (g₀ : ∀ k, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj k).M)
    (hcomplete : SeqMetricComplete (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) X)
    (hconn : ∀ k, ConnectedSpace (X.obj k).M)
    {R r η : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hη : 0 < η)
    (hjets : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ k in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (X.obj k) (X.obj k).basepoint R p C)
    (hinj : ∀ᶠ k in atTop, ∀ x : (X.obj k).M,
      riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj k).metric (X.obj k).basepoint x ≤
        ENNReal.ofReal r → Bounds.HasInjRadiusAt (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj k) x η)
    (hmetric : ∀ᶠ k in atTop, ∀ y ∈ riemannianBallOf
      (X.obj k).metric (X.obj k).basepoint R,
      (g₀ k).inner y = (X.obj k).metric.inner y)
    (hballs : ∀ n, riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r =
      riemannianClosedBallOf (g₀ n) (X.obj n).basepoint r)
    (houter : ∀ n, riemannianBallOf (X.obj n).metric (X.obj n).basepoint R ⊆
      riemannianClosedBallOf (g₀ n) (X.obj n).basepoint R) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
      ∃ charts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q, letI := charts
      ∃ hman : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Q, letI := hman
      ∃ hT2 : T2Space Q, letI := hT2
      ∃ hSecondCountable : SecondCountableTopology Q, letI := hSecondCountable
      ∃ (gQ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q)
        (V : TopologicalSpace.Opens Q) (q : Q)
        (Φ : ∀ k, PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q
          (X.obj (phi k)).M ∞)
        (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V),
        IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
        (∀ k, closure (V : Set Q) ⊆ (Φ k).source) ∧
        (∀ k, Φ k q = (X.obj (phi k)).basepoint) ∧
        (∀ k, riemannianClosedBallOf (g₀ (phi k))
          (X.obj (phi k)).basepoint r ⊆ (Φ k) '' (V : Set Q)) ∧
        (∀ k, (Φ k) '' closure (V : Set Q) ⊆
          riemannianClosedBallOf (g₀ (phi k)) (X.obj (phi k)).basepoint R) ∧
        (∀ k (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
          (G k).inner x v w = (g₀ (phi k)).inner (Φ k x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ k) (x : Q) v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ k) (x : Q) w)) ∧
        DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) := by
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]⟩
  obtain ⟨phi,hphi,Q,top,charts,hman,hT2,hsecond,gQ,V,q,Φ,G,hV,hq,hsource,hbase,hcapture,himage,hG,hconv⟩ :=
    exists_finite_pointed_metric_convergence_of_local_metric_agreement X g₀ hcomplete hconn
      hr hrR hη hjets hinj hmetric
  refine ⟨phi,hphi,Q,top,charts,hman,hT2,hsecond,gQ,V,q,Φ,G,hV,hq,hsource,hbase,?_,?_,hG,hconv⟩
  · intro n
    rw [← hballs]
    exact hcapture n
  · exact fun n => (himage n).trans (houter (phi n))

theorem exists_historical_footprint_terminal_metric_limit
    (A : ℕ → EventData.ObservedHistory.{u}) (i : ∀ n, Fin (A n).eventCount)
    (first : ∀ n, Fin ((A n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
    (δ₀ : ℕ → ℝ) (eps : ℝ) (k : ℕ → ℕ)
    (N : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((A n).event (i n)).terminal.metric (δ₀ n) (k n))
    (hprecision : ∀ n, δ₀ n ≤ eps) (hk : ∀ n, ⌈eps⁻¹⌉₊ ≤ k n)
    (a : ℝ) (ha : 24 < a) (hfit : 4 * a < eps⁻¹)
    (htrace : ∀ n, ∀ x ∈ (N n).chart ''
      {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
        Nonempty (BackwardPointTrace (A n) (first n) (i n).castSucc (hle n) x.val)) :
    ∀ (p : ∀ n, (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})),
      (∀ n, (A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}) (p n) =
        (N n).center) →
    ∀ g₀ : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})),
      (∀ n, g₀ n = scaleMetric (N n).scale (N n).scale_pos
        (localPullMetric ((A n).event (i n)).terminal.metric
          ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
          ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})))) →
      (∀ n, IsCompact (riemannianClosedBallOf (g₀ n) (p n) (2*a))) →
      (∀ n, ∀ x ∈ riemannianClosedBallOf (g₀ n) (p n) (2*a),
        CurvatureOperator.Derivatives.curvDerivNormSq 0 (g₀ n) x ≤ (8 * Real.sqrt 3)^2) →
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        ∀ x ∈ riemannianClosedBallOf (g₀ n) (p n) (a/2), CurvatureOperator.Derivatives.curvDerivNorm m (g₀ n) x ≤ C) →
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
        ∃ charts : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace Q, letI := charts
        ∃ hman : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Q, letI := hman
        ∃ hT2 : T2Space Q, letI := hT2
        ∃ hSecondCountable : SecondCountableTopology Q, letI := hSecondCountable
        ∃ (gQ : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q)
          (V : TopologicalSpace.Opens Q) (q : Q)
          (Φ : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q
            ((A (phi n)).backwardSurvivorFootprintInterior
              (first (phi n)) (i (phi n)) (hle (phi n)) ((N (phi n)).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ (phi n)) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})) ∞)
          (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V),
          IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
          (∀ n, closure (V : Set Q) ⊆ (Φ n).source) ∧
          (∀ n, Φ n q = p (phi n)) ∧
          (∀ n, riemannianClosedBallOf (g₀ (phi n)) (p (phi n)) (a/16) ⊆
            (Φ n) '' (V : Set Q)) ∧
          (∀ n, (Φ n) '' closure (V : Set Q) ⊆
            riemannianClosedBallOf (g₀ (phi n)) (p (phi n)) (a/8)) ∧
          (∀ n (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
            (G n).inner x v w = (g₀ (phi n)).inner (Φ n x)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) w)) ∧
          DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) := by
  intro p hp g₀ hg₀ hcpt hcurv hderiv
  classical
  have ha_pos : (0 : ℝ) < a := by linarith only [ha]
  have ha8_pos : (0 : ℝ) < a/8 := div_pos ha_pos (by norm_num)
  have ha16_pos : (0 : ℝ) < a/16 := div_pos ha_pos (by norm_num)
  have ha8_lt : a/8 < 2*a := by linarith only [ha_pos]
  have ha16_lt_a8 : a/16 < a/8 := by linarith only [ha_pos]
  have ha16_lt2a : a/16 < 2*a := lt_trans ha16_lt_a8 ha8_lt
  have ha8_le : a/8 ≤ 2*a := ha8_lt.le
  have ha16_le_a8 : a/16 ≤ a/8 := ha16_lt_a8.le
  have ha8_le_half : a/8 ≤ a/2 := by linarith only [ha_pos]
  let K := fun n => (N n).chart ''
    {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let W := fun n => (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n)
  obtain ⟨η,hη,hinjectivity⟩ := exists_complete_historical_footprint_metric_with_injectivity.{u}
  choose g' U hcomplete hU hKU heq hlemetric hjets hclosed hinj using fun n =>
    hinjectivity (N n) (hprecision n) (hk n) a ha hfit (htrace n) (p n) (hp n)
      (g₀ n) (hg₀ n) (hcpt n) (hcurv n)
  let X : PointedRiemannianSeq.{u,0,0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel := {
    obj := fun n => { M := W n, basepoint := p n, metric := g' n } }
  have hcompleteX : SeqMetricComplete X := ⟨fun n => (hcomplete n).complete⟩
  have hconn : ∀ n, ConnectedSpace (X.obj n).M := by
    intro n
    exact (N n).connectedSpace_historical_footprint (hprecision n) a ha_pos hfit (htrace n)
  have hjetsX : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in Filter.atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint (a/8) m C := by
    intro m
    obtain ⟨C,hC,hbound⟩ := hderiv m
    refine ⟨C,hC,Filter.Eventually.of_forall fun n x hx => ?_⟩
    have hx' : x ∈ riemannianClosedBallOf (g₀ n) (p n) (a/8) := by
      rw [← hclosed n (a/8) ha8_pos.le ha8_lt]
      exact hx
    have hx2 : x ∈ riemannianClosedBallOf (g₀ n) (p n) (2*a) :=
      hx'.trans (ENNReal.ofReal_le_ofReal ha8_le)
    change CurvatureOperator.Derivatives.curvDerivNorm m (g' n) x ≤ C
    rw [hjets n m x (hKU n hx2)]
    exact hbound n x (hx'.trans (ENNReal.ofReal_le_ofReal ha8_le_half))
  have hinjX : ∀ᶠ n in Filter.atTop, ∀ x : (X.obj n).M,
      riemannianEDistOf (X.obj n).metric (X.obj n).basepoint x ≤ ENNReal.ofReal (a/16) →
        Bounds.HasInjRadiusAt (X.obj n) x η := by
    refine Filter.Eventually.of_forall fun n x hx => ?_
    exact Bounds.hasInjRadiusAt_of_expMap_injOn (X.obj n) x hη
      (hinj n x (hx.trans (ENNReal.ofReal_le_ofReal ha16_le_a8)))
  apply exists_local_metric_limit_on_original_balls X
    (fun n => (g₀ n : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M)) hcompleteX hconn
    ha16_pos.le ha16_lt_a8 hη hjetsX hinjX
  · refine Filter.Eventually.of_forall fun n x hx => ?_
    have hx' : x ∈ riemannianClosedBallOf (g₀ n) (p n) (a/8) := by
      rw [← hclosed n (a/8) ha8_pos.le ha8_lt]
      exact le_of_lt (show riemannianEDistOf (g' n) (p n) x < ENNReal.ofReal (a/8) from hx)
    exact (heq n x (hKU n (hx'.trans (ENNReal.ofReal_le_ofReal ha8_le)))).symm
  · intro n
    exact hclosed n (a/16) ha16_pos.le ha16_lt2a
  · intro n x hx
    rw [← hclosed n (a/8) ha8_pos.le ha8_lt]
    exact le_of_lt (show riemannianEDistOf (g' n) (p n) x < ENNReal.ofReal (a/8) from hx)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem RetainedCoreHistory.exists_uniform_normalized_incomingFootprint_volume_radius_of_scaled_bound
    {R θ C σ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hC : 0 ≤ C) (hσ : 0 < σ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ (H : RetainedCoreHistory.{u}) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount))
    , H.horizon < s → ∀ (first : Fin (H.eventCount + 1)) (K : Set G.terminalRegularOpen)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
        (Fin.le_last first) G K))
    , (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc),
      ∀ v ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow v = ((H.toHistory.backwardSurvivorSlabMetric first (Fin.last H.eventCount)
          (Fin.le_last first) j hf (Fin.le_last _) v).restrictOpen
            (H.toHistory.backwardSurvivorIncomingDomain first (Fin.last H.eventCount)
              (Fin.le_last first) G)).restrictOpen
                (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
                  (Fin.le_last first) G K))
    → (∀ v ∈ Icc (H.time (Fin.last H.eventCount)) s,
      gflow v = (H.toHistory.backwardSurvivorIncomingMetric first (Fin.last H.eventCount)
        (Fin.le_last first) G L v).restrictOpen
          (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
            (Fin.le_last first) G K))
    → ∀ (p : H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) {Q κ : ℝ} (hQ : 1 ≤ Q),
    IsCompact (riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s)) p R) →
    H.time first ≤ s - θ / Q →
    (∀ v ∈ Ico (-θ) 0, ∀ z : H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K,
      normSq0S (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow (s + v / Q))) z 4
        (metricRm04At (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow (s + v / Q))) z) ≤ C) →
     (∀ (t : ℝ) (ht : H.horizon < t) (hts : t < s),
      let A := H.extendHorizon t ht.le
        (G.closedPrefix t (H.time_le_horizon.trans_lt ht) hts) hinit;
      let time : Icc (0 : ℝ) A.horizon := ⟨t, H.horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) →
    ∀ x ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s)) p (R / 4),
      ENNReal.ofReal (κ * a ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.toHistory.backwardSurvivorIncomingFootprint first (Fin.last H.eventCount)
      (Fin.le_last first) G K) (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s))
          (riemannianBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow s)) x a) := by
  obtain ⟨a₀, ha₀, hvol⟩ :=
    RetainedCoreHistory.exists_uniform_normalized_incomingFootprint_volume_radius hR hθ hC hσ
  refine ⟨a₀, ha₀, ?_⟩
  intro a ha haa₀ H s G L hinit hs first K gflow hslabs hlast p Q κ hQ hcpt hroom hbound htested x hx
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  refine hvol a ha haa₀ H G L hinit hs first K gflow hslabs hlast p hQ hcpt hroom ?_ htested x hx
  intro v hv z
  have hu : Q * (v - s) ∈ Ico (-θ) 0 := by
    constructor
    · have h1 : s - v ≤ θ / Q := by linarith only [hv.1]
      have h2 : (s - v) * Q ≤ θ := (le_div_iff₀ hQpos).mp h1
      have h3 : (s - v) * Q = -(Q * (v - s)) := by ring
      linarith only [h2, h3]
    · exact mul_neg_of_pos_of_neg hQpos (sub_neg.mpr hv.2)
  have hclock : s + (Q * (v - s)) / Q = v := by
    rw [mul_div_cancel_left₀ (v - s) hQpos.ne']
    ring
  have hb := hbound (Q * (v - s)) hu z
  change CurvatureOperator.Derivatives.curvDerivNormSq 0
      (scaleMetric Q (zero_lt_one.trans_le hQ) (gflow (s + (Q * (v - s)) / Q))) z ≤ C at hb
  rw [CurvatureOperator.Derivatives.curvDerivNormSq_scaleMetric] at hb
  rw [hclock] at hb
  change CurvatureOperator.Derivatives.curvDerivNormSq 0 (gflow v) z ≤ C * Q ^ 2
  have hcancel : Q ^ 2 * Q⁻¹ ^ (0 + 2) = 1 := by
    rw [show (0 : ℕ) + 2 = 2 by rfl, ← mul_pow, mul_inv_cancel₀ hQpos.ne', one_pow]
  have hkey : Q ^ 2 * (Q⁻¹ ^ (0 + 2) * CurvatureOperator.Derivatives.curvDerivNormSq 0 (gflow v) z) =
      CurvatureOperator.Derivatives.curvDerivNormSq 0 (gflow v) z := by
    rw [← mul_assoc, hcancel, one_mul]
  have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg Q)
  rw [hkey] at hmul
  exact hmul.trans (le_of_eq (by ring))

theorem exists_pointed_convergence_of_tested_incomingFootprint_flows
    {R θ C σ κ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hC : 0 < C) (hσ : 0 < σ) (hκ : 0 < κ)
    (H : ℕ → RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hs : ∀ n, (H n).horizon < s n)
    (first : ∀ n, Fin ((H n).eventCount + 1)) (K : ∀ n, Set (G n).terminalRegularOpen) :
    let W := fun n => (H n).toHistory.backwardSurvivorIncomingFootprint (first n)
      (Fin.last (H n).eventCount) (Fin.le_last (first n)) (G n) (K n)
    ∀ (gflow : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W n)) (p : ∀ n, W n)
      (Q : ℕ → ℝ) (hQ : ∀ n, (1 : ℝ) ≤ Q n),
    (∀ n (j : Fin (H n).eventCount) (hf : first n ≤ j.castSucc),
      ∀ v ∈ Icc ((H n).time j.castSucc) ((H n).time j.succ),
        gflow n v = (((H n).toHistory.backwardSurvivorSlabMetric (first n)
          (Fin.last (H n).eventCount) (Fin.le_last (first n)) j hf (Fin.le_last _) v).restrictOpen
            ((H n).toHistory.backwardSurvivorIncomingDomain (first n) (Fin.last (H n).eventCount)
              (Fin.le_last (first n)) (G n))).restrictOpen (W n)) →
    (∀ n, ∀ v ∈ Icc ((H n).time (Fin.last (H n).eventCount)) (s n),
      gflow n v = ((H n).toHistory.backwardSurvivorIncomingMetric (first n)
        (Fin.last (H n).eventCount) (Fin.le_last (first n)) (G n) (L n) v).restrictOpen (W n)) →
    (∀ n, (H n).time (first n) ≤ s n - θ / Q n) →
    let S := fun n => ({ metric := fun v => scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (gflow n (s n + v / Q n)) } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W n))
    (∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith))) →
    (∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (p n) R)) →
    (∀ n, ∀ v ∈ Icc (-θ) 0, ∀ z : W n,
      normSq0S ((S n).metric v) z 4 (metricRm04At ((S n).metric v) z) ≤ C ^ 2) →
    (∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n),
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) →
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      {obj := fun n => { M := W n, basepoint := p n, metric := (S n).metric 0 }}
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < (R / 4)) ∧ Tendsto r atTop (𝓝 (R / 4)) ∧
      ∃ (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent L f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ C : Convergence.MetricConvergenceData F',
        (∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ x : L.M, riemannianEDistOf L.metric L.basepoint x < ENNReal.ofReal (R / 4)) ∧
        (∀ q : ℝ, 0 ≤ q → q < (R / 4) → IsCompact (riemannianClosedBallOf L.metric L.basepoint q)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆ F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ x ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          (1 - eps) * L.metric.inner x v v ≤
            (X.obj (f n)).metric.inner (F'.map n x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) x v) ∧
          (X.obj (f n)).metric.inner (F'.map n x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) x v) ≤
            (1 + eps) * L.metric.inner x v v := by
  intro W gflow p Q hQ hslabs hlast hroom S hS hcompact hcurv htested X
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  let _ : NeZero (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) := ⟨by rw [hdim]; norm_num⟩
  obtain ⟨a₀, ha₀, hvol⟩ :=
    RetainedCoreHistory.exists_uniform_normalized_incomingFootprint_volume_radius_of_scaled_bound
      hR hθ (sq_nonneg C) hσ
  have hz (n) : (S n).metric 0 = scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (gflow n (s n)) := by
    simp only [S, zero_div, add_zero]
  apply exists_pointed_terminal_metric_convergence_of_local_curvature_and_volume_lower_bound
    X S hS hR hC (by linarith : -θ < 0) Subset.rfl Subset.rfl (fun _ => rfl)
    (Eventually.of_forall hcompact)
    (Eventually.of_forall fun n v hv z _ => hcurv n v hv z) ha₀ hκ
  intro a ha haa₀
  refine Eventually.of_forall fun n x hx => ?_
  have hh := hvol a ha haa₀ (H n) (G n) (L n) (hinit n) (hs n) (first n) (K n)
    (gflow n) (hslabs n) (hlast n) (p n) (hQ n)
    (by rw [← hz]; exact hcompact n) (hroom n)
    (fun v hv z => hcurv n v ⟨hv.1, hv.2.le⟩ z) (htested n) x (by simpa only [X, hz] using hx)
  simpa only [hdim, X, hz] using hh

theorem tested_incomingFootprint_flow_rescaled_cone_exclusion
    {R θ C σ κ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hC : 0 < C) (hσ : 0 < σ) (hκ : 0 < κ)
    {End : Type u} [MetricSpace End] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace End] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ End]
    (gW : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel End)
    (hWmetric : ∀ a b : End, edist a b = riemannianEDistOf gW a b)
    {q : UniformSpace.Completion End} {d : ℝ}
    (cone : DifferentialGeometry.Toponogov.PuncturedConeApproximation q d)
    (x : ℕ → End) (scale : ℕ → ℝ) (hscale : ∀ n, 0 < scale n)
    (hscaleTop : Tendsto scale atTop atTop)
    {Rcmp lower upper : ℝ} (hRcmp : 0 < Rcmp) (hlower : 0 < lower)
    (H : ℕ → RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hs : ∀ n, (H n).horizon < s n)
    (first : ∀ n, Fin ((H n).eventCount + 1)) (K : ∀ n, Set (G n).terminalRegularOpen) :
    let W := fun n => (H n).toHistory.backwardSurvivorIncomingFootprint (first n)
      (Fin.last (H n).eventCount) (Fin.le_last (first n)) (G n) (K n)
    ∀ (gflow : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W n)) (p : ∀ n, W n)
      (Q : ℕ → ℝ) (hQ : ∀ n, (1 : ℝ) ≤ Q n),
    (∀ n (j : Fin (H n).eventCount) (hf : first n ≤ j.castSucc),
      ∀ v ∈ Icc ((H n).time j.castSucc) ((H n).time j.succ),
        gflow n v = (((H n).toHistory.backwardSurvivorSlabMetric (first n)
          (Fin.last (H n).eventCount) (Fin.le_last (first n)) j hf (Fin.le_last _) v).restrictOpen
            ((H n).toHistory.backwardSurvivorIncomingDomain (first n) (Fin.last (H n).eventCount)
              (Fin.le_last (first n)) (G n))).restrictOpen (W n)) →
    (∀ n, ∀ v ∈ Icc ((H n).time (Fin.last (H n).eventCount)) (s n),
      gflow n v = ((H n).toHistory.backwardSurvivorIncomingMetric (first n)
        (Fin.last (H n).eventCount) (Fin.le_last (first n)) (G n) (L n) v).restrictOpen (W n)) →
    (∀ n, (H n).time (first n) ≤ s n - θ / Q n) →
    let S := fun n => ({ metric := fun v => scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (gflow n (s n + v / Q n)) } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W n))
    (∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith))) →
    (∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (p n) R)) →
    (∀ n, ∀ v ∈ Icc (-θ) 0, ∀ z : W n,
      normSq0S ((S n).metric v) z 4 (metricRm04At ((S n).metric v) z) ≤ C ^ 2) →
    (∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n),
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ (q : (A.toHistory.stageAt time).Carrier) (ρ : ℝ), 0 < ρ → ρ ≤ σ →
        A.toHistory.isParabolicallyRmControlledBall time q ρ →
          ENNReal.ofReal κ * ENNReal.ofReal ρ ^ 3 ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time) q ρ)) →
    (∀ n, metricScalarAt ((S n).metric 0) (p n) = 1) →
    ∀ {Phi : ℝ → ℝ}, (DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) →
    (Tendsto Q atTop atTop) →
    (∀ t ∈ Icc (-θ) 0, ∀ᶠ n in atTop,
      ∀ z ∈ riemannianClosedBallOf ((S n).metric 0) (p n) R,
        curvatureOperatorLowerBoundAt ((S n).metric t) z
          (metricAlgebraicCurvatureTensorAt ((S n).metric t) z)
          (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt ((S n).metric t) z))) →
    ∀ (Bmap : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel End (W n) ∞),
    (∀ n, riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) Rcmp ⊆ (Bmap n).source) →
    (∀ n, Bmap n (x n) = (p n)) →
    (∀ n, riemannianClosedBallOf ((S n).metric 0) (p n) (Rcmp/4) ⊆
      (Bmap n) '' riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) Rcmp) →
    (∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      ∀ y ∈ riemannianClosedBallOf (scaleMetric (scale n) (hscale n) gW) (x n) Rcmp,
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        (1-eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v ≤
          ((S n).metric 0).inner (Bmap n y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Bmap n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Bmap n) y v) ∧
        ((S n).metric 0).inner (Bmap n y) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Bmap n) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Bmap n) y v) ≤
          (1+eta)*(scaleMetric (scale n) (hscale n) gW).inner y v v) →
    (∀ᶠ n in atTop, dist (x n : UniformSpace.Completion End) q /
      (1 / Real.sqrt (scale n)) ∈ Icc lower upper) → False := by
  intro W gflow p Q hQ hslabs hlast hroom S hS hcompact hcurv htested hbaseOne
    Phi hPhi hQtop hpinching Bmap hBsource hBbase hcapture hBconv hcenter
  let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
    {obj := fun n => { M := W n, basepoint := p n, metric := (S n).metric 0 }}
  obtain ⟨a₀, ha₀, hvol⟩ :=
    RetainedCoreHistory.exists_uniform_normalized_incomingFootprint_volume_radius_of_scaled_bound
      hR hθ (sq_nonneg C) hσ
  have hz (n) : (S n).metric 0 = scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (gflow n (s n)) := by
    simp only [S, zero_div, add_zero]
  apply source_flow_rescaled_cone_exclusion_of_curvature_and_volume_lower_bounds
    X S hS hθ Subset.rfl Subset.rfl (fun _ => rfl) hbaseOne C R hC hR hcompact
    (fun n t ht z _ => hcurv n t ht z) ha₀ hκ _ hPhi Q
    hQtop hpinching
    gW hWmetric cone x scale hscale hscaleTop Bmap hRcmp hlower hBsource hBbase hcapture hBconv hcenter
  intro a ha haa₀
  refine Eventually.of_forall fun n x hx => ?_
  have hh := hvol a ha haa₀ (H n) (G n) (L n) (hinit n) (hs n) (first n) (K n)
    (gflow n) (hslabs n) (hlast n) (p n) (hQ n)
    (by rw [← hz]; exact hcompact n) (hroom n)
    (fun v hv z => hcurv n v ⟨hv.1, hv.2.le⟩ z) (htested n) x (by simpa only [X, hz] using hx)
  simpa only [X, hz] using hh
end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end HistoricalTerminalCompactnessMerge

module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.LocalMetricExtraction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalNeckInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalNeckShi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorNormalizedPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Neck.StaticCap

open DifferentialGeometry.Topology.Homotopy.LoopModel

public section

noncomputable section
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Bundle Manifold Filter
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_historical_footprint_flow_limit
    (A : ℕ → EventData.ObservedHistory.{u}) (i : ∀ n, Fin (A n).eventCount)
    (first : ∀ n, Fin ((A n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
    (δ₀ : ℕ → ℝ) (eps : ℝ) (k : ℕ → ℕ)
    (N : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((A n).event (i n)).terminal.metric (δ₀ n) (k n))
    (hprecision : ∀ n, δ₀ n ≤ eps) (hk : ∀ n, ⌈eps⁻¹⌉₊ ≤ k n)
    (a : ℝ) (ha : 24 < a) (hfit : 4 * a < eps⁻¹)
    {θ : ℝ} (hθ : 0 < θ)
    (htrace : ∀ n, ∀ x ∈ (N n).chart ''
      {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
        Nonempty (BackwardPointTrace (A n) (first n) (i n).castSucc (hle n) x.val)) :
    ∀ (p : ∀ n, (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})),
      (∀ n, (A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}) (p n) =
        (N n).center) →
    ∀ S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))),
      (∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le))) →
      (∀ n, (S n).metric 0 = scaleMetric (N n).scale (N n).scale_pos
        (localPullMetric ((A n).event (i n)).terminal.metric
          ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
          ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})))) →
      (∀ n, IsCompact (riemannianClosedBallOf ((S n).metric 0) (p n) (2*a))) →
      (∀ n, ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (2*a),
        curvDerivNormSq 0 ((S n).metric 0) x ≤ (8 * Real.sqrt 3)^2) →
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ t ∈ Icc (-(θ/2)) 0,
        ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (a/2), curvDerivNorm m ((S n).metric t) x ≤ C) →
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
        ∃ charts : ChartedSpace ThreeSpace Q, letI := charts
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
          (∀ n, riemannianClosedBallOf ((S (phi n)).metric 0) (p (phi n)) (a/16) ⊆
            (Φ n) '' (V : Set Q)) ∧
          (∀ n, (Φ n) '' closure (V : Set Q) ⊆
            riemannianClosedBallOf ((S (phi n)).metric 0) (p (phi n)) (a/8)) ∧
          (∀ n (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
            (G n).inner x v w = ((S (phi n)).metric 0).inner (Φ n x)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) w)) ∧
          DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
          ∃ L : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V),
            (∀ n, IsSolutionOn (L n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le))) ∧
            (∀ n t (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
              ((L n).metric t).inner x v w = ((S (phi n)).metric t).inner (Φ n x)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) x v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) x w)) ∧
            (∀ n, (L n).metric 0 = G n) ∧
            ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V,
              g 0 = gQ.restrictOpen V ∧
              IsSolutionOn ({metric := g} : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ/4)) 0 (by linarith)) ∧
              ∀ B : Set V, IsCompact B → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
                ∃ N0 : ℕ, ∀ n ≥ N0, ∀ t ∈ Icc (-(θ/4)) 0,
                  DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn B m ((L (rho n)).metric t) (g t)
                    (gQ.restrictOpen V) < ε := by
  intro p hp S hS hzero hcpt hcurv hflowJets
  let g₀ := fun n => (S n).metric 0
  have hg₀ := hzero
  have hderiv : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ∀ x ∈ riemannianClosedBallOf (g₀ n) (p n) (a/2), curvDerivNorm m (g₀ n) x ≤ C := by
    intro m
    obtain ⟨C,hC,hb⟩ := hflowJets m
    exact ⟨C,hC,fun n => hb n 0 ⟨by linarith only [hθ],le_rfl⟩⟩
  classical
  let K := fun n => (N n).chart ''
    {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let W := fun n => (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n)
  let η : ℝ := exists_complete_historical_footprint_metric_with_injectivity.{u}.choose
  have hη : 0 < η := exists_complete_historical_footprint_metric_with_injectivity.{u}.choose_spec.1
  have hinjectivity := @exists_complete_historical_footprint_metric_with_injectivity.{u}.choose_spec.2
  choose g' U hcomplete hU hKU heq hlemetric hjets hclosed hinj using fun n =>
    hinjectivity (N n) (hprecision n) (hk n) a ha hfit (htrace n) (p n) (hp n)
      (g₀ n) (hg₀ n) (hcpt n) (hcurv n)
  let X : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u,0,0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel := {
    obj := fun n => { M := W n, basepoint := p n, metric := g' n } }
  have hcompleteX : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.SeqMetricComplete X := ⟨fun n => (hcomplete n).complete⟩
  have hconn : ∀ n, ConnectedSpace (X.obj n).M := by
    intro n
    exact (N n).connectedSpace_historical_footprint (hprecision n) a (by linarith only [ha]) hfit (htrace n)
  have hjetsX : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in Filter.atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint (a/8) m C := by
    intro m
    obtain ⟨C,hC,hbound⟩ := hderiv m
    refine ⟨C,hC,Filter.Eventually.of_forall fun n x hx => ?_⟩
    have hx' : x ∈ riemannianClosedBallOf (g₀ n) (p n) (a/8) := by
      rw [← hclosed n (a/8) (by linarith only [ha]) (by linarith only [ha])]
      exact hx
    have hx2 : x ∈ riemannianClosedBallOf (g₀ n) (p n) (2*a) :=
      hx'.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha]))
    change curvDerivNorm m (g' n) x ≤ C
    rw [hjets n m x (hKU n hx2)]
    exact hbound n x (hx'.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha])))
  have hinjX : ∀ᶠ n in Filter.atTop, ∀ x : (X.obj n).M,
      riemannianEDistOf (X.obj n).metric (X.obj n).basepoint x ≤ ENNReal.ofReal (a/16) →
        DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.HasInjRadiusAt (X.obj n) x η := by
    refine Filter.Eventually.of_forall fun n x hx => ?_
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.hasInjRadiusAt_of_expMap_injOn (X.obj n) x hη
      (hinj n x (hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha]))))
  have hslab : Icc (-(θ/4)) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)).carrier := by
    intro t ht
    exact ⟨by linarith only [hθ, ht.1],ht.2⟩
  have hregular : Ico (-(θ/4)) 0 ⊆
      (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)).regular := by
    intro t ht
    exact ⟨by linarith only [hθ, ht.1],ht.2⟩
  apply exists_local_flow_limit_of_local_metric_agreement X
    (fun n => (S n : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (X.obj n).M))) hS hcompleteX hconn
    (by linarith only [ha] : 0 ≤ a/16) (by linarith only [ha] : a/16 < a/8) hη
    (by linarith only [hθ] : -(θ/4) < 0) hslab hregular hjetsX hinjX
    (Filter.Eventually.of_forall fun n x hx => by
      have hx' : x ∈ riemannianClosedBallOf (g₀ n) (p n) (a/8) := by
        rw [← hclosed n (a/8) (by linarith only [ha]) (by linarith only [ha])]
        exact le_of_lt (show riemannianEDistOf (g' n) (p n) x < ENNReal.ofReal (a/8) from hx)
      exact (heq n x (hKU n (hx'.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha]))))).symm)
  · intro n
    exact hclosed n (a/16) (by linarith only [ha]) (by linarith only [ha])
  · intro n x hx
    rw [← hclosed n (a/8) (by linarith only [ha]) (by linarith only [ha])]
    exact le_of_lt (show riemannianEDistOf (g' n) (p n) x < ENNReal.ofReal (a/8) from hx)
  · intro m
    obtain ⟨C,hC,hb⟩ := hflowJets m
    refine ⟨C,hC,Filter.Eventually.of_forall fun n t ht x hx => ?_⟩
    exact hb n t ⟨by linarith only [hθ, ht.1],ht.2⟩ x
      (hx.trans (ENNReal.ofReal_le_ofReal (by linarith only [ha])))
end

section

theorem metricScalarAt_eq_one_of_historical_footprint_limit
    (A : ℕ → EventData.ObservedHistory.{u}) (i : ∀ n, Fin (A n).eventCount)
    (first : ∀ n, Fin ((A n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
    (δ : ℕ → ℝ) (k : ℕ → ℕ)
    (N : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((A n).event (i n)).terminal.metric (δ n) (k n))
    (K : ∀ n, Set ((A n).event (i n)).incoming.terminalRegularOpen)
    (p : ∀ n, (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n))
    (hp : ∀ n, (A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) (K n) (p n) =
      (N n).center)
    (S : ∀ n, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n)))
    (hS : ∀ n, S n = scaleMetric (N n).scale (N n).scale_pos
      (localPullMetric ((A n).event (i n)).terminal.metric
        ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) (K n))
        ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph
          (first n) (i n) (hle n) (K n))))
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace ThreeSpace Q]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Q] [T2Space Q] [SigmaCompactSpace Q]
    (V : TopologicalSpace.Opens Q) (q : V) (phi : ℕ → ℕ)
    (F : ∀ n, PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q
      ((A (phi n)).backwardSurvivorFootprintInterior
        (first (phi n)) (i (phi n)) (hle (phi n)) (K (phi n))) ∞)
    (hsource : ∀ n, (V : Set Q) ⊆ (F n).source)
    (hbase : ∀ n, F n q = p (phi n))
    (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V) (g r : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V)
    (hmetric : ∀ n (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
      (G n).inner x v w = (S (phi n)).inner (F n x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F n) x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F n) x w))
    (hconv : DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G g r) :
    metricScalarAt g q = 1 := by
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel V.isOpen)
  have hscalar (n : ℕ) : metricScalarAt (G n) q = 1 := by
    rw [Naturality.Pullback.metricScalarAt_eq_of_partialDiffeomorph_restriction
      (F n) V (hsource n) (G n) (S (phi n)) (hmetric n) q, hbase, hS,
      metricScalarAt_scaleMetric, metricScalarAt_localPull, hp, ← (N (phi n)).scale_scalar]
    exact inv_mul_cancel₀ (N (phi n)).scale_pos.ne'
  have hcompact : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn {q} 2 G g r := hconv {q} isCompact_singleton 2
  have hlimit := (hcompact.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
    (mem_singleton q)
  have hconstant : Tendsto (fun n => metricScalarAt (G n) q) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hscalar] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  exact tendsto_nhds_unique hlimit hconstant
end

theorem exists_parabolic_historical_footprint_curvature_derivative_bounds
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
        {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc},
      ∀ {δ₀ δ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (_ : Q0 ≤ N.scale)
    (_ : δ₀ ≤ δ) (_ : δ < 1) (_ : δ₀ ≤ eps)
    (_ : eps ≤ 1 / 8646) (_ : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (_ : 24 < a) (_ : δ⁻¹ + 1 ≤ a) (_ : 4 * a < eps⁻¹)
    {q : ℝ} {C : ℝ≥0} (_ : 0 < q) (_ : q ≤ N.scale)
    (_ : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (_ : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (_ : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {θ : ℝ} (hθ : 0 < θ) (_ : H.time first ≤ H.time i.succ - θ / N.scale)
    (_ : 6 * C * θ ≤ 1),
    let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
    ∃ (p : H.backwardSurvivorFootprintInterior first i hle K)
      (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K)),
      H.backwardSurvivorFootprintMap first i hle K p = N.center ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      IsSolutionOn ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)) (Analysis.TimeInterval.RealTimeInterval.closed (H.time i.succ - θ / N.scale) (H.time i.succ)
            (sub_le_self _ (div_nonneg hθ.le N.scale_pos.le))) ∧
      (∀ t ∈ Icc (H.time i.succ - θ / N.scale) (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2) ∧
      IsCompact (riemannianClosedBallOf (G (H.time i.succ)) p
        (2*a / Real.sqrt N.scale)) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (M := H.backwardSurvivorFootprintInterior first i hle K),
        (∀ s : ℝ, S.metric s = scaleMetric N.scale N.scale_pos
          (G (H.time i.succ + s / N.scale))) ∧
        S.metric 0 = scaleMetric N.scale N.scale_pos
          (localPullMetric (H.event i).terminal.metric
            (H.backwardSurvivorFootprintMap first i hle K)
            (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        IsCompact (riemannianClosedBallOf (S.metric 0) p (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf (S.metric 0) p (2*a),
          curvDerivNormSq 0 (S.metric s) x ≤ (8 * Real.sqrt 3) ^ 2) ∧
        ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
          ∀ x ∈ riemannianClosedBallOf (S.metric 0) p ((2*a) / 4),
            curvDerivNorm m (S.metric s) x ≤
              shiLocalUniformBound 3 m ((8 * Real.sqrt 3) * (θ / 4))
                (((2*a) / (4 * Real.exp (9 * (8 * Real.sqrt 3) * θ))) *
                  Real.sqrt (8 * Real.sqrt 3) /
                    (4 * Real.exp (9 * (8 * Real.sqrt 3) * (θ / 4)))) *
                  (8 * Real.sqrt 3) / Real.sqrt (θ / 4) ^ m := by
  obtain ⟨Q0,hQ0,hQbound⟩ := DifferentialGeometry.Analysis.exists_forall_rescalePinchingFunction_le
    (B := 4) hPhi (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨Q0,hQ0,?_⟩
  intro H i first hle δ₀ δ eps k N hQlarge hδ hδ1 hprecision hsmall hk a ha hpublic hfit
    q C hq hqQ hbound hpinch htrace θ hθ hc htime
  have hpinch4 := hQbound N.scale hQlarge 4 ⟨by norm_num,le_rfl⟩
  have hpinch0 := hQbound N.scale hQlarge 0 ⟨le_rfl,by norm_num⟩
  simp only [DifferentialGeometry.Analysis.rescalePinchingFunction, mul_zero, inv_mul_eq_div] at hpinch4 hpinch0
  rw [div_le_iff₀ N.scale_pos] at hpinch4 hpinch0
  have hp : Phi (4*N.scale) + Phi 0 ≤ N.scale := by
    rw [mul_comm N.scale 4] at hpinch4
    linarith
  let c := H.time i.succ - θ / N.scale
  have hcs : c < H.time i.succ := sub_lt_self _ (div_pos hθ N.scale_pos)
  have hbudget : 6 * C * (H.time i.succ - c) * N.scale ≤ 1 := by
    have heq : 6 * C * (H.time i.succ - c) * N.scale = 6 * C * θ := by
      dsimp only [c]
      field_simp [N.scale_pos.ne']
      ring
    rwa [heq]
  obtain ⟨p,G,hpcenter,hslabs,hlast,hterminal,hsol,hRm,hcompact,_⟩ :=
    N.exists_historical_footprint_curvature_derivative_bounds hδ hδ1 hprecision hsmall hk
      a ha hpublic hfit hq hqQ hPhi hbound hpinch htrace hc hcs hbudget
  dsimp only
  let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let Gsol : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K) := { metric := G }
  let S := parabolicSolution Gsol (H.time i.succ) N.scale N.scale_pos
  have hcurv : ∀ t ∈ Icc (H.time i.succ - θ / N.scale) (H.time i.succ),
      ∀ x ∈ riemannianClosedBallOf (Gsol.metric (H.time i.succ)) p
          ((2*a) / Real.sqrt N.scale),
        curvDerivNormSq 0 (Gsol.metric t) x ≤ ((8 * Real.sqrt 3) * N.scale) ^ 2 := by
    intro t ht x _
    have hh := hRm t ht x
    have hB : 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0) ≤
        (8 * Real.sqrt 3) * N.scale := by
      nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4 * Real.sqrt 3)]
    have hpos4 := hPhi.pos (4*N.scale)
    have hpos0 := hPhi.pos 0
    have hscale := N.scale_pos
    exact hh.trans (pow_le_pow_left₀ (by positivity) hB 2)
  have hh := shi_curvDerivNorm_parabolicClosedWindow_on_terminal_ball Gsol hsol
    N.scale_pos hθ (by positivity : 0 < 8 * Real.sqrt 3) (by linarith : 0 < 2*a)
    Subset.rfl Subset.rfl p hcompact hcurv
  refine ⟨p,G,hpcenter,hslabs,hlast,hterminal,hsol,hRm,hcompact,S,?_,?_,hh.1,hh.2.1,
    hh.2.2.1,?_⟩
  · exact fun s => rfl
  · change (parabolicSolution Gsol (H.time i.succ) N.scale N.scale_pos).metric 0 = _
    rw [parabolicSolution_metric_apply_zero]
    exact congrArg (scaleMetric N.scale N.scale_pos) hterminal
  · have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ)^2 = 9 by norm_num] using hh.2.2.2

theorem exists_parabolic_historical_footprint_injectivity
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ Q0 η : ℝ, 0 < Q0 ∧ 0 < η ∧
      ∀ {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}
        {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc},
      ∀ {δ₀ δ eps : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ₀ k)
    (_ : Q0 ≤ N.scale)
    (_ : δ₀ ≤ δ) (_ : δ < 1) (_ : δ₀ ≤ eps)
    (_ : eps ≤ 1 / 8646) (_ : ⌈eps⁻¹⌉₊ ≤ k)
    (a : ℝ) (_ : 24 < a) (_ : δ⁻¹ + 1 ≤ a) (_ : 4 * a < eps⁻¹)
    {q : ℝ} {C : ℝ≥0} (_ : 0 < q) (_ : q ≤ N.scale)
    (_ : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    (_ : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    (_ : ∀ x ∈ N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {θ : ℝ} (hθ : 0 < θ) (_ : H.time first ≤ H.time i.succ - θ / N.scale)
    (_ : 6 * C * θ ≤ 1),
    let K := N.chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
    ∃ (p : H.backwardSurvivorFootprintInterior first i hle K)
      (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorFootprintInterior first i hle K)),
      H.backwardSurvivorFootprintMap first i hle K p = N.center ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      G (H.time i.succ) = localPullMetric (H.event i).terminal.metric
        (H.backwardSurvivorFootprintMap first i hle K)
        (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K) ∧
      IsSolutionOn ({ metric := G } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)) (Analysis.TimeInterval.RealTimeInterval.closed (H.time i.succ - θ / N.scale) (H.time i.succ)
            (sub_le_self _ (div_nonneg hθ.le N.scale_pos.le))) ∧
      (∀ t ∈ Icc (H.time i.succ - θ / N.scale) (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2) ∧
      IsCompact (riemannianClosedBallOf (G (H.time i.succ)) p
        (2*a / Real.sqrt N.scale)) ∧
      ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (M := H.backwardSurvivorFootprintInterior first i hle K),
        (∀ s : ℝ, S.metric s = scaleMetric N.scale N.scale_pos
          (G (H.time i.succ + s / N.scale))) ∧
        S.metric 0 = scaleMetric N.scale N.scale_pos
          (localPullMetric (H.event i).terminal.metric
            (H.backwardSurvivorFootprintMap first i hle K)
            (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)) ∧
        IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        IsCompact (riemannianClosedBallOf (S.metric 0) p (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf (S.metric 0) p (2*a),
          curvDerivNormSq 0 (S.metric s) x ≤ (8 * Real.sqrt 3) ^ 2) ∧
        (∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
          ∀ x ∈ riemannianClosedBallOf (S.metric 0) p ((2*a) / 4),
            curvDerivNorm m (S.metric s) x ≤
              shiLocalUniformBound 3 m ((8 * Real.sqrt 3) * (θ / 4))
                (((2*a) / (4 * Real.exp (9 * (8 * Real.sqrt 3) * θ))) *
                  Real.sqrt (8 * Real.sqrt 3) /
                    (4 * Real.exp (9 * (8 * Real.sqrt 3) * (θ / 4)))) *
                  (8 * Real.sqrt 3) / Real.sqrt (θ / 4) ^ m) ∧
        ∃ (g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (H.backwardSurvivorFootprintInterior first i hle K))
          (U : Set (H.backwardSurvivorFootprintInterior first i hle K)),
          RiemannianMetricComplete g' ∧ IsOpen U ∧
          riemannianClosedBallOf (S.metric 0) p (2*a) ⊆ U ∧
          (∀ x ∈ U, g'.inner x = (S.metric 0).inner x) ∧
          (∀ x (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
            (S.metric 0).inner x v v ≤ g'.inner x v v) ∧
          (∀ m : ℕ, ∀ x ∈ U, curvDerivNorm m g' x = curvDerivNorm m (S.metric 0) x) ∧
          (∀ r : ℝ, 0 ≤ r → r < 2*a →
            riemannianClosedBallOf g' p r = riemannianClosedBallOf (S.metric 0) p r) ∧
          ∀ x ∈ riemannianClosedBallOf g' p (a / 8),
            Set.InjOn (fun v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x =>
              DifferentialGeometry.Geometry.Exponential.expMap g' x v)
              {v | Real.sqrt (g'.inner x v v) < η} := by
  obtain ⟨Q0,hQ0,hflow⟩ := exists_parabolic_historical_footprint_curvature_derivative_bounds hPhi
  obtain ⟨η,hη,hinj⟩ := exists_complete_historical_footprint_metric_with_injectivity
  refine ⟨Q0,η,hQ0,hη,?_⟩
  intro H i first hle δ₀ δ eps k N hQlarge hδ hδ1 hprecision hsmall hk a ha hpublic hfit
    q C hq hqQ hbound hpinch htrace θ hθ hc htime
  obtain ⟨p,G,hp,hslabs,hlast,hterminal,hsol,hRm,hcompact,S,hmetric,hzero,hS,hcpt,hcurv,hjets⟩ :=
    hflow N hQlarge hδ hδ1 hprecision hsmall hk a ha hpublic hfit hq hqQ
      hbound hpinch htrace hθ hc htime
  dsimp only
  refine ⟨p,G,hp,hslabs,hlast,hterminal,hsol,hRm,hcompact,S,hmetric,hzero,hS,hcpt,hcurv,hjets,?_⟩
  exact hinj N hprecision hk a ha hfit htrace p hp (S.metric 0) hzero hcpt
    (hcurv 0 ⟨by linarith,le_rfl⟩)

theorem exists_parabolic_historical_footprint_flow_limit
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ (A : ℕ → EventData.ObservedHistory.{u}) (i : ∀ n, Fin (A n).eventCount)
        (first : ∀ n, Fin ((A n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
        (δ₀ : ℕ → ℝ) (δ eps : ℝ) (k : ℕ → ℕ)
        (N : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((A n).event (i n)).terminal.metric (δ₀ n) (k n)),
        (∀ n, Q0 ≤ (N n).scale) → (∀ n, δ₀ n ≤ δ) → δ < 1 →
        (∀ n, δ₀ n ≤ eps) → eps ≤ 1/8646 → (∀ n, ⌈eps⁻¹⌉₊ ≤ k n) →
        ∀ a : ℝ, 24 < a → δ⁻¹+1 ≤ a → 4*a < eps⁻¹ →
        ∀ (q : ℕ → ℝ) (C : ℝ≥0), (∀ n, 0 < q n) → (∀ n, q n ≤ (N n).scale) →
        (∀ n, ∀ j : Fin (A n).eventCount, first n ≤ j.castSucc → j.castSucc ≤ (i n).castSucc →
          ∀ x : ((A n).stage j.castSucc).Carrier,
          ∀ t ∈ Ioo ((A n).time j.castSucc) ((A n).time j.succ),
            q n < ((A n).event j).incoming.flow.scalar t x →
            |derivWithin (fun v => ((A n).event j).incoming.flow.scalar v x) (Iic t) t| ≤
              C * ((A n).event j).incoming.flow.scalar t x ^ 2) →
        (∀ n, ∀ j : Fin (A n).eventCount, first n ≤ j.castSucc → j.castSucc ≤ (i n).castSucc →
          Perelman.PhiAlmostNonnegative ((A n).event j).incoming.flow
            (Ico ((A n).time j.castSucc) ((A n).time j.succ)) Phi) →
        (∀ n, ∀ x ∈ (N n).chart ''
          {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
            Nonempty (BackwardPointTrace (A n) (first n) (i n).castSucc (hle n) x.val)) →
        ∀ (θ : ℝ) (hθ : 0 < θ),
          (∀ n, (A n).time (first n) ≤ (A n).time (i n).succ - θ / (N n).scale) →
          6*C*θ ≤ 1 →
          ∃ (p : ∀ n, (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
            (G : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})))
            (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))),
            (∀ n,
      (A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}) (p n) = (N n).center ∧
      (∀ (j : Fin (A n).eventCount) (hf : (first n) ≤ j.castSucc) (hl : j.succ ≤ (i n).castSucc),
        ∀ t ∈ Icc ((A n).time j.castSucc) ((A n).time j.succ),
          (G n) t = (((A n).backwardSurvivorSlabMetric (first n) (i n).castSucc (hle n) j hf hl t).restrictOpen
            ((A n).backwardSurvivorTerminalFace (first n) (i n) (hle n))).restrictOpen
              ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
      (∀ t ∈ Icc ((A n).time (i n).castSucc) ((A n).time (i n).succ),
        (G n) t = ((A n).backwardSurvivorTerminalFaceMetric (first n) (i n) (hle n) t).restrictOpen
          ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
      (G n) ((A n).time (i n).succ) = localPullMetric ((A n).event (i n)).terminal.metric
        ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
        ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})) ∧
      IsSolutionOn ({ metric := (G n) } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) (Analysis.TimeInterval.RealTimeInterval.closed ((A n).time (i n).succ - θ / (N n).scale) ((A n).time (i n).succ)
            (sub_le_self _ (div_nonneg hθ.le (N n).scale_pos.le))) ∧
      (∀ t ∈ Icc ((A n).time (i n).succ - θ / (N n).scale) ((A n).time (i n).succ), ∀ x : (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}),
        normSq0S ((G n) t) x 4 (metricRm04At ((G n) t) x) ≤ (4 * Real.sqrt 3 * ((N n).scale + Phi (4*(N n).scale) + Phi 0)) ^ 2) ∧
      IsCompact (riemannianClosedBallOf ((G n) ((A n).time (i n).succ)) (p n)
        (2*a / Real.sqrt (N n).scale)) ∧
        (∀ s : ℝ, (S n).metric s = scaleMetric (N n).scale (N n).scale_pos
          ((G n) ((A n).time (i n).succ + s / (N n).scale))) ∧
        (S n).metric 0 = scaleMetric (N n).scale (N n).scale_pos
          (localPullMetric ((A n).event (i n)).terminal.metric
            ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
            ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
        IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        IsCompact (riemannianClosedBallOf ((S n).metric 0) (p n) (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (2*a),
          curvDerivNormSq 0 ((S n).metric s) x ≤ (8 * Real.sqrt 3) ^ 2)) ∧
            ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
              (∀ n m, ∀ s ∈ Icc (-(θ/2)) 0,
                ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (a/2),
                  curvDerivNorm m ((S n).metric s) x ≤ B m) ∧
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
        ∃ charts : ChartedSpace ThreeSpace Q, letI := charts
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
          (∀ n, riemannianClosedBallOf ((S (phi n)).metric 0) (p (phi n)) (a/16) ⊆
            (Φ n) '' (V : Set Q)) ∧
          (∀ n, (Φ n) '' closure (V : Set Q) ⊆
            riemannianClosedBallOf ((S (phi n)).metric 0) (p (phi n)) (a/8)) ∧
          (∀ n (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
            (G n).inner x v w = ((S (phi n)).metric 0).inner (Φ n x)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) w)) ∧
          DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
          ∃ L : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V),
            (∀ n, IsSolutionOn (L n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le))) ∧
            (∀ n t (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
              ((L n).metric t).inner x v w = ((S (phi n)).metric t).inner (Φ n x)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) x v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) x w)) ∧
            (∀ n, (L n).metric 0 = G n) ∧
            ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V,
              g 0 = gQ.restrictOpen V ∧
              IsSolutionOn ({metric := g} : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ/4)) 0 (by linarith)) ∧
              ∀ B : Set V, IsCompact B → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
                ∃ N0 : ℕ, ∀ n ≥ N0, ∀ t ∈ Icc (-(θ/4)) 0,
                  DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn B m ((L (rho n)).metric t) (g t)
                    (gQ.restrictOpen V) < ε := by
  let Q0 := (exists_parabolic_historical_footprint_curvature_derivative_bounds.{u} hPhi).choose
  have hQ0 := (exists_parabolic_historical_footprint_curvature_derivative_bounds.{u} hPhi).choose_spec.1
  have hflow := @(exists_parabolic_historical_footprint_curvature_derivative_bounds.{u} hPhi).choose_spec.2
  refine ⟨Q0,hQ0,?_⟩
  intro A i first hle δ₀ δ eps k N hQlarge hδ hδ1 hprecision hsmall hk a ha hpublic hfit
    q C hq hqQ hbound hpinch htrace θ hθ hc htime
  have hall := fun n => hflow (N n) (hQlarge n) (hδ n) hδ1 (hprecision n) hsmall (hk n)
    a ha hpublic hfit (hq n) (hqQ n) (hbound n) (hpinch n) (htrace n) hθ (hc n) htime
  choose p G hp hslabs hlast hterminal hsol hRm hcompact S hmetric hzero hS hcpt hcurv hjets
    using hall
  let B : ℕ → ℝ := fun m => max (shiLocalUniformBound 3 m ((8 * Real.sqrt 3) * (θ / 4))
    (((2*a) / (4 * Real.exp (9 * (8 * Real.sqrt 3) * θ))) *
      Real.sqrt (8 * Real.sqrt 3) /
        (4 * Real.exp (9 * (8 * Real.sqrt 3) * (θ / 4)))) *
      (8 * Real.sqrt 3) / Real.sqrt (θ / 4) ^ m) 0
  have hB : ∀ m, 0 ≤ B m := fun m => le_max_right _ _
  have hBjets : ∀ n m, ∀ s ∈ Icc (-(θ/2)) 0,
      ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (a/2),
        curvDerivNorm m ((S n).metric s) x ≤ B m := by
    intro n m s hs x hx
    apply (le_max_left _ 0).trans'
    apply hjets n m s hs x
    simpa only [show (2*a)/4 = a/2 by ring] using hx
  refine ⟨p,G,S,fun n => ⟨hp n,hslabs n,hlast n,hterminal n,hsol n,hRm n,hcompact n,
    hmetric n,hzero n,hS n,hcpt n,hcurv n⟩,B,hB,hBjets,?_⟩
  apply exists_historical_footprint_flow_limit A i first hle δ₀ eps k N hprecision hk
    a ha hfit hθ htrace p
  · exact hp
  · exact hS
  · exact hzero
  · exact hcpt
  · intro n
    exact hcurv n 0 ⟨neg_nonpos.mpr hθ.le,le_rfl⟩
  · intro m
    exact ⟨B m,hB m,fun n => hBjets n m⟩

theorem exists_normalized_nonnegative_parabolic_historical_footprint_flow_limit
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ (A : ℕ → EventData.ObservedHistory.{u}) (i : ∀ n, Fin (A n).eventCount)
        (first : ∀ n, Fin ((A n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
        (δ₀ : ℕ → ℝ) (δ eps : ℝ) (k : ℕ → ℕ)
        (N : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((A n).event (i n)).terminal.metric (δ₀ n) (k n)),
        (∀ n, Q0 ≤ (N n).scale) → (∀ n, δ₀ n ≤ δ) → δ < 1 →
        (∀ n, δ₀ n ≤ eps) → eps ≤ 1/8646 → (∀ n, ⌈eps⁻¹⌉₊ ≤ k n) →
        ∀ a : ℝ, 24 < a → δ⁻¹+1 ≤ a → 4*a < eps⁻¹ →
        ∀ (q : ℕ → ℝ) (C : ℝ≥0), (∀ n, 0 < q n) → (∀ n, q n ≤ (N n).scale) →
        (∀ n, ∀ j : Fin (A n).eventCount, first n ≤ j.castSucc → j.castSucc ≤ (i n).castSucc →
          ∀ x : ((A n).stage j.castSucc).Carrier,
          ∀ t ∈ Ioo ((A n).time j.castSucc) ((A n).time j.succ),
            q n < ((A n).event j).incoming.flow.scalar t x →
            |derivWithin (fun v => ((A n).event j).incoming.flow.scalar v x) (Iic t) t| ≤
              C * ((A n).event j).incoming.flow.scalar t x ^ 2) →
        (∀ n, ∀ j : Fin (A n).eventCount, first n ≤ j.castSucc → j.castSucc ≤ (i n).castSucc →
          Perelman.PhiAlmostNonnegative ((A n).event j).incoming.flow
            (Ico ((A n).time j.castSucc) ((A n).time j.succ)) Phi) →
        (∀ n, ∀ x ∈ (N n).chart ''
          {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
            Nonempty (BackwardPointTrace (A n) (first n) (i n).castSucc (hle n) x.val)) →
        ∀ (θ : ℝ) (hθ : 0 < θ),
          (∀ n, (A n).time (first n) ≤ (A n).time (i n).succ - θ / (N n).scale) →
          6*C*θ ≤ 1 →
          Tendsto (fun n => (N n).scale) atTop atTop →
          ∃ (p : ∀ n, (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
            (G : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})))
            (S : ∀ n, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))),
            (∀ n,
      (A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}) (p n) = (N n).center ∧
      (∀ (j : Fin (A n).eventCount) (hf : (first n) ≤ j.castSucc) (hl : j.succ ≤ (i n).castSucc),
        ∀ t ∈ Icc ((A n).time j.castSucc) ((A n).time j.succ),
          (G n) t = (((A n).backwardSurvivorSlabMetric (first n) (i n).castSucc (hle n) j hf hl t).restrictOpen
            ((A n).backwardSurvivorTerminalFace (first n) (i n) (hle n))).restrictOpen
              ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
      (∀ t ∈ Icc ((A n).time (i n).castSucc) ((A n).time (i n).succ),
        (G n) t = ((A n).backwardSurvivorTerminalFaceMetric (first n) (i n) (hle n) t).restrictOpen
          ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
      (G n) ((A n).time (i n).succ) = localPullMetric ((A n).event (i n)).terminal.metric
        ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
        ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})) ∧
      IsSolutionOn ({ metric := (G n) } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) (Analysis.TimeInterval.RealTimeInterval.closed ((A n).time (i n).succ - θ / (N n).scale) ((A n).time (i n).succ)
            (sub_le_self _ (div_nonneg hθ.le (N n).scale_pos.le))) ∧
      (∀ t ∈ Icc ((A n).time (i n).succ - θ / (N n).scale) ((A n).time (i n).succ), ∀ x : (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}),
        normSq0S ((G n) t) x 4 (metricRm04At ((G n) t) x) ≤ (4 * Real.sqrt 3 * ((N n).scale + Phi (4*(N n).scale) + Phi 0)) ^ 2) ∧
      IsCompact (riemannianClosedBallOf ((G n) ((A n).time (i n).succ)) (p n)
        (2*a / Real.sqrt (N n).scale)) ∧
        (∀ s : ℝ, (S n).metric s = scaleMetric (N n).scale (N n).scale_pos
          ((G n) ((A n).time (i n).succ + s / (N n).scale))) ∧
        (S n).metric 0 = scaleMetric (N n).scale (N n).scale_pos
          (localPullMetric ((A n).event (i n)).terminal.metric
            ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
            ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
        IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)) ∧
        IsCompact (riemannianClosedBallOf ((S n).metric 0) (p n) (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (2*a),
          curvDerivNormSq 0 ((S n).metric s) x ≤ (8 * Real.sqrt 3) ^ 2)) ∧
            (∀ n, Perelman.PhiAlmostNonnegative (S n) (Icc (-θ) 0)
              (DifferentialGeometry.Analysis.rescalePinchingFunction (N n).scale Phi)) ∧
            ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
              (∀ n m, ∀ s ∈ Icc (-(θ/2)) 0,
                ∀ x ∈ riemannianClosedBallOf ((S n).metric 0) (p n) (a/2),
                  curvDerivNorm m ((S n).metric s) x ≤ B m) ∧
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
        ∃ charts : ChartedSpace ThreeSpace Q, letI := charts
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
          (∀ n, riemannianClosedBallOf ((S (phi n)).metric 0) (p (phi n)) (a/16) ⊆
            (Φ n) '' (V : Set Q)) ∧
          (∀ n, (Φ n) '' closure (V : Set Q) ⊆
            riemannianClosedBallOf ((S (phi n)).metric 0) (p (phi n)) (a/8)) ∧
          (∀ n (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
            (G n).inner x v w = ((S (phi n)).metric 0).inner (Φ n x)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) (x : Q) w)) ∧
          DifferentialGeometry.Geometry.Metric.Convergence.MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
          ∃ L : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V),
            (∀ n, IsSolutionOn (L n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le))) ∧
            (∀ n t (x : V) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
              ((L n).metric t).inner x v w = ((S (phi n)).metric t).inner (Φ n x)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) x v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ n) x w)) ∧
            (∀ n, (L n).metric 0 = G n) ∧
            ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V,
              g 0 = gQ.restrictOpen V ∧
              IsSolutionOn ({metric := g} : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-(θ/4)) 0 (by linarith)) ∧
              (∀ hqV : q ∈ V, metricScalarAt (g 0) ⟨q, hqV⟩ = 1) ∧
              (∀ t ∈ Icc (-(θ/4)) 0, ∀ x : V,
                metricAlgebraicCurvatureTensorAt (g t) x ∈
                  algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)) ∧
              ∀ B : Set V, IsCompact B → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
                ∃ N0 : ℕ, ∀ n ≥ N0, ∀ t ∈ Icc (-(θ/4)) 0,
                  DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn B m ((L (rho n)).metric t) (g t)
                    (gQ.restrictOpen V) < ε := by
  let Q0 := (exists_parabolic_historical_footprint_flow_limit.{u} hPhi).choose
  have hQ0 := (exists_parabolic_historical_footprint_flow_limit.{u} hPhi).choose_spec.1
  have hlimits := @(exists_parabolic_historical_footprint_flow_limit.{u} hPhi).choose_spec.2
  refine ⟨Q0, hQ0, ?_⟩
  intro A i first hle δ₀ δ eps k N hQlarge hδ hδ1 hprecision hsmall hk a ha hpublic hfit
    q C hq hqQ hbound hpinch htrace θ hθ hc htime hescape
  have hex := hlimits A i first hle δ₀ δ eps k N hQlarge hδ hδ1
    hprecision hsmall hk a ha hpublic hfit q C hq hqQ hbound hpinch htrace θ hθ hc htime
  obtain ⟨p, G, S, hstat, hrest⟩ := hex
  have hspin (n : ℕ) : Perelman.PhiAlmostNonnegative (S n) (Icc (-θ) 0)
      (DifferentialGeometry.Analysis.rescalePinchingFunction (N n).scale Phi) := by
    let hn := hstat n
    exact (A n).phiAlmostNonnegative_parabolic_backwardSurvivorFootprint
      (first n) (i n) (hle n) _ (G n) hn.2.1 hn.2.2.1 hPhi.contDiff.continuous
      (hpinch n) (N n).scale_pos (hc n) (S n)
      (fun s _ => hn.2.2.2.2.2.2.2.1 s)
  refine ⟨p, G, S, hstat, hspin, ?_⟩
  obtain ⟨B, hrest1⟩ := hrest
  refine ⟨B, ?_⟩
  obtain ⟨hB, hrest2⟩ := hrest1
  refine ⟨hB, ?_⟩
  obtain ⟨hjets, hrest3⟩ := hrest2
  refine ⟨hjets, ?_⟩
  obtain ⟨phi, hrest4⟩ := hrest3
  refine ⟨phi, ?_⟩
  obtain ⟨hphi, hrest5⟩ := hrest4
  refine ⟨hphi, ?_⟩
  obtain ⟨Q, hrest6⟩ := hrest5
  refine ⟨Q, ?_⟩
  obtain ⟨top, hrest7⟩ := hrest6
  refine ⟨top, ?_⟩
  obtain ⟨charts, hrest8⟩ := hrest7
  refine ⟨charts, ?_⟩
  obtain ⟨hman, hrest9⟩ := hrest8
  refine ⟨hman, ?_⟩
  obtain ⟨hT2, hrest10⟩ := hrest9
  refine ⟨hT2, ?_⟩
  obtain ⟨hSecond, hrest11⟩ := hrest10
  refine ⟨hSecond, ?_⟩
  let := top
  let := charts
  let := hman
  let := hT2
  let := hSecond
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace ThreeSpace Q
  let _ : SigmaCompactSpace Q := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨gQ, hrest12⟩ := hrest11
  refine ⟨gQ, ?_⟩
  obtain ⟨V, hrest13⟩ := hrest12
  refine ⟨V, ?_⟩
  let _ : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel V.isOpen)
  obtain ⟨q0, hrest14⟩ := hrest13
  refine ⟨q0, ?_⟩
  obtain ⟨Φ, hrest15⟩ := hrest14
  refine ⟨Φ, ?_⟩
  obtain ⟨G0, hrest16⟩ := hrest15
  refine ⟨G0, ?_⟩
  obtain ⟨hVcompact, hrest17⟩ := hrest16
  refine ⟨hVcompact, ?_⟩
  obtain ⟨hqV, hrest18⟩ := hrest17
  refine ⟨hqV, ?_⟩
  obtain ⟨hsource, hrest19⟩ := hrest18
  refine ⟨hsource, ?_⟩
  obtain ⟨hbase, hrest20⟩ := hrest19
  refine ⟨hbase, ?_⟩
  obtain ⟨hcapture, hrest21⟩ := hrest20
  refine ⟨hcapture, ?_⟩
  obtain ⟨himage, hrest22⟩ := hrest21
  refine ⟨himage, ?_⟩
  obtain ⟨hmetric0, hrest23⟩ := hrest22
  refine ⟨hmetric0, ?_⟩
  obtain ⟨hconv0, hrest24⟩ := hrest23
  refine ⟨hconv0, ?_⟩
  obtain ⟨L, hrest25⟩ := hrest24
  refine ⟨L, ?_⟩
  obtain ⟨hL, hrest26⟩ := hrest25
  refine ⟨hL, ?_⟩
  obtain ⟨hLmetric, hrest27⟩ := hrest26
  refine ⟨hLmetric, ?_⟩
  obtain ⟨hLzero, hrest28⟩ := hrest27
  refine ⟨hLzero, ?_⟩
  obtain ⟨rho, hrest29⟩ := hrest28
  refine ⟨rho, ?_⟩
  obtain ⟨hrho, hrest30⟩ := hrest29
  refine ⟨hrho, ?_⟩
  obtain ⟨g, hrest31⟩ := hrest30
  refine ⟨g, ?_⟩
  obtain ⟨hg0, hflow, hconv⟩ := hrest31
  have hVsource (n : ℕ) : (V : Set Q) ⊆ (Φ n).source :=
    subset_closure.trans (hsource n)
  have hnonnegative : ∀ t ∈ Icc (-(θ/4)) 0, ∀ x : V,
      metricAlgebraicCurvatureTensorAt (g t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) := by
    intro t ht
    let Lm : ℕ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V := fun n => (L (rho n)).metric t
    let sc : ℕ → ℝ := fun n => (N (phi (rho n))).scale
    have scpos : ∀ n, 0 < sc n := fun n => (N (phi (rho n))).scale_pos
    refine DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference
      Lm (g t) (gQ.restrictOpen V) ?_ hPhi
      sc
      (hescape.comp (hphi.comp hrho).tendsto_atTop) ?_
    · intro K hK m ε hε
      obtain ⟨N0, hN0⟩ := hconv K hK m ε hε
      exact ⟨N0, fun n hn => hN0 n hn t ht⟩
    · exact Eventually.of_forall fun n x => by
        have hscalar := Naturality.Pullback.metricScalarAt_eq_of_partialDiffeomorph_restriction
          (Φ (rho n)) V (hVsource (rho n)) (Lm n)
          ((S (phi (rho n))).metric t) (hLmetric (rho n) t) x
        rw [hscalar]
        apply Naturality.Pullback.curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
          (Φ (rho n)) V (hVsource (rho n))
          (Lm n) ((S (phi (rho n))).metric t)
          (hLmetric (rho n) t)
        exact hspin (phi (rho n)) t ⟨by linarith [ht.1], ht.2⟩ (Φ (rho n) x)
  have hnormalized : ∀ hqV : q0 ∈ V, metricScalarAt (g 0) ⟨q0, hqV⟩ = 1 := by
    intro hq
    refine metricScalarAt_eq_one_of_historical_footprint_limit A i first hle δ₀ k N
      (fun n => (N n).chart '' {z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})
      p (fun n => (hstat n).1) (fun n => (S n).metric 0) ?_
      V ⟨q0, hq⟩ (phi ∘ rho) (fun n => Φ (rho n)) (fun n => hVsource (rho n))
      (fun n => hbase (rho n)) (fun n => (L (rho n)).metric 0) (g 0)
      (gQ.restrictOpen V) (fun n => hLmetric (rho n) 0) ?_
    · intro n
      exact (hstat n).2.2.2.2.2.2.2.2.1
    · intro K hK m ε hε
      obtain ⟨N0, hN0⟩ := hconv K hK m ε hε
      exact ⟨N0, fun n hn => hN0 n hn 0
        ⟨neg_nonpos.mpr (div_nonneg hθ.le (by norm_num)), le_rfl⟩⟩
  exact ⟨hg0, hflow, hnormalized, hnonnegative, hconv⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

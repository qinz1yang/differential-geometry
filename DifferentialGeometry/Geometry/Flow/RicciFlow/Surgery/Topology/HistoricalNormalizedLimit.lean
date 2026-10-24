import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalPinchingLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalScalarLimit
import DifferentialGeometry.Geometry.Neck.PinchingDatum

noncomputable section
open Set Bundle Manifold Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : ObservedHistory.{u}} {i : Fin H.eventCount}
  {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc}

private local instance (K : Set (H.event i).incoming.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorFootprintInterior first i hle K) := by
  let : SigmaCompactSpace (H.backwardSurvivorDomain first i.castSucc hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorDomain first i.castSucc hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen ThreeModel
        (H.backwardSurvivorTerminalFace first i hle).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K).isOpen)

theorem exists_normalized_nonnegative_parabolic_historical_footprint_flow_limit
    {Phi : ℝ → ℝ} (hPhi : Perelman.AdmissiblePinchingFunction Phi) :
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ (A : ℕ → ObservedHistory.{u}) (i : ∀ n, Fin (A n).eventCount)
        (first : ∀ n, Fin ((A n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
        (δ₀ : ℕ → ℝ) (δ eps : ℝ) (k : ℕ → ℕ)
        (N : ∀ n, NormalizedNeck ((A n).event (i n)).terminal.metric (δ₀ n) (k n)),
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
          {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
            Nonempty (BackwardPointTrace (A n) (first n) (i n).castSucc (hle n) x.val)) →
        ∀ (θ : ℝ) (hθ : 0 < θ),
          (∀ n, (A n).time (first n) ≤ (A n).time (i n).succ - θ / (N n).scale) →
          6*C*θ ≤ 1 →
          Tendsto (fun n => (N n).scale) atTop atTop →
          ∃ (p : ∀ n, (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
            (G : ∀ n, ℝ → SmoothRiemannianMetric ThreeModel ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})))
            (S : ∀ n, SolutionOn (I := ThreeModel) (M := (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
              (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le))),
            (∀ n,
      (A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}) (p n) = (N n).center ∧
      (∀ (j : Fin (A n).eventCount) (hf : (first n) ≤ j.castSucc) (hl : j.succ ≤ (i n).castSucc),
        ∀ t ∈ Icc ((A n).time j.castSucc) ((A n).time j.succ),
          (G n) t = (((A n).backwardSurvivorSlabMetric (first n) (i n).castSucc (hle n) j hf hl t).restrictOpen
            ((A n).backwardSurvivorTerminalFace (first n) (i n) (hle n))).restrictOpen
              ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
      (∀ t ∈ Icc ((A n).time (i n).castSucc) ((A n).time (i n).succ),
        (G n) t = ((A n).backwardSurvivorTerminalFaceMetric (first n) (i n) (hle n) t).restrictOpen
          ((A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
      (G n) ((A n).time (i n).succ) = localPullMetric ((A n).event (i n)).terminal.metric
        ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
        ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})) ∧
      IsSolutionOn ({ base := { metric := (G n) } } :
        SolutionOn (I := ThreeModel) (M := (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
          (RealTimeInterval.closed ((A n).time (i n).succ - θ / (N n).scale) ((A n).time (i n).succ)
            (sub_le_self _ (div_nonneg hθ.le (N n).scale_pos.le)))) ∧
      (∀ t ∈ Icc ((A n).time (i n).succ - θ / (N n).scale) ((A n).time (i n).succ), ∀ x : (A n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}),
        normSq0S ((G n) t) x 4 (metricRm04At ((G n) t) x) ≤ (4 * Real.sqrt 3 * ((N n).scale + Phi (4*(N n).scale) + Phi 0)) ^ 2) ∧
      IsCompact (riemannianClosedBallOf ((G n) ((A n).time (i n).succ)) (p n)
        (2*a / Real.sqrt (N n).scale)) ∧
        (∀ s : ℝ, (S n).base.metric s = scaleMetric (N n).scale (N n).scale_pos
          ((G n) ((A n).time (i n).succ + s / (N n).scale))) ∧
        (S n).base.metric 0 = scaleMetric (N n).scale (N n).scale_pos
          (localPullMetric ((A n).event (i n)).terminal.metric
            ((A n).backwardSurvivorFootprintMap (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))
            ((A n).backwardSurvivorFootprintMap_isLocalDiffeomorph (first n) (i n) (hle n) ((N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}))) ∧
        IsSolutionOn (S n) ∧
        IsCompact (riemannianClosedBallOf ((S n).base.metric 0) (p n) (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf ((S n).base.metric 0) (p n) (2*a),
          curvDerivNormSq 0 ((S n).base.metric s) x ≤ (8 * Real.sqrt 3) ^ 2)) ∧
            (∀ n, Perelman.PhiAlmostNonnegative (S n) (Icc (-θ) 0)
              (Perelman.rescalePinchingFunction (N n).scale Phi)) ∧
            ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
              (∀ n m, ∀ s ∈ Icc (-(θ/2)) 0,
                ∀ x ∈ riemannianClosedBallOf ((S n).base.metric 0) (p n) (a/2),
                  curvDerivNorm m ((S n).base.metric s) x ≤ B m) ∧
      ∃ phi : ℕ → ℕ, StrictMono phi ∧
        ∃ Q : Type, ∃ top : TopologicalSpace Q, letI := top
        ∃ charts : ChartedSpace ThreeSpace Q, letI := charts
        ∃ hman : IsManifold ThreeModel ∞ Q, letI := hman
        ∃ hT2 : T2Space Q, letI := hT2
        ∃ hSecondCountable : SecondCountableTopology Q, letI := hSecondCountable
        ∃ (gQ : SmoothRiemannianMetric ThreeModel Q)
          (V : TopologicalSpace.Opens Q) (q : Q)
          (Φ : ∀ n, PartialDiffeomorph ThreeModel ThreeModel Q
            ((A (phi n)).backwardSurvivorFootprintInterior
              (first (phi n)) (i (phi n)) (hle (phi n)) ((N (phi n)).chart '' {z : neckBuffer (δ₀ (phi n)) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})) ∞)
          (G : ℕ → SmoothRiemannianMetric ThreeModel V),
          IsCompact (closure (V : Set Q)) ∧ q ∈ V ∧
          (∀ n, closure (V : Set Q) ⊆ (Φ n).source) ∧
          (∀ n, Φ n q = p (phi n)) ∧
          (∀ n, riemannianClosedBallOf ((S (phi n)).base.metric 0) (p (phi n)) (a/16) ⊆
            (Φ n) '' (V : Set Q)) ∧
          (∀ n, (Φ n) '' closure (V : Set Q) ⊆
            riemannianClosedBallOf ((S (phi n)).base.metric 0) (p (phi n)) (a/8)) ∧
          (∀ n (x : V) (v w : TangentSpace ThreeModel x),
            (G n).inner x v w = ((S (phi n)).base.metric 0).inner (Φ n x)
              (mfderiv ThreeModel ThreeModel (Φ n) (x : Q) v)
              (mfderiv ThreeModel ThreeModel (Φ n) (x : Q) w)) ∧
          MetricCInfConvergenceOnCompacts G (gQ.restrictOpen V) (gQ.restrictOpen V) ∧
          ∃ L : ℕ → SolutionOn (I := ThreeModel) (M := V)
              (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)),
            (∀ n, IsSolutionOn (L n)) ∧
            (∀ n t (x : V) (v w : TangentSpace ThreeModel x),
              ((L n).base.metric t).inner x v w = ((S (phi n)).base.metric t).inner (Φ n x)
                (mfderiv ThreeModel ThreeModel (Φ n) x v)
                (mfderiv ThreeModel ThreeModel (Φ n) x w)) ∧
            (∀ n, (L n).base.metric 0 = G n) ∧
            ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∃ g : ℝ → SmoothRiemannianMetric ThreeModel V,
              g 0 = gQ.restrictOpen V ∧
              IsSolutionOn ({base.metric := g} : SolutionOn (I := ThreeModel) (M := V)
                (RealTimeInterval.closed (-(θ/4)) 0 (by linarith))) ∧
              (∀ hqV : q ∈ V, metricScalarAt (g 0) ⟨q, hqV⟩ = 1) ∧
              (∀ t ∈ Icc (-(θ/4)) 0, ∀ x : V,
                metricAlgebraicCurvatureTensorAt (g t) x ∈
                  algebraicCurvatureOperatorNonnegativeCone (I := ThreeModel)) ∧
              ∀ B : Set V, IsCompact B → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
                ∃ N0 : ℕ, ∀ n ≥ N0, ∀ t ∈ Icc (-(θ/4)) 0,
                  metricDerivNormSupOn B m ((L (rho n)).base.metric t) (g t)
                    (gQ.restrictOpen V) < ε := by
  let Q0 := (exists_nonnegative_parabolic_historical_footprint_flow_limit.{u} hPhi).choose
  have hQ0 := (exists_nonnegative_parabolic_historical_footprint_flow_limit.{u} hPhi).choose_spec.1
  have hlimits := @(exists_nonnegative_parabolic_historical_footprint_flow_limit.{u} hPhi).choose_spec.2
  refine ⟨Q0, hQ0, ?_⟩
  intro A i first hle δ₀ δ eps k N hQlarge hδ hδ1 hprecision hsmall hk a ha hpublic hfit
    q C hq hqQ hbound hpinch htrace θ hθ hc htime hescape
  have hex := hlimits A i first hle δ₀ δ eps k N hQlarge hδ hδ1
    hprecision hsmall hk a ha hpublic hfit q C hq hqQ hbound hpinch htrace θ hθ hc htime hescape
  let p := hex.choose
  let G := hex.choose_spec.choose
  let S := hex.choose_spec.choose_spec.choose
  have hstat := hex.choose_spec.choose_spec.choose_spec.1
  have hspin := hex.choose_spec.choose_spec.choose_spec.2.1
  have hrest := hex.choose_spec.choose_spec.choose_spec.2.2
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
    (Geometry.isSigmaCompact_of_isOpen ThreeModel V.isOpen)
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
  obtain ⟨hg0, hflow, hnonnegative, hconv⟩ := hrest31
  have hVsource (n : ℕ) : (V : Set Q) ⊆ (Φ n).source :=
    subset_closure.trans (hsource n)
  have hnormalized : ∀ hqV : q0 ∈ V, metricScalarAt (g 0) ⟨q0, hqV⟩ = 1 := by
    intro hq
    refine metricScalarAt_eq_one_of_historical_footprint_limit A i first hle δ₀ k N
      (fun n => (N n).chart '' {z : neckBuffer (δ₀ n) | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a})
      p (fun n => (hstat n).1) (fun n => (S n).base.metric 0) ?_
      V ⟨q0, hq⟩ (phi ∘ rho) (fun n => Φ (rho n)) (fun n => hVsource (rho n))
      (fun n => hbase (rho n)) (fun n => (L (rho n)).base.metric 0) (g 0)
      (gQ.restrictOpen V) (fun n => hLmetric (rho n) 0) ?_
    · intro n
      exact (hstat n).2.2.2.2.2.2.2.2.1
    · intro K hK m ε hε
      obtain ⟨N0, hN0⟩ := hconv K hK m ε hε
      exact ⟨N0, fun n hn => hN0 n hn 0
        ⟨neg_nonpos.mpr (div_nonneg hθ.le (by norm_num)), le_rfl⟩⟩
  exact ⟨hg0, hflow, hnormalized, hnonnegative, hconv⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

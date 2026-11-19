module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricPinchingLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.ParabolicTerminalBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalFlowCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalNeckInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalNeckShi
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorNormalizedPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalScalarLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint

@[expose] public section

noncomputable section
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Bundle Manifold Filter
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_parabolic_historical_footprint_curvature_derivative_bounds
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ Q0 : ℝ, 0 < Q0 ∧
      ∀ {H : ObservedHistory.{u}} {i : Fin H.eventCount}
        {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc},
      ∀ {δ₀ δ eps : ℝ} {k : ℕ} (N : NormalizedNeck (H.event i).terminal.metric δ₀ k)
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
    (_ : ∀ x ∈ N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {θ : ℝ} (hθ : 0 < θ) (_ : H.time first ≤ H.time i.succ - θ / N.scale)
    (_ : 6 * C * θ ≤ 1),
    let K := N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
    ∃ (p : H.backwardSurvivorFootprintInterior first i hle K)
      (G : ℝ → SmoothRiemannianMetric ThreeModel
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
      IsSolutionOn ({ base := { metric := G } } :
        SolutionOn (I := ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)
          (RealTimeInterval.closed (H.time i.succ - θ / N.scale) (H.time i.succ)
            (sub_le_self _ (div_nonneg hθ.le N.scale_pos.le)))) ∧
      (∀ t ∈ Icc (H.time i.succ - θ / N.scale) (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2) ∧
      IsCompact (riemannianClosedBallOf (G (H.time i.succ)) p
        (2*a / Real.sqrt N.scale)) ∧
      ∃ S : SolutionOn (I := ThreeModel)
          (M := H.backwardSurvivorFootprintInterior first i hle K)
          (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)),
        (∀ s : ℝ, S.base.metric s = scaleMetric N.scale N.scale_pos
          (G (H.time i.succ + s / N.scale))) ∧
        S.base.metric 0 = scaleMetric N.scale N.scale_pos
          (localPullMetric (H.event i).terminal.metric
            (H.backwardSurvivorFootprintMap first i hle K)
            (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)) ∧
        IsSolutionOn S ∧
        IsCompact (riemannianClosedBallOf (S.base.metric 0) p (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf (S.base.metric 0) p (2*a),
          curvDerivNormSq 0 (S.base.metric s) x ≤ (8 * Real.sqrt 3) ^ 2) ∧
        ∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
          ∀ x ∈ riemannianClosedBallOf (S.base.metric 0) p ((2*a) / 4),
            curvDerivNorm m (S.base.metric s) x ≤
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
  let K := N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
  let Gsol : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K)
      (RealTimeInterval.closed c (H.time i.succ) hcs.le) := { base := { metric := G } }
  let S := Gsol.parabolicClosedWindow (H.time i.succ) N.scale θ N.scale_pos hθ.le
  have hcurv : ∀ t ∈ Icc (H.time i.succ - θ / N.scale) (H.time i.succ),
      ∀ x ∈ riemannianClosedBallOf (Gsol.base.metric (H.time i.succ)) p
          ((2*a) / Real.sqrt N.scale),
        curvDerivNormSq 0 (Gsol.base.metric t) x ≤ ((8 * Real.sqrt 3) * N.scale) ^ 2 := by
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
  · change (Gsol.parabolicClosedWindow (H.time i.succ) N.scale θ N.scale_pos hθ.le).base.metric 0 = _
    rw [SolutionOn.parabolicClosedWindow_metric_zero]
    exact congrArg (scaleMetric N.scale N.scale_pos) hterminal
  · have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
    simpa only [hdim, Nat.cast_ofNat, show (3 : ℝ)^2 = 9 by norm_num] using hh.2.2.2

theorem exists_parabolic_historical_footprint_injectivity
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
    ∃ Q0 η : ℝ, 0 < Q0 ∧ 0 < η ∧
      ∀ {H : ObservedHistory.{u}} {i : Fin H.eventCount}
        {first : Fin (H.eventCount + 1)} {hle : first ≤ i.castSucc},
      ∀ {δ₀ δ eps : ℝ} {k : ℕ} (N : NormalizedNeck (H.event i).terminal.metric δ₀ k)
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
    (_ : ∀ x ∈ N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a},
      Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    {θ : ℝ} (hθ : 0 < θ) (_ : H.time first ≤ H.time i.succ - θ / N.scale)
    (_ : 6 * C * θ ≤ 1),
    let K := N.chart '' {z : neckBuffer δ₀ | -(3*a) ≤ z.val.2 ∧ z.val.2 ≤ 3*a}
    let B := 4 * Real.sqrt 3 * (N.scale + Phi (4*N.scale) + Phi 0)
    ∃ (p : H.backwardSurvivorFootprintInterior first i hle K)
      (G : ℝ → SmoothRiemannianMetric ThreeModel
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
      IsSolutionOn ({ base := { metric := G } } :
        SolutionOn (I := ThreeModel) (M := H.backwardSurvivorFootprintInterior first i hle K)
          (RealTimeInterval.closed (H.time i.succ - θ / N.scale) (H.time i.succ)
            (sub_le_self _ (div_nonneg hθ.le N.scale_pos.le)))) ∧
      (∀ t ∈ Icc (H.time i.succ - θ / N.scale) (H.time i.succ), ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
        normSq0S (G t) x 4 (metricRm04At (G t) x) ≤ B ^ 2) ∧
      IsCompact (riemannianClosedBallOf (G (H.time i.succ)) p
        (2*a / Real.sqrt N.scale)) ∧
      ∃ S : SolutionOn (I := ThreeModel)
          (M := H.backwardSurvivorFootprintInterior first i hle K)
          (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ.le)),
        (∀ s : ℝ, S.base.metric s = scaleMetric N.scale N.scale_pos
          (G (H.time i.succ + s / N.scale))) ∧
        S.base.metric 0 = scaleMetric N.scale N.scale_pos
          (localPullMetric (H.event i).terminal.metric
            (H.backwardSurvivorFootprintMap first i hle K)
            (H.backwardSurvivorFootprintMap_isLocalDiffeomorph first i hle K)) ∧
        IsSolutionOn S ∧
        IsCompact (riemannianClosedBallOf (S.base.metric 0) p (2*a)) ∧
        (∀ s ∈ Icc (-θ) 0, ∀ x ∈ riemannianClosedBallOf (S.base.metric 0) p (2*a),
          curvDerivNormSq 0 (S.base.metric s) x ≤ (8 * Real.sqrt 3) ^ 2) ∧
        (∀ m : ℕ, ∀ s ∈ Icc (-(θ / 2)) 0,
          ∀ x ∈ riemannianClosedBallOf (S.base.metric 0) p ((2*a) / 4),
            curvDerivNorm m (S.base.metric s) x ≤
              shiLocalUniformBound 3 m ((8 * Real.sqrt 3) * (θ / 4))
                (((2*a) / (4 * Real.exp (9 * (8 * Real.sqrt 3) * θ))) *
                  Real.sqrt (8 * Real.sqrt 3) /
                    (4 * Real.exp (9 * (8 * Real.sqrt 3) * (θ / 4)))) *
                  (8 * Real.sqrt 3) / Real.sqrt (θ / 4) ^ m) ∧
        ∃ (g' : SmoothRiemannianMetric ThreeModel
            (H.backwardSurvivorFootprintInterior first i hle K))
          (U : Set (H.backwardSurvivorFootprintInterior first i hle K)),
          RiemannianMetricComplete g' ∧ IsOpen U ∧
          riemannianClosedBallOf (S.base.metric 0) p (2*a) ⊆ U ∧
          (∀ x ∈ U, g'.inner x = (S.base.metric 0).inner x) ∧
          (∀ x (v : TangentSpace ThreeModel x),
            (S.base.metric 0).inner x v v ≤ g'.inner x v v) ∧
          (∀ m : ℕ, ∀ x ∈ U, curvDerivNorm m g' x = curvDerivNorm m (S.base.metric 0) x) ∧
          (∀ r : ℝ, 0 ≤ r → r < 2*a →
            riemannianClosedBallOf g' p r = riemannianClosedBallOf (S.base.metric 0) p r) ∧
          ∀ x ∈ riemannianClosedBallOf g' p (a / 8),
            Set.InjOn (fun v : TangentSpace ThreeModel x =>
              Geometry.Riemannian.Exponential.expMap g' x v)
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
  exact hinj N hprecision hk a ha hfit htrace p hp (S.base.metric 0) hzero hcpt
    (hcurv 0 ⟨by linarith,le_rfl⟩)

theorem exists_parabolic_historical_footprint_flow_limit
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) :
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
              ∀ B : Set V, IsCompact B → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
                ∃ N0 : ℕ, ∀ n ≥ N0, ∀ t ∈ Icc (-(θ/4)) 0,
                  metricDerivNormSupOn B m ((L (rho n)).base.metric t) (g t)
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
      ∀ x ∈ riemannianClosedBallOf ((S n).base.metric 0) (p n) (a/2),
        curvDerivNorm m ((S n).base.metric s) x ≤ B m := by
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
              (DifferentialGeometry.Analysis.rescalePinchingFunction (N n).scale Phi)) ∧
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
  obtain ⟨hg0, hflow, hconv⟩ := hrest31
  have hVsource (n : ℕ) : (V : Set Q) ⊆ (Φ n).source :=
    subset_closure.trans (hsource n)
  have hnonnegative : ∀ t ∈ Icc (-(θ/4)) 0, ∀ x : V,
      metricAlgebraicCurvatureTensorAt (g t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := ThreeModel) := by
    intro t ht
    let Lm : ℕ → SmoothRiemannianMetric ThreeModel V := fun n => (L (rho n)).base.metric t
    let sc : ℕ → ℝ := fun n => (N (phi (rho n))).scale
    have scpos : ∀ n, 0 < sc n := fun n => (N (phi (rho n))).scale_pos
    refine DifferentialGeometry.CheegerGromovCompactness.curvatureOperator_nonnegative_of_metricCInf_admissible_pinching_of_reference
      Lm (g t) (gQ.restrictOpen V) ?_ hPhi
      sc scpos
      (hescape.comp (hphi.comp hrho).tendsto_atTop) ?_
    · intro K hK m ε hε
      obtain ⟨N0, hN0⟩ := hconv K hK m ε hε
      exact ⟨N0, fun n hn => hN0 n hn t ht⟩
    · exact Eventually.of_forall fun n x => by
        have hscalar := metricScalarAt_eq_of_partialDiffeomorph_restriction
          (Φ (rho n)) V (hVsource (rho n)) (Lm n)
          ((S (phi (rho n))).base.metric t) (hLmetric (rho n) t) x
        rw [hscalar]
        apply curvatureOperatorLowerBoundAt_of_partialDiffeomorph_restriction
          (Φ (rho n)) V (hVsource (rho n))
          (Lm n) ((S (phi (rho n))).base.metric t)
          (hLmetric (rho n) t)
        exact hspin (phi (rho n)) t ⟨by linarith [ht.1], ht.2⟩ (Φ (rho n) x)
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

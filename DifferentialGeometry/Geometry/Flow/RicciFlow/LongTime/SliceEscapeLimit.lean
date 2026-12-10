module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EscapeRay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EscapeSectionalCurvature

public section

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem hB1_forget_tail_O47
    {G X S Γ : Type*} {Φ : S → Type*}
    {strict : S → Prop} {compat : G → Prop}
    {maps : G → X → (f : S) → Φ f → Prop}
    {start isometry blowup necks : G → X → Γ → Prop}
    (h : ∃ g : G, ∃ x : X, ∃ f : S, strict f ∧ compat g ∧
      ∃ φ : Φ f, maps g x f φ ∧
        ∃ γ : Γ, start g x γ ∧ isometry g x γ ∧ blowup g x γ ∧ necks g x γ) :
    ∃ g : G, ∃ x : X, ∃ f : S, strict f ∧
      ∃ φ : Φ f, maps g x f φ ∧
        ∃ γ : Γ, start g x γ ∧ isometry g x γ ∧ blowup g x γ := by
  obtain ⟨g, x, f, hf, _, φ, hφ, γ, hγ0, hiso, hblow, _⟩ := h
  exact ⟨g, x, f, hf, φ, hφ, γ, hγ0, hiso, hblow⟩

theorem exists_escape_limit_with_isometric_ray_of_limit_compactness {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hB1v2 : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      0 ≤ ρ → ρ ≤ A →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∀ r : ℝ, 0 < r → r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ v : ℝ, 0 < v ∧
        ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ min 1 (ρ - (Real.sqrt 2)⁻¹ / 4 - r) → ∀ᶠ n in atTop,
          ∀ p ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
            ENNReal.ofReal (v * (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier (s n).metric
                (riemannianBallOf (s n).metric p (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))))) →
      (∃ (LM : Type u) (_ : TopologicalSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : T2Space LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f ∧
        ∃ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          (∀ k, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k)) ∧ (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ - (Real.sqrt 2)⁻¹ / 4)) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            ∀ x' ∈ K, |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
              (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) →
      (∃ (LM : Type u) (_ : MetricSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f ∧
        (∀ a b : LM, edist a b = riemannianEDistOf gL a b) ∧
        ∃ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          ((∀ k, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k)) ∧ (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ)) ∧
          (∀ r : ℝ, r < ρ → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            ∀ x' ∈ K, |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
              (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) ∧
        ∃ γ : ℝ → LM, γ 0 = x₀ ∧
          (∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
            riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
          Tendsto (fun t => metricScalarAt gL (γ t)) (𝓝[<] ρ) atTop ∧
          ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < ρ ∧
            ∀ t ∈ Ico t₀ ρ, Nonempty (Geometry.Neck.SpatialNeck gL (1 / 4000000) (γ t)))) :
    ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      0 ≤ ρ → ρ ≤ A →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      (∀ r : ℝ, 0 < r → r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ v : ℝ, 0 < v ∧
        ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ min 1 (ρ - (Real.sqrt 2)⁻¹ / 4 - r) → ∀ᶠ n in atTop,
          ∀ p ∈ riemannianBallOf (s n).metric (y n) (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
            ENNReal.ofReal (v * (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))) ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (s n).stage.Carrier (s n).metric
                (riemannianBallOf (s n).metric p (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))))) →
      (∃ (LM : Type u) (_ : TopologicalSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : T2Space LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f ∧
        ∃ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          (∀ k, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k)) ∧ (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ - (Real.sqrt 2)⁻¹ / 4)) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            ∀ x' ∈ K, |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
              (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) →
      (∃ (LM : Type u) (_ : TopologicalSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
          (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : T2Space LM)
          (_ : SigmaCompactSpace LM) (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM) (f : ℕ → ℕ), StrictMono f ∧
        ∃ φ : ∀ k, LM → (s (f k)).stage.Carrier,
          ((∀ k, ContMDiff DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k)) ∧ (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ)) ∧
          (∀ r : ℝ, r < ρ → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            ∀ x' ∈ K, |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
              (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) ∧
        ∃ γ : ℝ → LM, γ 0 = x₀ ∧
          (∀ t₁ ∈ Ico (0 : ℝ) ρ, ∀ t₂ ∈ Ico (0 : ℝ) ρ,
            riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
          Tendsto (fun t => metricScalarAt gL (γ t)) (𝓝[<] ρ) atTop) := by
  intro A hA s y z ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨LM, mLM, cLM, iLM, sLM, h⟩ :=
    hB1v2 A hA s y z ρ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  refine ⟨LM, inferInstance, cLM, iLM, inferInstance, sLM, ?_⟩
  exact hB1_forget_tail_O47 h

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem b12_of_escape_limit
    (P : ℕ → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℕ → ℝ) (A : ∀ i, (P i).ClosedSlab (a i) (s i))
    (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ)
    (htime : ∀ i y, ∀ t ∈ Ioo (a i) (s i), q i < (A i).flow.scalar t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2)
    (hgradient : ∀ i y, ∀ t ∈ Ioo (a i) (s i), q i < (A i).flow.scalar t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |Evolution.Curvature.scalarDifferential
            ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.metric t).inner y v v))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (s i) (x i).val)
    (hqQ : ∀ i, q i ≤ (A i).flow.scalar (s i) (x i).val)
    (hqlim : Tendsto (fun i => q i / (A i).flow.scalar (s i) (x i).val) atTop (𝓝 0))
    {eps C1 C2 alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 11)
    (heps : 13000 * (13000 * eps) ≤
      min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    (hW : ∀ i y, q i < (A i).flow.scalar (s i) y →
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((A i).flow.metric (s i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (s i) (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((A i).endpointTerminalLimitMetric (P i)).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric).inner (F.map n y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v))
    (z : ∀ n, ((A (f n)).restrictIncoming le_rfl (A (f n)).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((A (f n)).flow.scalar (s (f n)) (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((A (f n)).endpointTerminalLimitMetric (P (f n))).metric (z n) /
        (A (f n)).flow.scalar (s (f n)) (x (f n)).val) atTop atTop)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ i, Perelman.PhiAlmostNonnegative
      ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow (Ico (a i) (s i)) Phi)
    (hQlim : Tendsto (fun n => (A (f n)).flow.scalar (s (f n)) (x (f n)).val) atTop atTop) :
    ∃ (LM : Type u) (_ : MetricSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
      (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : SigmaCompactSpace LM)
      (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM),
      (∀ a b : LM, edist a b = riemannianEDistOf gL a b) ∧
      (∀ z : LM, SectionalBoundedBelowAt gL z 0) ∧
      ∃ γ : ℝ → LM, γ 0 = x₀ ∧
        (∀ t₁ ∈ Ico (0 : ℝ) rho, ∀ t₂ ∈ Ico (0 : ℝ) rho,
          riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
        Tendsto (fun t => metricScalarAt gL (γ t)) (𝓝[<] rho) atTop ∧
        ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < rho ∧ ∀ t ∈ Ico t₀ rho, Nonempty (Geometry.Neck.SpatialNeck gL alpha (γ t)) := by
  have h1 := escape_ray_necks P a s A Ctime Cgrad q htime hgradient x hQ hqQ hqlim halpha
    halpha1 heps hW hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z
    hfinite hdist hhigh
  dsimp only at h1
  obtain ⟨hfin, γ, hγ0, hiso, hblow, t₀, ht₀, ht₀ρ, hnk⟩ := h1
  have hsec := escape_sec_nonneg P a s A x hQ hPhi hpinch Pl F M hcanonical hQlim
  let _ : EMetricSpace Pl.M := Pl.emetricSpace
  exact ⟨Pl.M, EMetricSpace.toMetricSpace hfin, Pl.charted, Pl.smooth, Pl.sigmaCompact, Pl.metric,
    Pl.basepoint, fun _ _ => rfl, hsec, γ, hγ0, hiso, hblow, t₀, ht₀, ht₀ρ, hnk⟩

theorem slice_b12_of_escape_limit {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {Fs : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P₀ g₀} {δ : ℝ → ℝ}
    (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile Fs δ) (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (sl : ℕ → RegularSlice Fs.observation)
    (x : ∀ i, ((sliceSlab Fs (sl i)).restrictIncoming le_rfl (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqQ : ∀ i, (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ ≤ (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
    (hqlim : Tendsto (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹ / (sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val) atTop (𝓝 0))
    {alpha : ℝ} (halpha : 0 < alpha) (halpha1 : alpha < 1 / 11)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (Geometry.Neck.neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64))
    {rho : ℝ} (hrho : 0 < rho) (f : ℕ → ℕ) (hf : StrictMono f)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 rho))
    (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((sliceSlab Fs (sl i)).restrictIncoming le_rfl (sliceSlab Fs (sl i)).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((sliceSlab Fs (sl i)).flow.scalar (sl i).time (x i).val)
              (zero_lt_one.trans_le (hQ i)) ((sliceSlab Fs (sl i)).endpointTerminalLimitMetric ((sliceHistory Fs (sl i)).stage (Fin.last (sliceHistory Fs (sl i)).eventCount))).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hradial : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (hcompact : ∀ R : ℝ, 0 ≤ R → R < rho →
      IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R))
    (hcapture : ∀ n, riemannianClosedBallOf
      (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (r n) ⊆ F.target n)
    (hlower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ F.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      (1 - ε) * Pl.metric.inner y v v ≤
        (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
          (zero_lt_one.trans_le (hQ (f n)))
          ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric).inner (F.map n y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F.map n) y v))
    (z : ∀ n, ((sliceSlab Fs (sl (f n))).restrictIncoming le_rfl (sliceSlab Fs (sl (f n))).lt le_rfl).terminalRegularOpen)
    (hfinite : ∀ n, riemannianEDistOf
      (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n) ≠ ⊤)
    (hdist : Tendsto (fun n => (riemannianEDistOf
      (scaleMetric ((sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val)
        (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric)
      (x (f n)) (z n)).toReal) atTop (𝓝 rho))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((sliceSlab Fs (sl (f n))).endpointTerminalLimitMetric ((sliceHistory Fs (sl (f n))).stage (Fin.last (sliceHistory Fs (sl (f n))).eventCount))).metric (z n) /
        (sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop)
    (hQlim : Tendsto (fun n => (sliceSlab Fs (sl (f n))).flow.scalar (sl (f n)).time (x (f n)).val) atTop atTop) :
    ∃ (LM : Type u) (_ : MetricSpace LM) (_ : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace LM)
      (_ : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ LM) (_ : SigmaCompactSpace LM)
      (gL : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel LM) (x₀ : LM),
      (∀ a b : LM, edist a b = riemannianEDistOf gL a b) ∧
      (∀ z : LM, SectionalBoundedBelowAt gL z 0) ∧
      ∃ γ : ℝ → LM, γ 0 = x₀ ∧
        (∀ t₁ ∈ Ico (0 : ℝ) rho, ∀ t₂ ∈ Ico (0 : ℝ) rho,
          riemannianEDistOf gL (γ t₁) (γ t₂) = ENNReal.ofReal |t₁ - t₂|) ∧
        Tendsto (fun t => metricScalarAt gL (γ t)) (𝓝[<] rho) atTop ∧
        ∃ t₀ : ℝ, 0 ≤ t₀ ∧ t₀ < rho ∧ ∀ t ∈ Ico t₀ rho, Nonempty (Geometry.Neck.SpatialNeck gL alpha (γ t)) := by
  obtain ⟨phi, hadm, hphi⟩ := slice_pinching Hp
  exact b12_of_escape_limit
    (fun i => (sliceHistory Fs (sl i)).stage (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sliceHistory Fs (sl i)).time (Fin.last (sliceHistory Fs (sl i)).eventCount))
    (fun i => (sl i).time) (fun i => sliceSlab Fs (sl i)) Ctime
    ⟨Hp.C2, by linarith [Hp.C2_ge_one]⟩ (fun i => (Hp.parameters.neckRadius (sl i).time ^ 2)⁻¹)
    (fun i y t ht hq => sliceSlab_derivative Hp (sl i) Ctime _ hP2 le_rfl y t ht hq)
    (fun i y t ht hq v => sliceSlab_gradient Hp (sl i) _ le_rfl y t ht hq v)
    x hQ hqQ hqlim halpha halpha1 heps (fun i y hy => sliceSlab_canonical Hp (sl i) y hy)
    hrho f hf r hr hrlim Pl F M hcanonical hradial hcompact hcapture hlower z hfinite hdist hhigh
    hadm (fun i => (hphi (sl i)).2.2) hQlim

end DifferentialGeometry.RicciFlow.LongTime

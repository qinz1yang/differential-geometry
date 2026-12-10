module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HtraceU
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ConeEndContradiction

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison Set Filter Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem no_escape_of_cone_end (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hKcap :
      ∀ A : ℝ, 0 < A → ∃ Q _T θ : ℝ, 1 ≤ Q ∧ 0 < θ ∧ ∀ Dcap : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap →
        ∃ T' : ℝ, ∀ s : RegularSlice F.observation, T' ≤ s.time → ∀ T₀ : ℝ, T' ≤ T₀ → T₀ ≤ s.time →
        ∀ (p : CutoffParameters)
          (records : ∀ i : Fin (sliceHistory F s).eventCount,
            T₀ - θ ≤ (sliceHistory F s).time i.succ →
            GeometricCutoffRecord (sliceHistory F s).toHistory i p),
          (p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
            p.fixed = Hp.parameters.fixed ∧ p.recenterConstant = Hp.parameters.recenterConstant ∧
            32 * (Dcap + 1 + 4 * A) + 2 ≤ p.modelRadius ∧
            (∀ i hi b, LongTime.linkedCanonicalWindow ((records i hi).static b))) →
          ∀ y : s.stage.Carrier,
          (∃ (j : Fin (sliceHistory F s).eventCount)
              (hj : T₀ - θ ≤ (sliceHistory F s).time j.succ)
              (hl : j.succ ≤ Fin.last (sliceHistory F s).eventCount)
              (B : BackwardPointTrace (sliceHistory F s).toHistory j.succ
                (Fin.last (sliceHistory F s).eventCount) hl y)
              (b : ((sliceHistory F s).toHistory.event j).RetainedBoundaryIndex)
              (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
              B.point j.succ le_rfl hl = ((records j hj).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
                s.time - (sliceHistory F s).time j.succ ≤
                  θ * (((records j hj).static b).neck.scale)⁻¹) →
          ∀ z ∈ riemannianBallOf s.metric y (A / Real.sqrt (metricScalarAt s.metric y)),
            metricScalarAt s.metric z ≤ Q * metricScalarAt s.metric y)
    (Ctime : ℝ≥0) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (heps : 13000 * (13000 * Hp.epsilon) ≤
      min (Geometry.Neck.neckModelTolerance ((1 / 4000000 : ℝ) / 26000)) (((1 / 4000000 : ℝ) / 26000) / 64))
    (hA1 : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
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
                (riemannianBallOf (s n).metric p (ℓ / Real.sqrt (metricScalarAt (s n).metric (y n))))))
    (hA2 : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPtU Hp hKcap A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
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
          (∃ src : ℕ → Set LM, (∀ k, IsOpen (src k)) ∧ (∀ K : Set LM, IsCompact K → ∀ᶠ k in atTop, K ⊆ src k) ∧
            (∀ k, x₀ ∈ src k) ∧ (∀ k, ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k) (src k))) ∧
          (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ - (Real.sqrt 2)⁻¹ / 4)) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (y (f k)) (φ k x)).toReal -
              (riemannianEDistOf gL x₀ x).toReal| < ε) ∧
          (∀ K : Set LM, IsCompact K →
            (∀ x ∈ K, riemannianEDistOf gL x₀ x < ENNReal.ofReal ((ρ - (Real.sqrt 2)⁻¹ / 4) / 3)) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K, ∀ x' ∈ K,
              |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                  (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
                (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)))
    (hE : ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPtU Hp hKcap A (s n) (y n)) →
      (∀ n, 1 ≤ metricScalarAt (s n).metric (y n)) →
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
          (∃ src : ℕ → Set LM, (∀ k, IsOpen (src k)) ∧ (∀ K : Set LM, IsCompact K → ∀ᶠ k in atTop, K ⊆ src k) ∧
            (∀ k, x₀ ∈ src k) ∧ (∀ k, ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (φ k) (src k))) ∧
          (∀ k, φ k x₀ = y (f k)) ∧
          (∀ x : LM, riemannianEDistOf gL x₀ x < ENNReal.ofReal (ρ - (Real.sqrt 2)⁻¹ / 4)) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → IsCompact (riemannianClosedBallOf gL x₀ r)) ∧
          (∀ K : Set LM, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K,
            |metricScalarAt (s (f k)).metric (φ k x) / metricScalarAt (s (f k)).metric (y (f k)) - metricScalarAt gL x| < ε ∧
            |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                (riemannianEDistOf (s (f k)).metric (y (f k)) (φ k x)).toReal -
              (riemannianEDistOf gL x₀ x).toReal| < ε) ∧
          (∀ K : Set LM, IsCompact K →
            (∀ x ∈ K, riemannianEDistOf gL x₀ x < ENNReal.ofReal ((ρ - (Real.sqrt 2)⁻¹ / 4) / 3)) →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ K, ∀ x' ∈ K,
              |Real.sqrt (metricScalarAt (s (f k)).metric (y (f k))) *
                  (riemannianEDistOf (s (f k)).metric (φ k x) (φ k x')).toReal -
                (riemannianEDistOf gL x x').toReal| < ε) ∧
          (∀ x : LM, SectionalBoundedBelowAt gL x 0) ∧
          (∀ r : ℝ, r < ρ - (Real.sqrt 2)⁻¹ / 4 → ∃ C : ℝ, ∀ x : LM,
            riemannianEDistOf gL x₀ x < ENNReal.ofReal r → metricScalarAt gL x ≤ C)) →
      (∃ (x : ∀ i, ((sliceSlab F (s i)).restrictIncoming le_rfl
            (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen)
          (hQ : ∀ i, 1 ≤ (sliceSlab F (s i)).flow.scalar (s i).time (x i).val),
        (∀ i, (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ ≤
          (sliceSlab F (s i)).flow.scalar (s i).time (x i).val) ∧
        Tendsto (fun i => (Hp.parameters.neckRadius (s i).time ^ 2)⁻¹ /
          (sliceSlab F (s i)).flow.scalar (s i).time (x i).val) atTop (𝓝 0) ∧
        ∃ (rho : ℝ) (_ : 0 < rho) (f : ℕ → ℕ) (_ : StrictMono f) (r : ℕ → ℝ) (_ : ∀ n, 0 < r n)
          (_ : Tendsto r atTop (𝓝 rho)) (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (Fc : Convergence.PointedRiemannianConvergenceMaps
            ({ obj := fun i =>
                { M := ((sliceSlab F (s i)).restrictIncoming le_rfl
                    (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen
                  basepoint := x i
                  metric := scaleMetric ((sliceSlab F (s i)).flow.scalar (s i).time (x i).val)
                    (zero_lt_one.trans_le (hQ i))
                    ((sliceSlab F (s i)).endpointTerminalLimitMetric
                      ((sliceHistory F (s i)).stage
                        (Fin.last (sliceHistory F (s i)).eventCount))).metric } } :
              PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
          (Mc : Convergence.MetricConvergenceData Fc),
          (∀ n, Mc.domain n = CanonicalMetricCompactness.canonicalSourceData Fc n) ∧
          (∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho) ∧
          (∀ R : ℝ, 0 ≤ R → R < rho →
            IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
          (∀ n, riemannianClosedBallOf
            (scaleMetric ((sliceSlab F (s (f n))).flow.scalar (s (f n)).time (x (f n)).val)
              (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab F (s (f n))).endpointTerminalLimitMetric ((sliceHistory F (s (f n))).stage (Fin.last (sliceHistory F (s (f n))).eventCount))).metric)
            (x (f n)) (r n) ⊆ Fc.target n) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ y ∈ Fc.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
            (1 - ε) * Pl.metric.inner y v v ≤
              (scaleMetric ((sliceSlab F (s (f n))).flow.scalar (s (f n)).time (x (f n)).val)
                (zero_lt_one.trans_le (hQ (f n)))
                ((sliceSlab F (s (f n))).endpointTerminalLimitMetric ((sliceHistory F (s (f n))).stage (Fin.last (sliceHistory F (s (f n))).eventCount))).metric).inner (Fc.map n y)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fc.map n) y v)
                (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Fc.map n) y v)) ∧
          ∃ zz : ∀ n, ((sliceSlab F (s (f n))).restrictIncoming le_rfl (sliceSlab F (s (f n))).lt le_rfl).terminalRegularOpen,
          (∀ n, riemannianEDistOf
            (scaleMetric ((sliceSlab F (s (f n))).flow.scalar (s (f n)).time (x (f n)).val)
              (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab F (s (f n))).endpointTerminalLimitMetric ((sliceHistory F (s (f n))).stage (Fin.last (sliceHistory F (s (f n))).eventCount))).metric)
            (x (f n)) (zz n) ≠ ⊤) ∧
          (Tendsto (fun n => (riemannianEDistOf
            (scaleMetric ((sliceSlab F (s (f n))).flow.scalar (s (f n)).time (x (f n)).val)
              (zero_lt_one.trans_le (hQ (f n))) ((sliceSlab F (s (f n))).endpointTerminalLimitMetric ((sliceHistory F (s (f n))).stage (Fin.last (sliceHistory F (s (f n))).eventCount))).metric)
            (x (f n)) (zz n)).toReal) atTop (𝓝 rho)) ∧
          (Tendsto (fun n => metricScalarAt
            ((sliceSlab F (s (f n))).endpointTerminalLimitMetric ((sliceHistory F (s (f n))).stage (Fin.last (sliceHistory F (s (f n))).eventCount))).metric (zz n) /
              (sliceSlab F (s (f n))).flow.scalar (s (f n)).time (x (f n)).val) atTop atTop) ∧
          (Tendsto (fun n => (sliceSlab F (s (f n))).flow.scalar (s (f n)).time (x (f n)).val) atTop atTop) ∧
          ∃ (κ : ℝ) (σ : ℕ → ℝ), (0 < κ) ∧
          (Tendsto (fun i => σ i *
            Real.sqrt ((sliceSlab F (s i)).flow.scalar (s i).time (x i).val)) atTop atTop) ∧
          (∀ i (w : ((sliceSlab F (s i)).restrictIncoming le_rfl
              (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen),
            riemannianEDistOf ((sliceSlab F (s i)).endpointTerminalLimitMetric
              ((sliceHistory F (s i)).stage
                (Fin.last (sliceHistory F (s i)).eventCount))).metric (x i) w <
              ENNReal.ofReal (σ i) →
            ∀ b : ℝ, 0 < b → b ≤ σ i →
              ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
                riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
                  ((sliceSlab F (s i)).restrictIncoming le_rfl
                    (sliceSlab F (s i)).lt le_rfl).terminalRegularOpen
                  ((sliceSlab F (s i)).endpointTerminalLimitMetric
                    ((sliceHistory F (s i)).stage
                      (Fin.last (sliceHistory F (s i)).eventCount))).metric
                  (riemannianBallOf ((sliceSlab F (s i)).endpointTerminalLimitMetric
                    ((sliceHistory F (s i)).stage
                      (Fin.last (sliceHistory F (s i)).eventCount))).metric w b)) ∧
          (∀ xW : ℕ → Pl.M, Tendsto (fun n => metricScalarAt Pl.metric (xW n)) atTop atTop →
            ∃ θ₂ : ℝ, 0 < θ₂ ∧ ∀ m, ∀ᶠ n in atTop,
              ∃ first : Fin ((sliceHistory F (s (f n))).eventCount + 1),
                (sliceHistory F (s (f n))).time first ≤ (s (f n)).time - θ₂ /
                  (sliceSlab F (s (f n))).flow.scalar (s (f n)).time (Fc.map n (xW m)).val ∧
                ∀ w ∈ riemannianBallOf ((sliceSlab F (s (f n))).flow.metric (s (f n)).time)
                  (Fc.map n (xW m)).val
                  (Real.sqrt ((sliceSlab F (s (f n))).flow.scalar (s (f n)).time
                    (Fc.map n (xW m)).val))⁻¹,
                  Nonempty (BackwardPointTrace (sliceHistory F (s (f n))).toHistory first
                    (Fin.last (sliceHistory F (s (f n))).eventCount) (Fin.le_last first) w)))) :
    ∀ A : ℝ, 0 < A → ∀ (s : ℕ → RegularSlice F.observation)
      (y z : ∀ n, (s n).stage.Carrier) (ρ : ℝ),
      Tendsto (fun n => (s n).time) atTop atTop →
      (∀ n, (Hp.parameters.neckRadius (s n).time ^ 2)⁻¹ ≤
        metricScalarAt (s n).metric (y n)) →
      Tendsto (fun n => metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ n, ¬ capPtU Hp hKcap A (s n) (y n)) →
      0 ≤ ρ → ρ ≤ A →
      (∀ n, z n ∈ riemannianBallOf (s n).metric (y n)
        (A / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      Tendsto (fun n => metricScalarAt (s n).metric (z n) /
        metricScalarAt (s n).metric (y n)) atTop atTop →
      (∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
        ∀ w ∈ riemannianBallOf (s n).metric (y n)
          (r / Real.sqrt (metricScalarAt (s n).metric (y n))),
          metricScalarAt (s n).metric w ≤ C * metricScalarAt (s n).metric (y n)) →
      (∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z n ∈ riemannianBallOf (s n).metric (y n)
        (r / Real.sqrt (metricScalarAt (s n).metric (y n)))) →
      1 / 4 ≤ ρ →
      False := by
  intro A hA s y z ρ h1 h2 h3 h4 h5 h6 _ h8 h9 h10 h11
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually_ge_atTop 1)
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  have g9 : ∀ r : ℝ, r < ρ → ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ w ∈ riemannianBallOf (s (n + N)).metric (y (n + N))
        (r / Real.sqrt (metricScalarAt (s (n + N)).metric (y (n + N)))),
        metricScalarAt (s (n + N)).metric w ≤ C * metricScalarAt (s (n + N)).metric (y (n + N)) :=
    fun r hr => (h9 r hr).imp fun _ hC => hsh.eventually hC
  have g10 : ∀ r : ℝ, ρ < r → ∀ᶠ n in atTop, z (n + N) ∈ riemannianBallOf (s (n + N)).metric
      (y (n + N)) (r / Real.sqrt (metricScalarAt (s (n + N)).metric (y (n + N)))) :=
    fun r hr => hsh.eventually (h10 r hr)
  have a1 := hA1 A hA (fun n => s (n + N)) (fun n => y (n + N)) (fun n => z (n + N)) ρ
    (h1.comp hsh) (fun n => h2 (n + N)) (h3.comp hsh) h5 h6 (h8.comp hsh) g9 g10 h11
  have a2 := hA2 A hA (fun n => s (n + N)) (fun n => y (n + N)) ρ
    (h1.comp hsh) (fun n => h2 (n + N)) (h3.comp hsh) (fun n => h4 (n + N)) h5 h6 g9 h11 a1
  have produced :=
    hE A hA (fun n => s (n + N)) (fun n => y (n + N)) (fun n => z (n + N)) ρ
      (h1.comp hsh) (fun n => h2 (n + N)) (h3.comp hsh) (fun n => h4 (n + N))
      (fun n => hN (n + N) (Nat.le_add_left N n)) h5 h6 (h8.comp hsh) g9 g10 h11 a1 a2
  clear hA1 hA2 hE a1 a2
  obtain ⟨x, hQ, hqQ, hqlim, rho, hrho, f, hf, r, hr, hrlim, Pl, Fc, Mc, hcan, hradial, hcompact,
    hcapture, hlower, zz, hfinite, hdist, hhigh, hQlim, κ, σ, hκ, hσlim, hloc, htrace⟩ := produced
  exact hC2 Hp Ctime hP2 (fun n => s (n + N)) x hQ hqQ hqlim (alpha := 1 / 4000000)
    (by norm_num) (by norm_num) heps hrho f hf r hr hrlim Pl Fc Mc hcan hradial hcompact hcapture
    hlower zz hfinite hdist hhigh hQlim σ hκ hσlim hloc htrace

end DifferentialGeometry.RicciFlow.LongTime

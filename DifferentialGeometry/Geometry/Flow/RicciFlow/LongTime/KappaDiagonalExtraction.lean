module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Scaling
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormBridge
public import DifferentialGeometry.Geometry.Metric.Scaling.Volume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AncientTimeControlFromTracedSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalAncientLimitNoncollapse
public import DifferentialGeometry.Topology.Sequences.EventualDiagonal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open Perelman.CanonicalNeighborhood (IsAncientKappaSolution PointedFlowScalarAtBase
  ancientTimeInterval)
open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

namespace ObservedHistory

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {H : ℕ → ObservedHistory.{u}} {t : ∀ n, Icc (0 : ℝ) (H n).horizon}
  {y : ∀ n, ((H n).stageAt (t n)).Carrier} {R : ℕ → ℝ} {hR : ∀ n, 0 < R n} {κ : ℝ}

theorem exists_slow_level
    (hK : ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
            (ϱ / Real.sqrt (R n)) →
          ENNReal.ofReal (κ * ϱ ^ 3) ≤
            Geometry.Collapse.ballVolume
              (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ)
    (M : ℕ → ℝ) (hM : Tendsto M atTop atTop) :
    ∃ m : ℕ → ℝ, Tendsto m atTop atTop ∧ (∀ n, m n ≤ M n) ∧ ∀ᶠ n in atTop,
    ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
        (m n / Real.sqrt (R n)),
    ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - m n / R n ≤ v →
    ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
      ((H n).activeStage_mono hvt) x,
    ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ m n →
      (H n).isParabolicallyRmControlledBall v
        (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
        (ϱ / Real.sqrt (R n)) →
      ENNReal.ofReal (κ * ϱ ^ 3) ≤
        Geometry.Collapse.ballVolume
          (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ := by
  have hk1 : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + 1 := fun k => by positivity
  let P : ℝ → ℕ → Prop := fun a n =>
    ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
        (a / Real.sqrt (R n)),
    ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - a / R n ≤ v →
    ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
      ((H n).activeStage_mono hvt) x,
    ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ a →
      (H n).isParabolicallyRmControlledBall v
        (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
        (ϱ / Real.sqrt (R n)) →
      ENNReal.ofReal (κ * ϱ ^ 3) ≤
        Geometry.Collapse.ballVolume
          (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ
  have hP : ∀ k : ℕ, ∀ᶠ n in atTop, P ((k : ℝ) + 1) n :=
    fun k => hK ((k : ℝ) + 1) ((k : ℝ) + 1) ((k : ℝ) + 1) (hk1 k) (hk1 k) (hk1 k)
  have hmono : ∀ {a b : ℝ} {n : ℕ}, b ≤ a → P a n → P b n := by
    intro a b n hba hPa x hx v hvt hv tr ϱ hϱ0 hϱ hball
    have hx' := riemannianBallOf_mono _ _
      (div_le_div_of_nonneg_right hba (Real.sqrt_nonneg _)) hx
    have hv' : (t n : ℝ) - a / R n ≤ v :=
      (sub_le_sub_left (div_le_div_of_nonneg_right hba (hR n).le) _).trans hv
    exact hPa x hx' v hvt hv' tr ϱ hϱ0 (hϱ.trans hba) hball
  let Q : ℕ → ℕ → Prop := fun k n => P ((k : ℝ) + 1) n
  obtain ⟨j, hj, hev⟩ :=
    Filter.exists_tendsto_atTop_eventually_diagonal (P := Q) hP
  have hjR : Tendsto (fun n : ℕ => (j n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hj).atTop_add tendsto_const_nhds
  refine ⟨fun n => min (M n) ((j n : ℝ) + 1), ?_, fun n => min_le_left _ _, ?_⟩
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hM.eventually_ge_atTop b, hjR.eventually_ge_atTop b] with n h1 h2
    exact le_min h1 h2
  · filter_upwards [hev] with n hn
    exact hmono (min_le_right _ _) hn

theorem exists_tracedKappa_le
    (hK : ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
            (ϱ / Real.sqrt (R n)) →
          ENNReal.ofReal (κ * ϱ ^ 3) ≤
            Geometry.Collapse.ballVolume
              (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ)
    (σ : ℕ → ℝ) (hσ : Tendsto (fun n => σ n * Real.sqrt (R n)) atTop atTop) :
    ∃ ρnc : ℕ → ℝ, (∀ n, ρnc n ≤ σ n) ∧
      Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop ∧
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            Geometry.Collapse.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' := by
  obtain ⟨m, hm, hmM, hev⟩ := exists_slow_level hK _ hσ
  have hsR : ∀ n, 0 < Real.sqrt (R n) := fun n => Real.sqrt_pos.mpr (hR n)
  refine ⟨fun n => m n / Real.sqrt (R n), fun n => ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (hsR n)]
    exact hmM n
  · have hfun : (fun n => m n / Real.sqrt (R n) * Real.sqrt (R n)) = m :=
      funext fun n => div_mul_cancel₀ _ (hsR n).ne'
    rw [hfun]
    exact hm
  · intro D T hD hT
    filter_upwards [hev, hm.eventually_ge_atTop (max D T)] with n hn hmn
    intro x hx v hvt hv tr r'' hr0 hr hball
    have hx' := riemannianBallOf_mono _ _
      (div_le_div_of_nonneg_right ((le_max_left D T).trans hmn) (Real.sqrt_nonneg _)) hx
    have hv' : (t n : ℝ) - m n / R n ≤ v := by
      linarith [div_le_div_of_nonneg_right ((le_max_right D T).trans hmn) (hR n).le]
    have hr' : r'' ≤ m n / Real.sqrt (R n) := hr
    have hϱ : Real.sqrt (R n) * r'' ≤ m n := by
      have := (le_div_iff₀ (hsR n)).1 hr'
      linarith
    have hball' : (H n).isParabolicallyRmControlledBall v
        (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
        (Real.sqrt (R n) * r'' / Real.sqrt (R n)) := by
      rw [mul_div_cancel_left₀ _ (hsR n).ne']
      exact hball
    have h := hn x hx' v hvt hv' tr (Real.sqrt (R n) * r'') (mul_pos (hsR n) hr0) hϱ hball'
    have hfin : Module.finrank ℝ ThreeSpace = 3 := by simp
    exact (Geometry.Riemannian.le_ballVolume_scaleMetric_iff hfin (R n) (hR n)).1 h

theorem exists_tracedKappa_of_kseq
    (hK : ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
            (ϱ / Real.sqrt (R n)) →
          ENNReal.ofReal (κ * ϱ ^ 3) ≤
            Geometry.Collapse.ballVolume
              (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ) :
    ∃ ρnc : ℕ → ℝ, Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop ∧
      ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            Geometry.Collapse.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' := by
  have hsR : ∀ n, 0 < Real.sqrt (R n) := fun n => Real.sqrt_pos.mpr (hR n)
  have hσ : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Real.sqrt (R n) * Real.sqrt (R n))
      atTop atTop := by
    have hfun : (fun n : ℕ => ((n : ℝ) + 1) / Real.sqrt (R n) * Real.sqrt (R n)) =
        fun n : ℕ => (n : ℝ) + 1 := funext fun n => div_mul_cancel₀ _ (hsR n).ne'
    rw [hfun]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨ρnc, -, hradii, hkappa⟩ := exists_tracedKappa_le hK _ hσ
  exact ⟨ρnc, hradii, hkappa⟩

theorem exists_local_ancient_limit_kappa_noncollapsed_of_kseq
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop)
    (htraced : ∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
        Integral.Measure.riemannianVolumeMeasure ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (R n))))
    {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
        ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
          (H n).isParabolicallyRmControlledBall v
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
            (ϱ / Real.sqrt (R n)) →
          ENNReal.ofReal (κ * ϱ ^ 3) ≤
            Geometry.Collapse.ballVolume
              (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v)
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))))) :
    let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (R n) (hR n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
        (_ : PointedRiemannianConvergenceMaps X P f),
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∃ (G : ℝ → SmoothRiemannianMetric ThreeModel P.M)
          (_ : IsSolutionOn ({ base.metric := G } : SolutionOn (I := ThreeModel) (M := P.M)
            ancientTimeInterval)),
          G 0 = P.metric ∧
          ∀ ρ : ℝ, 0 < ρ → Perelman.ParabolicallyKappaNoncollapsedBelowScale
            ({ base.metric := G } : SolutionOn (I := ThreeModel) (M := P.M)
              ancientTimeInterval) (κ / 250) ρ := by
  obtain ⟨ρnc, hradii, hkappa⟩ := exists_tracedKappa_of_kseq hK
  exact exists_local_ancient_limit_kappa_noncollapsed H t y R hR hRlim htraced hr₀ hw hseed
    hκ ρnc hradii hkappa hPhi hpinch

theorem exists_eventually_hasSpatialCanonicalTimeControl_of_kseq :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ epsW →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
      (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n),
      (∀ n, metricScalarAt ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n) = R n) →
      Tendsto R atTop atTop →
      (∀ A T : ℝ, 0 < A → 0 < T → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (H n).isTracedRegion (t n) (y n) (A / Real.sqrt (R n)) (T / R n) (K * R n)) →
      ∀ {r₀ w : ℝ}, 0 < r₀ → 0 < w →
      (∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Integral.Measure.riemannianVolumeMeasure ThreeModel ((H n).stageAt (t n)).Carrier
            ((H n).stageMetric ((H n).activeStage (t n)) (t n))
            (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
              (r₀ / Real.sqrt (R n)))) →
      ∀ {κ : ℝ}, 0 < κ →
      (∀ D L B : ℝ, 0 < D → 0 < L → 0 < B → ∀ᶠ n in atTop,
          ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
              (D / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - B / R n ≤ v →
          ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
            ((H n).activeStage_mono hvt) x,
          ∀ ϱ : ℝ, 0 < ϱ → ϱ ≤ L →
            (H n).isParabolicallyRmControlledBall v
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
              (ϱ / Real.sqrt (R n)) →
            ENNReal.ofReal (κ * ϱ ^ 3) ≤
              Geometry.Collapse.ballVolume
                (scaleMetric (R n) (hR n) ((H n).stageMetric ((H n).activeStage v) v))
                (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ϱ) →
      ∀ {Phi : ℝ → ℝ}, DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))))) →
      ∀ {C1s C2s Cs Cq : ℝ} {Ctime : ℝ≥0} {qs qcan : ℕ → ℝ},
      (∀ n, qs n ≤ Cs * R n) → (∀ n, qcan n ≤ Cq * R n) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        (v : ℝ) < t n → (H n).time ((H n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) ε C1s C2s
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε) →
      (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
        (v : ℝ) < t n → (H n).time ((H n).activeStage v) < v →
        ∀ tr : BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
          ((H n).activeStage_mono hvt) x,
          qcan n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
          |derivWithin (fun v' => metricScalarAt ((H n).stageMetric ((H n).activeStage v) v')
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
            (Iic (v : ℝ)) v| ≤
            Ctime * metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
              (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) ^ 2) →
    let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (R n) (hR n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    (∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
        (_ : PointedRiemannianConvergenceMaps X P f)
        (G : ℝ → SmoothRiemannianMetric ThreeModel P.M)
        (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := ThreeModel) (M := P.M)
          ancientTimeInterval)),
        IsAncientKappaSolution (κ / 250 / 30 ^ 3) (flowOfMetric ancientTimeInterval P G hG) ∧
        PointedFlowScalarAtBase (flowOfMetric ancientTimeInterval P G hG) 1) ∧
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
      (H (ψ i)).HasSpatialCanonicalTimeControl ε C C C.toNNReal (t (ψ i)) (y (ψ i)) := by
  obtain ⟨epsW, hepsW, hB⟩ :=
    exists_eventually_hasSpatialCanonicalTimeControl_of_traced_seed.{u}
  refine ⟨epsW, hepsW, fun ε hε hsmall hεW => ?_⟩
  obtain ⟨C, hC, hB'⟩ := hB ε hε hsmall hεW
  refine ⟨C, hC, ?_⟩
  intro H t y R hR hscal hRlim htraced r₀ w hr₀ hw hseed κ hκ hK Phi hPhi hpinch
    C1s C2s Cs Cq Ctime qs qcan hqs hqcan hwit hderiv
  obtain ⟨ρnc, hradii, hkappa⟩ := exists_tracedKappa_of_kseq hK
  exact hB' H t y R hR hscal hRlim htraced hr₀ hw hseed hκ ρnc hradii hkappa hPhi hpinch
    hqs hqcan hwit hderiv

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

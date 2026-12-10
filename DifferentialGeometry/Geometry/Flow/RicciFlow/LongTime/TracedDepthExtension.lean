module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AncientTimeControlFromTracedSeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CrossingWindowAnchorBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CrossingWindowAnchorBound2
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedRegionAncientLimitNeckAlternatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedRegionLocalLimitDepthSchedule
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingContinuationLeaf
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingContinuationLeaf
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

section TracedRegionTimeZeroScalarBound
set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (scaleMetric_restrictOpen riemannianBallOf_scaleMetric_eq)

universe u

section LimitPullback

open TopologicalSpace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

end LimitPullback


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.Geometry.Neck (neckModelTolerance)
open DifferentialGeometry.Geometry.Neck (neckModelTolerance_le)
open DifferentialGeometry.Geometry.Metric (monotone_and_cover_of_riemannianBallOf_eq)
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives)
open DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology (neck_alternatives_of_local_flow_limit_at_shifted_times)
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence (tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz)

attribute [local instance] DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

theorem exists_subseq_scalar_le_on_normalized_balls_of_depth_schedule_local
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k ≤ 1)
    (htraced : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (τ k / R n)
        (K * R n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (R n))))
    {κ : ℝ} (hκ : 0 < κ) (ρnc : ℕ → ℝ)
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (H n).isParabolicallyRmControlledBall v
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v)
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt))
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)))))
    {eps C1 C2 Cq : ℝ} (heps0 : 0 < eps) (heps : eps ≤ Surgery.Topology.crossingNeckAccuracy.{u}) {qs : ℕ → ℝ}
    (hqs : ∀ n, qs n ≤ R n * Cq)
    (hwit : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - T / R n ≤ v →
      (v : ℝ) < t n → (H n).time ((H n).activeStage v) < v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x,
        qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v)
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) →
        ∃ Wt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) eps C1 C2
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)),
          Wt.capTubeHasNeckChart eps) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i)))
          (t (ψ i))) (y (ψ i)) (A / Real.sqrt (R (ψ i))),
        metricScalarAt ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i))) (t (ψ i))) x ≤
          C₀ * R (ψ i) := by
  obtain ⟨W, h, hblock, hlip, -, hlow, hpinchW, -, f, hf, P, F, ⟨Cd, hcan⟩, hPc, hconn,
      -, V, N, hV, hVF, φ, hφ, hφF, Gloc, hG0, -, -, ψ₁, hψ₁, hconv⟩ :=
    exists_local_pointed_flow_limits_of_depth_schedule
      H t y R hR hRlim τ hτ htraced hr₀ hw hseed hκ ρnc hkappa hPhi hpinch
  let _ : ConnectedSpace P.M := hconn
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hβτ : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k := fun k =>
    mul_pos (by positivity) (hτ k)
  have hβτle : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k ≤ τ k := fun k => by
    have h1 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.add_le_add_left (by decide : 1 ≤ 2) k
    calc
      _ ≤ 1 * τ k := mul_le_mul_of_nonneg_right h1 (hτ k).le
      _ = τ k := one_mul _
  have hconv0 := fun k (K' : Set (V k)) (hK' : IsCompact K') p η (hη : 0 < η) =>
    (hconv k K' hK' p η hη).imp fun _ hj i hi => (hj i hi).imp fun _ hb => by
      have h1 := hb 0 ⟨neg_nonpos.mpr (hβτ k).le, le_rfl⟩
      rw [hG0 k] at h1
      exact h1
  have hcone := DifferentialGeometry.Geometry.Compactness.CheegerGromov.curvatureOperator_nonnegative_of_local_pinching_limit
    (h := fun k n _ => h k n 0) (G := fun _ => P.metric) hf hVmono hVcover hψ₁
    (fun k K' hK' p η hη => (hconv0 k K' hK' p η hη).imp fun _ hj i hi =>
      (hj i hi).imp fun _ hb _ _ => hb) hRlim hPhi
    (fun k => (hpinchW k).mono fun n hn _ _ x => hn 0 ⟨neg_nonpos.mpr (hτ k).le, le_rfl⟩ x)
    0 le_rfl
  have hcompl : RiemannianMetricComplete P.metric :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete P hPc⟩
  let E' : ℕ → Set ℝ := fun m => Iic 0 ∩
    ({s | (t m : ℝ) ≤ t m + s / R m} ∪ {s | ∃ i, t m + s / R m = (H m).time i})
  have hEs : ∀ m s, s ≤ 0 → s ∉ E' m →
      t m + s / R m < t m ∧ ∀ i, t m + s / R m ≠ (H m).time i := by
    intro m s hs hsE
    simp only [E', mem_inter_iff, mem_Iic, mem_union, mem_ofPred_eq, not_and, not_or,
      not_exists] at hsE
    obtain ⟨h1, h2⟩ := hsE hs
    exact ⟨not_le.mp h1, h2⟩
  have hE' : ∀ m, (E' m \ Icc (-(0 : ℝ)) 0).Finite := by
    intro m
    refine (Set.finite_range fun i : Fin ((H m).eventCount + 1) =>
      R m * ((H m).time i - t m)).subset ?_
    rintro s ⟨⟨hs0, hs⟩, hsI⟩
    have hs0 : s ≤ 0 := hs0
    have hRm := hR m
    rcases hs with hs | ⟨i, hi⟩
    · refine absurd ⟨?_, hs0⟩ hsI
      have hs1 : (t m : ℝ) ≤ t m + s / R m := hs
      have hsR : 0 ≤ s / R m := by linarith only [hs1]
      have hsn : 0 ≤ s := by
        by_contra hneg
        exact (not_lt_of_ge hsR) (div_neg_of_neg_of_pos (not_le.mp hneg) hRm)
      simpa only [neg_zero] using hsn
    · refine ⟨i, ?_⟩
      have : s / R m = (H m).time i - t m := by linarith only [hi]
      change R m * ((H m).time i - t m) = s
      rw [← this, mul_div_assoc']
      exact mul_div_cancel_left₀ s hRm.ne'
  obtain ⟨σ₀, hσ₀, hσ₀E⟩ := exists_tendsto_forall_notMem_of_finite_diff_Icc (ζ := fun _ => (0 : ℝ))
    tendsto_const_nhds hE' le_rfl
  obtain ⟨D, hD, hB6⟩ := exists_neckAlternatives_of_survivor_maps_local.{u}
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (max (2 * |C1|) C2) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_left _ _
  have hC0 : max (2 * |C1|) C2 ≤ C := hC ▸ le_max_right _ _
  have hC00 : 0 ≤ max (2 * |C1|) C2 := le_max_of_le_left (by positivity)
  have hDe : 0 ≤ D + 2 * eps⁻¹ := by linarith only [hD, inv_pos.mpr heps0]
  obtain ⟨qW, hqW⟩ : ∃ qW : ℝ,
      qW = max Cq ((Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C)) ^ 2) := ⟨_, rfl⟩
  have hxnn : 0 ≤ Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C) :=
    mul_nonneg (Real.exp_pos 1).le
      (add_nonneg (zero_le_one.trans hC1) (mul_nonneg hDe (Real.sqrt_nonneg _)))
  have hqWsq : (Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C)) ^ 2 ≤ qW :=
    hqW ▸ le_max_right _ _
  have hqWs : Cq ≤ qW := hqW ▸ le_max_left _ _
  have hqW0 : 0 ≤ qW := (sq_nonneg _).trans hqWsq
  have he2 : Real.exp 1 ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  obtain ⟨hη₀, hslice⟩ :=
    (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose_spec
  let η₀ := (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose
  have hη₀def : η₀ =
      (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose := rfl
  let alpha := min (η₀ / 2) (1 / 44)
  have halpha_def : alpha = min (η₀ / 2) (1 / 44) := rfl
  have halpha : 0 < alpha := lt_min (by positivity) (by norm_num)
  have h2α : 2 * alpha ≤ η₀ := by
    linarith only [min_le_left (η₀ / 2) (1 / 44 : ℝ)]
  have hsmall2 : 2 * alpha < 1 / 11 := by
    linarith only [min_le_right (η₀ / 2) (1 / 44 : ℝ)]
  have hnmt : Geometry.Neck.neckModelTolerance alpha < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le alpha).trans_lt (by linarith only [hsmall2])
  have hεα : eps ≤ Geometry.Neck.neckModelTolerance alpha := heps
  obtain ⟨C', hC'⟩ := hslice P.metric hcompl hcone h2α (by
    refine DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.neck_alternatives_of_local_flow_limit_at_shifted_times halpha hsmall2 hf F Cd hcan
      hPc hconn hV hVF hφF (G := fun _ => P.metric) hψ₁ (σ := fun _ => σ₀)
      (fun _ _ k _ K' hK' p η hη =>
        (DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz hf F Cd hcan
          hPc hV hφF hψ₁ hconv0 hβτ hlip hσ₀ (fun m => (hσ₀E m).1) k K' hK' p hη).imp
          fun _ hj i hi => (hj i hi).imp fun _ hb =>
            ⟨⟨le_trans (neg_le_neg (le_trans (hβτle k) ((hτ1 k).trans (by
              exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))))) hb.1.1, hb.1.2⟩,
              hb.2⟩)
      (fun _ _ => hcompl) (E := fun m => {s | s ≠ σ₀ m})
      (fun _ _ => Eventually.of_forall fun m => by simp) (q := qW) hC1 ?_ 0 le_rfl
    intro k
    filter_upwards [hblock k, hlow k, hσ₀.eventually (Ioi_mem_nhds (neg_neg_of_pos (hβτ k))),
      hwit _ _ (by positivity : (0 : ℝ) < ((k + 3 : ℕ) : ℝ)) (hτ k)]
      with m hn hlowm hσm hwm s hs hsE z hz hqz
    have hsσ : s = σ₀ m := by simpa using hsE
    subst hsσ
    obtain ⟨hWset, -, h0eq, ⟨a, hat, ha, fs, hfs, hinj, hcross, hlast, hp⟩, -⟩ := hn
    obtain ⟨hσ0, hσE'⟩ := hσ₀E m
    obtain ⟨hst₀, hne⟩ := hEs m (σ₀ m) hσ0 hσE'
    have hsτ : σ₀ m ∈ Icc (-τ k) 0 := ⟨(neg_le_neg (hβτle k)).trans hσm.le, hσ0⟩
    have hsIn : σ₀ m ∈ Icc (-(((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k)) 0 := ⟨hσm.le, hσ0⟩
    have hzpos := hqW0.trans_lt hqz
    have hcpt : IsCompact (riemannianClosedBallOf (h k m 0) z 1) := by
      have hdom : ((t m : ℝ) + 0 / R m) ∈ (H m).stageDomain ((H m).activeStage (t m)) := by
        simpa using (H m).activeStage_mem (t m)
      rw [h0eq 0 ⟨neg_nonpos.mpr (hτ k).le, le_rfl⟩ hdom, zero_div, add_zero,
        ObservedHistory.scaleMetric_restrictOpen]
      exact FILL910.isCompact_riemannianClosedBallOf_restrictOpen_of_subset _ _ _ _
        (closedBall_one_subset_of_ball_eq _ _ _ k hWset _ hz)
    have hsmall := lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left
        (add_le_add hC0
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC0) hDe))
        (Real.exp_pos 1).le)
      ((Real.lt_sqrt hxnn).mpr (hqWsq.trans_lt hqz))
    have hqs' : qs m ≤ R m * qW :=
      (hqs m).trans (mul_le_mul_of_nonneg_left hqWs (hR m).le)
    have hWset' : (W k m : Set ((H m).stageAt (t m)).Carrier) =
        riemannianBallOf (scaleMetric (R m) (hR m)
          ((H m).stageMetric ((H m).activeStage (t m)) (t m))) (y m) ((k + 3 : ℕ) : ℝ) := hWset
    have hwitS : ∀ v : Icc (0 : ℝ) (H m).horizon, (v : ℝ) < t m →
        (H m).time ((H m).activeStage v) < v →
        ∀ (hav : a ≤ v) (hvt : v ≤ t m) (z' : W k m),
          qs m < metricScalarAt ((H m).stageMetric ((H m).activeStage v) v)
            (fs ⟨(H m).activeStage v, (H m).activeStage_mono hav,
              (H m).activeStage_mono hvt⟩ z') →
          ∃ Wt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H m).stageMetric ((H m).activeStage v) v) eps C1 C2
              (fs ⟨(H m).activeStage v, (H m).activeStage_mono hav,
                (H m).activeStage_mono hvt⟩ z'),
            Wt.capTubeHasNeckChart eps := by
      intro v hvlt hreg hav hvt z' hq'
      obtain ⟨tr, htr⟩ := exists_backwardPointTrace_of_survivor_maps (H m) (t m) a hat fs
        hcross hlast v hav hvt z'
      have hz'B : (z' : ((H m).stageAt (t m)).Carrier) ∈
          riemannianBallOf ((H m).stageMetric ((H m).activeStage (t m)) (t m)) (y m)
            (((k + 3 : ℕ) : ℝ) / Real.sqrt (R m)) := by
        rw [← ObservedHistory.riemannianBallOf_scaleMetric_eq _ (hR m), ← hWset']
        exact z'.property
      have hva : (t m : ℝ) - τ k / R m ≤ v := by rw [← ha]; exact hav
      have hw := hwm z' hz'B v hvt hva hvlt hreg tr (by rw [htr]; exact hq')
      rw [htr] at hw
      exact hw
    have key := hB6 _ _ (hR m) hqs' (Real.exp_pos 1) a ha fs hfs hinj hp hwitS hsτ hst₀
      (fun hv => lt_of_le_of_ne (ObservedHistory.activeStage_time_le _ _)
        fun heq => hne _ heq.symm) z hcpt
      (fun y' _ u => by rw [he2]; exact hlowm (σ₀ m) hsIn y' u) hqz hsmall
    rcases key with nk | ⟨w, nk, h2, h3, h4⟩ | h5
    · exact Or.inl (nk.map fun n => n.mono hεα hnmt)
    · have hw0 := lt_of_not_ge fun hneg =>
        (not_lt_of_ge (h2.trans (mul_nonpos_of_nonneg_of_nonpos hC00 hneg))) hzpos
      refine Or.inr (Or.inl ⟨w, nk.map fun n => n.mono hεα hnmt,
        h2.trans (mul_le_mul_of_nonneg_right hC0 hw0.le),
        h3.trans (mul_le_mul_of_nonneg_right hC0 hzpos.le), h4.trans_le ?_⟩)
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC0 (Real.sqrt_nonneg _))
    · exact Or.inr (Or.inr fun y' hy => (h5 y' hy).trans
        (mul_le_mul_of_nonneg_right hC0 hzpos.le)))
  refine ⟨f, hf, max (C' + 1) 1, le_max_right _ _, fun A hA => ?_⟩
  filter_upwards [DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.eventually_scalar_le_on_ball_of_limit_scalar_le F Cd hcan hPc hC' hA]
    with i hi
  intro x hx
  have hR0 := hR (f i)
  have hsR : Real.sqrt (R (f i)) * (A / Real.sqrt (R (f i))) = A := by
    rw [mul_div_assoc']
    exact mul_div_cancel_left₀ A (Real.sqrt_pos.mpr hR0).ne'
  have hxX := riemannianBallOf_scaleMetric (R (f i)) hR0
    ((H (f i)).stageMetric ((H (f i)).activeStage (t (f i))) (t (f i))) (y (f i))
    (A / Real.sqrt (R (f i)))
  rw [hsR] at hxX
  rw [← hxX] at hx
  have hle := hi x hx
  change metricScalarAt (scaleMetric (R (f i)) hR0
    ((H (f i)).stageMetric ((H (f i)).activeStage (t (f i))) (t (f i)))) x ≤ C' + 1 at hle
  rw [metricScalarAt_scaleMetric, inv_mul_le_iff₀ hR0] at hle
  have h1 : C' + 1 ≤ max (C' + 1) 1 := le_max_left _ _
  refine hle.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hR0.le



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end TracedRegionTimeZeroScalarBound

section CrossingDepthExtension
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u



open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_subseq_forall_depthExtendable
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) {Cst : ℝ≥0}
    (hsurvive : ∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Cst : ℝ) * Q * T ≤ 1 →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (A / Real.sqrt (R n)),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
        (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n))
    (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n)
    (hextend : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
      (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable Hs ts ys R σ T) →
      (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
          ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
          (A / Real.sqrt (R (σ i))),
      ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
        (w : ℝ) = ts (σ i) - T' / R (σ i) →
      ∀ (hwt : w ≤ ts (σ i))
        (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
          ((Hs (σ i)).activeStage (ts (σ i)))
          ((Hs (σ i)).activeStage_mono hwt) x),
        metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
          (Bt.point ((Hs (σ i)).activeStage w) le_rfl
            ((Hs (σ i)).activeStage_mono hwt)) ≤
          M * R (σ i)) →
      DepthExtendable Hs ts ys R σ (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1))))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
            ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
            (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (r₀ / Real.sqrt (R n))))
    {κ : ℝ} (hκ : 0 < κ) (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          curvatureOperatorLowerBoundAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
            (metricAlgebraicCurvatureTensorAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Phi (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))))
    {ε : ℝ} (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u}) {C1s C2s Cs : ℝ}
    {qs : ℕ → ℝ} (hqs : ∀ n, qs n ≤ Cs * R n)
    (hwit : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          ∃ Wt : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε)
    {Ctime : ℝ≥0} {Cq : ℝ} {qcan : ℕ → ℝ} (hqcan : ∀ n, qcan n ≤ Cq * R n)
    (hderiv : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qcan n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          |derivWithin (fun v' => metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v')
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
            (Iic (v : ℝ)) v| ≤
            Ctime * metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ^ 2)
    (hbcad : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
        ∀ᶠ n in atTop,
        ∀ x₁ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ x₂ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (v : ℝ) = ts n + σ' / R n →
        ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₁)
          (tr₂ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₂),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ T : ℝ, 0 < T → DepthExtendable Hs ts ys R σ T := by
  have hC0 : (0 : ℝ) ≤ Cst := Cst.coe_nonneg
  choose Q hQ2 hQev using fun k : ℕ => hanchor0 ((k + 3 : ℕ) : ℝ) (by positivity)
  have hτs0 : ∀ k : ℕ, 0 < 1 / (4 * ((Cst : ℝ) + 1) * Q k) := fun k => by
    have := hQ2 k
    positivity
  have hτs1 : ∀ k : ℕ, 1 / (4 * ((Cst : ℝ) + 1) * Q k) ≤ 1 := fun k => by
    have := hQ2 k
    rw [div_le_one (by positivity)]
    nlinarith
  have hstepk : ∀ k : ℕ, 4 * (Cst : ℝ) * Q k * (1 / (4 * ((Cst : ℝ) + 1) * Q k)) ≤ 1 := by
    intro k
    have hQ0 : 0 < Q k := by linarith [hQ2 k]
    rw [show 4 * (Cst : ℝ) * Q k * (1 / (4 * ((Cst : ℝ) + 1) * Q k)) =
      (Cst : ℝ) / ((Cst : ℝ) + 1) by field_simp]
    rw [div_le_one (by positivity)]
    linarith
  have htr : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (Hs n).isTracedRegion (ts n) (ys n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n))
        (1 / (4 * ((Cst : ℝ) + 1) * Q k) / R n) (K * R n) := by
    intro k
    obtain ⟨K, hK, hev⟩ := hsurvive ((k + 3 : ℕ) : ℝ) _ (Q k) (by positivity) (hτs0 k) (hQ2 k)
      (hstepk k)
    exact ⟨K, hK, by filter_upwards [hev, hQev k] with n hn hq using hn hq⟩
  have hqsN : ∀ n, qs n ≤ R n * Cs := fun n => (hqs n).trans_eq (mul_comm _ _)
  obtain ⟨ψ, hψ, C₀, -, hball⟩ := exists_subseq_scalar_le_on_normalized_balls_of_depth_schedule_local
    Hs ts ys R hR hRlim (fun k => 1 / (4 * ((Cst : ℝ) + 1) * Q k)) hτs0 hτs1 htr hr₀ hw hseed hκ
    ρnc hkappa hPhi hpinch hε hεN hqsN hwit
  have hQ₀ : 2 ≤ max C₀ 2 := le_max_right _ _
  have hstep₀ : 4 * (Cst : ℝ) * max C₀ 2 * (1 / (4 * ((Cst : ℝ) + 1) * max C₀ 2)) ≤ 1 := by
    rw [show 4 * (Cst : ℝ) * max C₀ 2 * (1 / (4 * ((Cst : ℝ) + 1) * max C₀ 2)) =
      (Cst : ℝ) / ((Cst : ℝ) + 1) by field_simp]
    rw [div_le_one (by positivity)]
    linarith
  have hbase : DepthExtendable Hs ts ys R ψ (1 / (4 * ((Cst : ℝ) + 1) * max C₀ 2)) := by
    intro A hA
    obtain ⟨K, hK, hev⟩ := hsurvive A _ (max C₀ 2) hA (by positivity) hQ₀ hstep₀
    refine ⟨K, hK, ?_⟩
    filter_upwards [hball A hA, hψ.tendsto_atTop.eventually hev] with i hi hn
    exact hn fun z hz => (hi z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hR (ψ i)).le)
  obtain ⟨ψ', hψ', hdich⟩ := exists_strictMono_maximal_depth
    (fun σ T => DepthExtendable Hs ts ys R σ T)
    (fun _ _ _ hT' hle h => DepthExtendable.mono_depth h hR hT' hle)
    (fun _ _ _ hψ h => DepthExtendable.comp h hψ)
    (fun _ _ _ hσ h => DepthExtendable.congr h hσ) id
    ⟨ψ, hψ, _, by positivity, hbase⟩
  rcases hdich with hall | ⟨Tstar, hT, hall, hmax⟩
  · exact ⟨id ∘ ψ', strictMono_id.comp hψ', hall⟩
  · exfalso
    obtain ⟨ψ₂, hψ₂, M, hM, hanc⟩ := exists_subseq_windowAnchorBound_of_depthExtendable
      Hs ts ys R hR hRlim (strictMono_id.comp hψ') hT hall hr₀ hw hseed hκ ρnc hradii hkappa hPhi
      hpinch hε hεX hqs hwit hqcan hderiv hbcad
    refine hmax ψ₂ hψ₂ (Tstar + 1 / (32 * ((Cst : ℝ) + 1) * (M + 1)))
      (lt_add_of_pos_right _ (by positivity)) ?_
    exact hextend ((id ∘ ψ') ∘ ψ₂) ((strictMono_id.comp hψ').comp hψ₂) Tstar M hT hM
      (fun T hT0 hTT => DepthExtendable.comp (hall T hT0 hTT) hψ₂) hanc



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end CrossingDepthExtension

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)

open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (metricScalarAt_extendAt_eq)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hsurvive_of_extendAt
    {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t : ℕ → ℝ} {p₀ p : ℕ → Surgery.Topology.CutoffParameters} {δb ρb : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {records : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hinit : ∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (H n).toHistory))
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n))
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n))
    (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
      (D n) (θcap n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n)) :
    ∀ A T Q : ℝ, 0 < A → 0 < T → 2 ≤ Q → 4 * (Ctime : ℝ) * Q * T ≤ 1 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (A / Real.sqrt (R n)),
        metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n) →
      (Hs n).isTracedRegion (ts n) (ys n) (A / Real.sqrt (R n)) (T / R n) (K * R n) := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  intro A T Q hA hT hQ2 hstep
  obtain ⟨K₀, hK₀, hev⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_eventually_isTracedRegion_extendAt_of_scalar_le_along_traces hphi
      hinit hend hGi hrec hqcan hpar hscale hθcap hpinch hslab hat hts hderG hqR hnot
      (A := A) (T := T) (Q := Q) hA hT (by linarith only [hQ2])
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [hev, hRt.eventually_ge_atTop T] with n hn hRtn hball
  rw [hRn n] at hball ⊢
  have hq0 : 0 < qcan n := lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) (hqcan n)
  have hR0 : 0 < (G n).flow.scalar (t n) (y n) := hq0.trans (hqR n)
  have hTR : T / (G n).flow.scalar (t n) (y n) ≤ t n := by
    rw [div_le_iff₀ hR0]
    exact hRtn.trans (mul_comm _ _).le
  let uu : Icc (0 : ℝ) ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory.horizon :=
    ⟨t n - T / (G n).flow.scalar (t n) (y n), sub_nonneg.mpr hTR,
      (sub_le_self _ (div_pos hT hR0).le).trans
        ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)).2.2⟩
  have hut : uu ≤ (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n) := by
    change t n - T / (G n).flow.scalar (t n) (y n) ≤ t n
    exact sub_le_self _ (div_pos hT hR0).le
  have hdin := (H n).derivativeBound_inputs_extendAt (hend n) (G n) (hGi n) (hat n) (hts n)
    hq0.le (hslab n) (hderG n)
  refine hn (ys n) (hys n) uu rfl ?_
  refine Surgery.Topology.RetainedCoreHistory.scalar_le_two_mul_along_backward_traces_of_scalar_le_on_ball
    ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)) (Ctime := 2 * Ctime)
    (qcan := 2 * qcan n)
    (T := T) hR0 (by linarith only [hQ2]) ?_ rfl hut hdin.1 hdin.2.1 hdin.2.2 ?_ (ys n) hball
  · push_cast
    linarith only [hstep]
  · exact (mul_le_mul_of_nonneg_left (hqR n).le zero_le_two).trans
      (mul_le_mul_of_nonneg_right hQ2 hR0.le)

theorem hextend_of_extendAt
    {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t : ℕ → ℝ} {p₀ p : ℕ → Surgery.Topology.CutoffParameters} {δb ρb : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {records : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hinit : ∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (H n).toHistory))
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n))
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n))
    (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
      (D n) (θcap n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n)) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ Tstar M : ℝ, 0 < Tstar → 0 ≤ M →
    (∀ T : ℝ, 0 < T → T < Tstar → DepthExtendable Hs ts ys R σ T) →
    (∀ T' : ℝ, 0 < T' → T' < Tstar → ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
    ∀ x ∈ riemannianBallOf ((Hs (σ i)).stageMetric
        ((Hs (σ i)).activeStage (ts (σ i))) (ts (σ i))) (ys (σ i))
        (A / Real.sqrt (R (σ i))),
    ∀ (w : Icc (0 : ℝ) (Hs (σ i)).horizon),
      (w : ℝ) = ts (σ i) - T' / R (σ i) →
    ∀ (hwt : w ≤ ts (σ i))
      (Bt : Surgery.Topology.BackwardPointTrace (Hs (σ i)) ((Hs (σ i)).activeStage w)
        ((Hs (σ i)).activeStage (ts (σ i)))
        ((Hs (σ i)).activeStage_mono hwt) x),
      metricScalarAt ((Hs (σ i)).stageMetric ((Hs (σ i)).activeStage w) w)
        (Bt.point ((Hs (σ i)).activeStage w) le_rfl
          ((Hs (σ i)).activeStage_mono hwt)) ≤
        M * R (σ i)) →
    DepthExtendable Hs ts ys R σ (Tstar + 1 / (32 * ((Ctime : ℝ) + 1) * (M + 1))) := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  have hRfun : R = fun n => (G n).flow.scalar (t n) (y n) := funext hRn
  subst hRfun
  intro σ hσ Tstar M hT hM hext hanc
  exact Surgery.Topology.depthExtendable_add_of_windowAnchorBound hphi hinit hend hGi hrec hqcan hpar hscale hθcap
    hpinch hslab hat hts hderG hqR hnot hRt hσ hT hM ys hys hext hanc

theorem hanchor0_of_extendAt
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n))
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n)) :
    ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
    ∀ z ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
        (A / Real.sqrt (R n)),
      metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) z ≤ Q * R n := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  intro A hA
  obtain ⟨Q, hQ, hev⟩ := hanchor0 A hA
  refine ⟨Q, hQ, hev.mono fun n hn => ?_⟩
  rw [hRn n]
  exact (Surgery.Topology.RetainedCoreHistory.scalar_ball_bound_extendAt_iff (H n) (hend n) (G n) (hGi n) (hat n)
    (hts n) (y n) (ys n) (hys n) _ _).mpr hn

theorem hpinch_of_extendAt
    {phi : ℝ → ℝ}
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
        ((Hs n).activeStage_mono hvt) x,
        curvatureOperatorLowerBoundAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
          (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
          (metricAlgebraicCurvatureTensorAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
          (phi (metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))) := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  intro D T _ _
  exact Eventually.of_forall fun n x _ v _ _ tr =>
    (H n).curvatureOperatorLowerBoundAt_extendAt_of_pinched (hend n) (G n) (hGi n) (hat n)
      (hts n) (hpinch n).1 (hpinch n).2 v _

theorem hderiv_of_extendAt
    {Ctime : ℝ≥0} {qcan : ℕ → ℝ}
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))) :
    ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
      (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
        ((Hs n).activeStage_mono hvt) x,
        2 * qcan n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
          (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
        |derivWithin (fun v' => metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v')
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)))
          (Iic (v : ℝ)) v| ≤
          ((2 * Ctime : ℝ≥0) : ℝ) * metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ^ 2 := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  intro D T _ _
  refine Eventually.of_forall fun n x _ v hvt _ hvlt hreg tr hq => ?_
  have hq0 : 0 ≤ qcan n := (lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) (hqcan n)).le
  have hdin := (H n).derivativeBound_inputs_extendAt (hend n) (G n) (hGi n) (hat n) (hts n)
    hq0 (hslab n) (hderG n)
  exact ((H n).extendAt (hend n) (G n) (hGi n) (hat n)
    (hts n)).abs_derivWithin_stageMetric_scalar_le_of_derivative_bounds_of_lt
    (t := (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))
    (t₀ := ((H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n) : ℝ)) le_rfl
    hdin.1 hdin.2.1 hdin.2.2 v hvlt hreg _ hq

theorem scal_of_extendAt
    {s t : ℕ → ℝ} {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n)) :
    ∀ n, metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n) = R n := by
  subst hHs
  obtain rfl := eq_of_heq hts'
  intro n
  rw [hRn n]
  exact Surgery.Topology.RetainedCoreHistory.metricScalarAt_extendAt_eq (H n) (hend n) (G n) (hGi n) (hat n) (hts n)
    (y n) (ys n) (hys n)

theorem exists_subseq_htraced_extendAt
    {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    {D θcap qcan s t : ℕ → ℝ} {p₀ p : ℕ → Surgery.Topology.CutoffParameters} {δb ρb : ℕ → ℝ}
    {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {records : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)}
    {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n)}
    {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier}
    (hinit : ∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (H n).toHistory))
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon)
    (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n))
    (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n)
    (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
      D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1))
    (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale)
    (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n)
    (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
      Perelman.PhiAlmostNonnegative (G n).flow
        (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi)
    (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount))
    (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) (hts : ∀ n, t n < s n)
    (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n))
    (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n))
    (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
      (D n) (θcap n))
    (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop)
    (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
      ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
          (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
        (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n))
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon)
    (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) (R : ℕ → ℝ)
    (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory)
    (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n)))
    (hys : ∀ n, HEq (ys n) (y n)) (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
        ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
            ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
            (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (r₀ / Real.sqrt (R n))))
    {κ : ℝ} (hκ : 0 < κ) (ρnc : ℕ → ℝ)
    (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop)
    (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
        ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
          (Hs n).isParabolicallyRmControlledBall v
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
          ENNReal.ofReal (κ * r'' ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'')
    {ε : ℝ} (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u})
    (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u}) {C1s C2s Cs : ℝ}
    {qs : ℕ → ℝ} (hqs : ∀ n, qs n ≤ Cs * R n)
    (hwit : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
        ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (D / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
        (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
        ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
          ((Hs n).activeStage_mono hvt) x,
          qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
            (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
          ∃ Wt : SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
            Wt.capTubeHasNeckChart ε)
    (hbcad : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
        ∀ᶠ n in atTop,
        ∀ x₁ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ x₂ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
            (Dw / Real.sqrt (R n)),
        ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (v : ℝ) = ts n + σ' / R n →
        ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₁)
          (tr₂ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x₂),
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
          riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
            ENNReal.ofReal (Dd / Real.sqrt (R n)) →
          metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ T : ℝ, 0 < T → DepthExtendable Hs ts ys R σ T := by
  have hR : ∀ n, 0 < R n := fun n => by
    rw [hRn n]
    exact (lt_of_lt_of_le (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) (hqcan n)).trans (hqR n)
  have hRlim : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [hRn n]
    exact (le_add_of_nonneg_right zero_le_one).trans ((hqcan n).trans (hqR n).le)
  have hqcan2 : ∀ n, 2 * qcan n ≤ 2 * R n := fun n => by
    rw [hRn n]
    exact mul_le_mul_of_nonneg_left (hqR n).le zero_le_two
  exact exists_subseq_forall_depthExtendable Hs ts ys R hR hRlim
    (hsurvive_of_extendAt hphi hinit hend hGi hrec hqcan hpar hscale hθcap hpinch hslab hat
      hts hderG hqR hnot hRt Hs ts ys R hHs hts' hys hRn)
    (hanchor0_of_extendAt hend hGi hat hts hanchor0 Hs ts ys R hHs hts' hys hRn)
    (hextend_of_extendAt hphi hinit hend hGi hrec hqcan hpar hscale hθcap hpinch hslab hat
      hts hderG hqR hnot hRt Hs ts ys R hHs hts' hys hRn)
    hr₀ hw hseed hκ ρnc hradii hkappa hphi
    (hpinch_of_extendAt hend hGi hat hts hpinch Hs ts ys R hHs hts')
    hε hεX hεN hqs hwit (Ctime := 2 * Ctime) (Cq := 2) (qcan := fun n => 2 * qcan n) hqcan2
    (hderiv_of_extendAt hend hGi hat hts hqcan hslab hderG Hs ts ys R hHs hts') hbcad

theorem exists_eventually_hasSpatialCanonicalTimeControl_extendAt :
    ∃ epsW : ℝ, 0 < epsW ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 11 → ε ≤ epsW →
    ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u} → ε ≤ Surgery.Topology.crossingNeckAccuracy.{u} →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric} {Ctime : ℝ≥0} {phi : ℝ → ℝ},
      (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) →
      {D θcap qcan s t : ℕ → ℝ} → {p₀ p : ℕ → Surgery.Topology.CutoffParameters} → {δb ρb : ℕ → ℝ} →
      {H : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} →
      {records : ∀ n i, Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n)} →
      {G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
        ((H n).time (Fin.last (H n).eventCount)) (s n)} →
      {y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier} →
      (hinit : ∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (H n).toHistory)) →
      (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) →
      (hGi : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
        (H n).initialMetric (Fin.last (H n).eventCount)) →
      (hrec : ∀ n, (H n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (records n)) →
      (hqcan : ∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n) →
      (hpar : ∀ n : ℕ, (p₀ n).modelAccuracy ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) + 1 ≤ D n ∧
        D n ≤ (p₀ n).modelRadius ∧ n + 2 ≤ (p₀ n).modelOrder ∧ δb n ≤ 1 / ((n : ℝ) + 1)) →
      (hscale : ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((records n i).static b).neck.scale) →
      (hθcap : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n) →
      (hpinch : ∀ n, (H n).EventSlabsPinched phi ∧
        Perelman.PhiAlmostNonnegative (G n).flow
          (Ico ((H n).time (Fin.last (H n).eventCount)) (s n)) phi) →
      (hslab : ∀ n, (H n).EventSlabsDerivative Ctime (qcan n) (Fin.last (H n).eventCount)) →
      (hat : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n) → (hts : ∀ n, t n < s n) →
      (hderG : ∀ n, (G n).DerivativeBoundBefore (2 * Ctime) (2 * qcan n) (t n)) →
      (hqR : ∀ n, qcan n < (G n).flow.scalar (t n) (y n)) →
      (hnot : ∀ n, ¬ (H n).CapWindowPoint (records n) (Fin.last (H n).eventCount) (y n) (t n)
        (D n) (θcap n)) →
      (hRt : Tendsto (fun n => (G n).flow.scalar (t n) (y n) * t n) atTop atTop) →
      (hanchor0 : ∀ A : ℝ, 0 < A → ∃ Q : ℝ, 2 ≤ Q ∧ ∀ᶠ n in atTop,
        ∀ z ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
            (A / Real.sqrt ((G n).flow.scalar (t n) (y n))),
          (G n).flow.scalar (t n) z ≤ Q * (G n).flow.scalar (t n) (y n)) →
      (Hs : ℕ → ObservedHistory.{u}) → (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon) →
      (ys : ∀ n, ((Hs n).stageAt (ts n)).Carrier) → (R : ℕ → ℝ) →
      (hHs : Hs = fun n => ((H n).extendAt (hend n) (G n) (hGi n) (hat n) (hts n)).toHistory) →
      (hts' : HEq ts (fun n => (H n).extendAtTime (hend n) (G n) (hGi n) (hat n) (hts n))) →
      (hys : ∀ n, HEq (ys n) (y n)) → (hRn : ∀ n, R n = (G n).flow.scalar (t n) (y n)) →
      {r₀ w : ℝ} → (hr₀ : 0 < r₀) → (hw : 0 < w) →
      (hseed : ∀ᶠ n in atTop,
          ENNReal.ofReal (w * (r₀ / Real.sqrt (R n)) ^ 3) ≤
            Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hs n).stageAt (ts n)).Carrier
              ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n))
              (riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
                (r₀ / Real.sqrt (R n)))) →
      {κ : ℝ} → (hκ : 0 < κ) → (ρnc : ℕ → ℝ) →
      (hradii : Tendsto (fun n => ρnc n * Real.sqrt (R n)) atTop atTop) →
      (hkappa : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
          ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (D / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
          ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x,
          ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
            (Hs n).isParabolicallyRmControlledBall v
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'' →
            ENNReal.ofReal (κ * r'' ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) r'') →
      {C1s C2s Cs : ℝ} →
      {qs : ℕ → ℝ} → (hqs : ∀ n, qs n ≤ Cs * R n) →
      (hwit : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
          ∀ x ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (D / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (ts n : ℝ) - T / R n ≤ v →
          (v : ℝ) < ts n → (Hs n).time ((Hs n).activeStage v) < v →
          ∀ tr : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
            ((Hs n).activeStage_mono hvt) x,
            qs n < metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
              (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) →
            ∃ Wt : SpatialCanonicalWitness ((Hs n).stageMetric ((Hs n).activeStage v) v) ε C1s C2s
                (tr.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)),
              Wt.capTubeHasNeckChart ε) →
      (hbcad : ∀ A Dd : ℝ, 0 < A → 0 < Dd → ∃ C : ℝ, ∀ σ' : ℝ, σ' < 0 → ∀ Dw : ℝ, 0 < Dw →
          ∀ᶠ n in atTop,
          ∀ x₁ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (Dw / Real.sqrt (R n)),
          ∀ x₂ ∈ riemannianBallOf ((Hs n).stageMetric ((Hs n).activeStage (ts n)) (ts n)) (ys n)
              (Dw / Real.sqrt (R n)),
          ∀ (v : Icc (0 : ℝ) (Hs n).horizon) (hvt : v ≤ ts n), (v : ℝ) = ts n + σ' / R n →
          ∀ (tr₁ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
              ((Hs n).activeStage_mono hvt) x₁)
            (tr₂ : Surgery.Topology.BackwardPointTrace (Hs n) ((Hs n).activeStage v) ((Hs n).activeStage (ts n))
              ((Hs n).activeStage_mono hvt) x₂),
            metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ A * R n →
            riemannianEDistOf ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr₁.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt))
                (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) <
              ENNReal.ofReal (Dd / Real.sqrt (R n)) →
            metricScalarAt ((Hs n).stageMetric ((Hs n).activeStage v) v)
                (tr₂.point ((Hs n).activeStage v) le_rfl ((Hs n).activeStage_mono hvt)) ≤ C * R n) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop,
        (Hs (σ (ψ i))).HasSpatialCanonicalTimeControl ε C C C.toNNReal (ts (σ (ψ i)))
          (ys (σ (ψ i))) := by
  obtain ⟨epsW, hepsW, hB⟩ :=
    exists_eventually_hasSpatialCanonicalTimeControl_of_traced_seed.{u}
  refine ⟨epsW, hepsW, fun ε hε hsmall hεW hεX hεN => ?_⟩
  obtain ⟨C, hC, hB'⟩ := hB ε hε hsmall hεW
  refine ⟨C, hC, ?_⟩
  intro P₀ g₀ Ctime phi hphi D θcap qcan s t p₀ p δb ρb H records G y hinit hend hGi hrec hqcan
    hpar hscale hθcap hpinch hslab hat hts hderG hqR hnot hRt hanchor0 Hs ts ys R hHs hts' hys hRn
    r₀ w hr₀ hw hseed κ hκ ρnc hradii hkappa C1s C2s Cs qs hqs hwit hbcad
  obtain ⟨σ, hσ, hall⟩ := exists_subseq_htraced_extendAt hphi hinit hend hGi hrec hqcan
    hpar hscale hθcap hpinch hslab hat hts hderG hqR hnot hRt hanchor0 Hs ts ys R hHs hts' hys hRn
    hr₀ hw hseed hκ ρnc hradii hkappa hε hεX hεN hqs hwit hbcad
  have hR : ∀ n, 0 < R n := fun n => by
    rw [hRn n]
    exact ((add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one).trans_le
      (hqcan n)).trans (hqR n)
  have hRlim : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    rw [hRn n]
    exact (le_add_of_nonneg_right zero_le_one).trans ((hqcan n).trans (hqR n).le)
  have hqcan2 : ∀ n, 2 * qcan n ≤ 2 * R n := fun n => by
    rw [hRn n]
    exact mul_le_mul_of_nonneg_left (hqR n).le zero_le_two
  have hscal := scal_of_extendAt hend hGi hat hts Hs ts ys R hHs hts' hys hRn
  have hpinchL := hpinch_of_extendAt hend hGi hat hts hpinch Hs ts ys R hHs hts'
  have hderivL := hderiv_of_extendAt hend hGi hat hts hqcan hslab hderG Hs ts ys R hHs hts'
  obtain ⟨-, ψ, hψ, hev⟩ := hB' (fun m => Hs (σ m)) (fun m => ts (σ m)) (fun m => ys (σ m))
    (fun m => R (σ m)) (fun m => hR (σ m)) (fun m => hscal (σ m)) (hRlim.comp hσ.tendsto_atTop)
    (fun A T hA hT => hall T hT A hA) hr₀ hw (hσ.tendsto_atTop.eventually hseed) hκ
    (fun m => ρnc (σ m)) (hradii.comp hσ.tendsto_atTop)
    (fun D T hD hT => hσ.tendsto_atTop.eventually (hkappa D T hD hT)) hphi
    (fun D T hD hT => hσ.tendsto_atTop.eventually (hpinchL D T hD hT)) (fun m => hqs (σ m))
    (fun m => hqcan2 (σ m)) (fun D T hD hT => hσ.tendsto_atTop.eventually (hwit D T hD hT))
    (fun D T hD hT => hσ.tendsto_atTop.eventually (hderivL D T hD hT))
  exact ⟨σ, hσ, ψ, hψ, hev⟩



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

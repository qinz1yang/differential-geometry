module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitShiftedTransfer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitNeckAlternatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionLocalLimitDepthSchedule
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology (ObservedHistory.scaleMetric_restrictOpen)

universe u

theorem closedBall_one_subset_of_ball_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (g : SmoothRiemannianMetric ThreeModel M) (b : M) (W : TopologicalSpace.Opens M) (k : ℕ)
    (hW : (W : Set M) = riemannianBallOf g b ((k + 3 : ℕ) : ℝ)) (z : M)
    (hz : z ∈ riemannianClosedBallOf g b ((k + 1 : ℕ) : ℝ)) :
    riemannianClosedBallOf g z 1 ⊆ W := by
  intro w hw
  rw [hW]
  have hz' : riemannianEDistOf g b z ≤ ENNReal.ofReal ((k + 1 : ℕ) : ℝ) := hz
  have hw' : riemannianEDistOf g z w ≤ ENNReal.ofReal 1 := hw
  change riemannianEDistOf g b w < ENNReal.ofReal ((k + 3 : ℕ) : ℝ)
  calc riemannianEDistOf g b w ≤ riemannianEDistOf g b z + riemannianEDistOf g z w :=
        riemannianEDistOf_triangle _ _ _ _
    _ ≤ ENNReal.ofReal ((k + 1 : ℕ) : ℝ) + ENNReal.ofReal 1 := add_le_add hz' hw'
    _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) + 1) :=
        (ENNReal.ofReal_add (by positivity) (by norm_num)).symm
    _ < ENNReal.ofReal ((k + 3 : ℕ) : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; linarith)

open DifferentialGeometry.Geometry.Neck (neckModelTolerance) in
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives) in
def crossingNeckAccuracy : ℝ :=
  neckModelTolerance
    (min ((Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose /
      2) (1 / 44))

open DifferentialGeometry.Geometry.Neck (neckModelTolerance_pos) in
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives) in
theorem crossingNeckAccuracy_pos : 0 < crossingNeckAccuracy.{u} :=
  neckModelTolerance_pos (lt_min (half_pos
    (Geometry.Neck.exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives.{u}).choose_spec.1)
    (by norm_num))

section LimitPullback

open TopologicalSpace CheegerGromovCompactness

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem eventually_scalar_le_on_ball_of_limit_scalar_le
    {X : PointedRiemannianSeq.{u, 0, 0} ThreeModel}
    {P : PointedRiemannianManifold.{u, 0, 0} ThreeModel} {f : ℕ → ℕ}
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) {C' : ℝ} (hC' : ∀ w : P.M, metricScalarAt P.metric w ≤ C')
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianBallOf (X.obj (f i)).metric (X.obj (f i)).basepoint A,
      metricScalarAt (X.obj (f i)).metric x ≤ C' + 1 := by
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  have hcompl : RiemannianMetricComplete P.metric := ⟨MetricComplete.complete P hPc⟩
  have hKc : IsCompact (riemannianClosedBallOf P.metric P.basepoint (2 * A)) :=
    hcompl.closedEBall_isCompact P.basepoint (2 * A)
  have hballI := F.eventually_ball_subset_image_closed_ball Cd href hPc P.basepoint (A := A)
    (R := 2 * A) (L := 3 / 2) (by norm_num) (by linarith)
  obtain ⟨k0, hk0⟩ :=
    DifferentialGeometry.CheegerGromovCompactness.pointedScalar_uniform_on_compact_of_canonical_domains Cd hcan _ hKc 1
      one_pos
  filter_upwards [hballI, eventually_ge_atTop k0] with i hi hik
  intro x hx
  have hx' : x ∈ riemannianBallOf (X.obj (f i)).metric (F.map i P.basepoint) A := by
    convert hx using 2
    exact F.basepoint_map i
  obtain ⟨w, hw, hwx⟩ := hi.2 hx'
  have hsc := (hk0 i hik).2 w hw
  rw [hwx] at hsc
  linarith [(abs_lt.mp hsc).2, hC' w]

end LimitPullback

namespace ObservedHistory

open DifferentialGeometry.Geometry.Neck (SpatialNeck)
open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)
open DifferentialGeometry.Geometry.Neck (neckModelTolerance)
open DifferentialGeometry.Geometry.Neck (neckModelTolerance_le)
open DifferentialGeometry.Geometry.Metric (monotone_and_cover_of_riemannianBallOf_eq)
open DifferentialGeometry.Geometry.Neck (exists_scalar_bound_of_curvatureOperator_nonnegative_of_neck_alternatives)
open DifferentialGeometry.CheegerGromovCompactness (neck_alternatives_of_local_flow_limit_at_shifted_times)
open DifferentialGeometry.CheegerGromovCompactness (tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz)

attribute [local instance] CheegerGromovCompactness.PointedRiemannianManifold.topology
  CheegerGromovCompactness.PointedRiemannianManifold.charted
  CheegerGromovCompactness.PointedRiemannianManifold.smooth
  CheegerGromovCompactness.PointedRiemannianManifold.t2
  CheegerGromovCompactness.PointedRiemannianManifold.sigmaCompact

theorem exists_subseq_scalar_le_on_normalized_balls_of_depth_schedule
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hRlim : Tendsto R atTop atTop) (τ : ℕ → ℝ) (hτ : ∀ k, 0 < τ k) (hτ1 : ∀ k, τ k ≤ 1)
    (htraced : ∀ k : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (R n)) (τ k / R n)
        (K * R n))
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    {t₀ : ℕ → ℝ} (hsliver : Tendsto (fun n => R n * (t n - t₀ n)) atTop (𝓝 0))
    (hnc : ∀ n (v : Icc (0 : ℝ) (H n).horizon) (p : ((H n).stageAt v).Carrier) (r : ℝ),
      (v : ℝ) < t₀ n → r ≤ ρ → (H n).isParabolicallyRmControlledBall v p r →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
        Integral.Measure.riemannianVolumeMeasure ThreeModel ((H n).stageAt v).Carrier
          ((H n).stageMetric ((H n).activeStage v) v)
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage v) v) p r))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) ≤ t n →
      ∀ x : ((H n).stageAt v).Carrier,
        curvatureOperatorLowerBoundAt ((H n).stageMetric ((H n).activeStage v) v) x
          (metricAlgebraicCurvatureTensorAt ((H n).stageMetric ((H n).activeStage v) v) x)
          (Phi (metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) x)))
    {eps C1 C2 Cq : ℝ} (heps0 : 0 < eps) (heps : eps ≤ crossingNeckAccuracy.{u}) {qs : ℕ → ℝ}
    (hqs : ∀ n, qs n ≤ R n * Cq)
    (hwit : ∀ n (v : Icc (0 : ℝ) (H n).horizon), (v : ℝ) < t₀ n →
      (H n).time ((H n).activeStage v) < v → ∀ p : ((H n).stageAt v).Carrier,
        qs n < metricScalarAt ((H n).stageMetric ((H n).activeStage v) v) p →
        ∃ Wt : Geometry.Neck.SpatialCanonicalWitness ((H n).stageMetric ((H n).activeStage v) v) eps C1 C2 p,
          Wt.capTubeHasNeckChart eps) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      ∀ x ∈ riemannianBallOf ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i)))
          (t (ψ i))) (y (ψ i)) (A / Real.sqrt (R (ψ i))),
        metricScalarAt ((H (ψ i)).stageMetric ((H (ψ i)).activeStage (t (ψ i))) (t (ψ i))) x ≤
          C₀ * R (ψ i) := by
  have pos_of_le_mul {a b c : ℝ} (ha : 0 < a) (hab : a ≤ c * b)
      (hc : 0 ≤ c) : 0 < b := by
    by_contra hb
    exact (ha.trans_le hab).not_ge
      (mul_nonpos_of_nonneg_of_nonpos hc (not_lt.mp hb))
  obtain ⟨W, h, hblock, hlip, -, hlow, hpinchW, -, f, hf, P, F, ⟨Cd, hcan⟩, hPc, hconn,
      -, V, N, hV, hVF, φ, hφ, hφF, Gloc, hG0, -, -, ψ₁, hψ₁, hconv⟩ :=
    exists_local_pointed_flow_limits_with_time_lipschitz_survivor_maps_of_depth_schedule
      H t y R hR hRlim τ hτ htraced hκ hρ hsliver hnc hPhi hpinch
  let _ : ConnectedSpace P.M := hconn
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hβτ : ∀ k : ℕ, 0 < ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k := fun k =>
    mul_pos (by positivity) (hτ k)
  have hβτle : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) * τ k ≤ τ k := fun k => by
    have h1 : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      push_cast
      linarith
    nlinarith [hτ k]
  have hconv0 := fun k (K' : Set (V k)) (hK' : IsCompact K') p η (hη : 0 < η) =>
    (hconv k K' hK' p η hη).imp fun _ hj i hi => (hj i hi).imp fun _ hb => by
      have h1 := hb 0 ⟨neg_nonpos.mpr (hβτ k).le, le_rfl⟩
      rw [hG0 k] at h1
      exact h1
  have hcone := CheegerGromovCompactness.curvatureOperator_nonnegative_of_local_pinching_limit
    (h := fun k n _ => h k n 0) (G := fun _ => P.metric) hf hVmono hVcover hψ₁
    (fun k K' hK' p η hη => (hconv0 k K' hK' p η hη).imp fun _ hj i hi =>
      (hj i hi).imp fun _ hb _ _ => hb) hRlim hPhi
    (fun k => (hpinchW k).mono fun n hn _ _ x => hn 0 ⟨neg_nonpos.mpr (hτ k).le, le_rfl⟩ x)
    0 le_rfl
  have hcompl : RiemannianMetricComplete P.metric :=
    ⟨CheegerGromovCompactness.MetricComplete.complete P hPc⟩
  let E' : ℕ → Set ℝ := fun m => Iic 0 ∩
    ({s | t₀ m ≤ t m + s / R m} ∪ {s | ∃ i, t m + s / R m = (H m).time i})
  have hEs : ∀ m s, s ≤ 0 → s ∉ E' m →
      t m + s / R m < t₀ m ∧ ∀ i, t m + s / R m ≠ (H m).time i := by
    intro m s hs hsE
    simp only [E', mem_inter_iff, mem_Iic, mem_union, mem_ofPred_eq, not_and, not_or,
      not_exists] at hsE
    obtain ⟨h1, h2⟩ := hsE hs
    exact ⟨not_le.mp h1, h2⟩
  have hE' : ∀ m, (E' m \ Icc (-(R m * (t m - t₀ m))) 0).Finite := by
    intro m
    refine (Set.finite_range fun i : Fin ((H m).eventCount + 1) =>
      R m * ((H m).time i - t m)).subset ?_
    rintro s ⟨⟨hs0, hs⟩, hsI⟩
    have hs0 : s ≤ 0 := hs0
    have hRm := hR m
    rcases hs with hs | ⟨i, hi⟩
    · refine absurd ⟨?_, hs0⟩ hsI
      have hs1 : t₀ m ≤ t m + s / R m := hs
      have hs' : (t₀ m - t m) * R m ≤ s :=
        (le_div_iff₀ hRm).mp (by linarith)
      linarith
    · refine ⟨i, ?_⟩
      have : s / R m = (H m).time i - t m := by linarith
      change R m * ((H m).time i - t m) = s
      rw [← this, mul_div_assoc']
      exact mul_div_cancel_left₀ s hRm.ne'
  obtain ⟨σ₀, hσ₀, hσ₀E⟩ := exists_tendsto_forall_notMem_of_finite_diff_Icc hsliver hE' le_rfl
  obtain ⟨D, hD, hB6⟩ := exists_neckAlternatives_of_survivor_maps.{u}
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = max 1 (max (2 * |C1|) C2) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := hC ▸ le_max_left _ _
  have hC0 : max (2 * |C1|) C2 ≤ C := hC ▸ le_max_right _ _
  have hC00 : 0 ≤ max (2 * |C1|) C2 := le_max_of_le_left (by positivity)
  have hDe : 0 ≤ D + 2 * eps⁻¹ := by have := inv_pos.mpr heps0; linarith
  obtain ⟨qW, hqW⟩ : ∃ qW : ℝ,
      qW = max Cq ((Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C)) ^ 2) := ⟨_, rfl⟩
  have hxnn : 0 ≤ Real.exp 1 * (C + (D + 2 * eps⁻¹) * Real.sqrt C) :=
    mul_nonneg (Real.exp_pos 1).le
      (add_nonneg (by linarith) (mul_nonneg hDe (Real.sqrt_nonneg _)))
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
  let alpha := min (η₀ / 2) (1 / 44)
  have halpha : 0 < alpha := lt_min (half_pos hη₀) (by norm_num)
  have h2α : 2 * alpha ≤ η₀ := by
    calc
      2 * alpha ≤ 2 * (η₀ / 2) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
      _ = η₀ := by ring
  have hsmall2 : 2 * alpha < 1 / 11 := by
    calc
      2 * alpha ≤ 2 * (1 / 44 : ℝ) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ < 1 / 11 := by norm_num
  have hnmt : Geometry.Neck.neckModelTolerance alpha < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le alpha).trans_lt (by linarith only [halpha, hsmall2])
  have hεα : eps ≤ Geometry.Neck.neckModelTolerance alpha := heps
  obtain ⟨C', hC'⟩ := hslice P.metric hcompl hcone h2α (by
    refine CheegerGromovCompactness.neck_alternatives_of_local_flow_limit_at_shifted_times halpha hsmall2 hf F Cd hcan
      hPc hconn hV hVF hφF (G := fun _ => P.metric) hψ₁ (σ := fun _ => σ₀)
      (fun _ _ k _ K' hK' p η hη =>
        (CheegerGromovCompactness.tendsto_metricDerivNormSupOn_localPull_shifted_to_zero_of_time_lipschitz hf F Cd hcan
          hPc hV hφF hψ₁ hconv0 hβτ hlip hσ₀ (fun m => (hσ₀E m).1) k K' hK' p hη).imp
          fun _ hj i hi => (hj i hi).imp fun _ hb =>
            ⟨⟨le_trans (neg_le_neg (le_trans (hβτle k) ((hτ1 k).trans (by
              push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])))) hb.1.1, hb.1.2⟩,
              hb.2⟩)
      (fun _ _ => hcompl) (E := fun m => {s | s ≠ σ₀ m})
      (fun _ _ => Eventually.of_forall fun m => by simp) (q := qW) hC1 ?_ 0 le_rfl
    intro k
    filter_upwards [hblock k, hlow k, hσ₀.eventually (Ioi_mem_nhds (neg_neg_of_pos (hβτ k)))]
      with m hn hlowm hσm s hs hsE z hz hqz
    have hsσ : s = σ₀ m := by simpa using hsE
    subst hsσ
    obtain ⟨hWset, -, h0eq, ⟨a, -, ha, fs, hfs, hinj, -, -, hp⟩, -⟩ := hn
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
        (add_le_add hC0 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC0) hDe))
        (Real.exp_pos 1).le)
      ((Real.lt_sqrt hxnn).mpr (hqWsq.trans_lt hqz))
    have hqs' : qs m ≤ R m * qW :=
      (hqs m).trans (mul_le_mul_of_nonneg_left hqWs (hR m).le)
    have key := hB6 _ _ (hR m) hqs' (Real.exp_pos 1) a ha fs hfs hinj hp (hwit m) hsτ hst₀
      (fun hv => lt_of_le_of_ne (ObservedHistory.activeStage_time_le _ _)
        fun heq => hne _ heq.symm) z hcpt
      (fun y' _ u => by rw [he2]; exact hlowm (σ₀ m) hsIn y' u) hqz hsmall
    rcases key with nk | ⟨w, nk, h2, h3, h4⟩ | h5
    · exact Or.inl (nk.map fun n => n.mono hεα hnmt)
    · have hw0 := pos_of_le_mul hzpos h2 hC00
      refine Or.inr (Or.inl ⟨w, nk.map fun n => n.mono hεα hnmt,
        h2.trans (mul_le_mul_of_nonneg_right hC0 hw0.le),
        h3.trans (mul_le_mul_of_nonneg_right hC0 hzpos.le), h4.trans_le ?_⟩)
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC0 (Real.sqrt_nonneg _))
    · exact Or.inr (Or.inr fun y' hy => (h5 y' hy).trans
        (mul_le_mul_of_nonneg_right hC0 hzpos.le)))
  refine ⟨f, hf, max (C' + 1) 1, le_max_right _ _, fun A hA => ?_⟩
  filter_upwards [eventually_scalar_le_on_ball_of_limit_scalar_le F Cd hcan hPc hC' hA]
    with i hi
  intro x hx
  have hR0 := hR (f i)
  have hsR : Real.sqrt (R (f i)) * (A / Real.sqrt (R (f i))) = A := by
    have := Real.sqrt_pos.mpr hR0
    field_simp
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

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

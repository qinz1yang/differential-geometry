module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowScalarBoundNeckAlternatives
public import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialScalarBound
public import DifferentialGeometry.Geometry.Neck.ScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientPointedFlowLimitBoundedCurvature
public import DifferentialGeometry.Analysis.Calculus.DifferentialInequalityStability
public import DifferentialGeometry.Geometry.Metric.Isometry.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.BallChain
public import DifferentialGeometry.Geometry.Neck.RelativeNeckPath
public import DifferentialGeometry.Geometry.Neck.SpatialTolerance
public import DifferentialGeometry.Topology.Connected.MonotoneCover
public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.AncientLimitTransfer
public import DifferentialGeometry.Topology.Manifold.OpenTarget
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LocalFlowLimitWindowTransfer
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CurvatureOperatorStability
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricFamilyShift
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public import DifferentialGeometry.Geometry.Metric.Convergence.Noncollapsing
public import DifferentialGeometry.Analysis.Calculus.DifferentialInequalities
@[expose] public section

section

set_option autoImplicit false

noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.RicciFlow.Surgery.Topology
open TopologicalSpace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

universe v

private theorem exists_neck_alternatives_transfer_constants_near {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11) {C : ℝ} (hC : 1 ≤ C) {a : ℝ} (ha : 0 < a) :
    ∃ R delta ε : ℝ, 0 < R ∧ 0 < delta ∧ 0 < ε ∧ ε ≤ a / 8 ∧
      ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M]
        [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M),
        RiemannianMetricComplete g → ∀ (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
        {Wm : Type v} [TopologicalSpace Wm] [ChartedSpace ThreeSpace Wm] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ Wm]
        [T2Space Wm] [SigmaCompactSpace Wm] (hm : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel Wm) (φ : V → Wm)
        (hφ : IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ φ), Function.Injective φ → ∀ x : V,
        metricScalarAt g (x : M) = a →
        riemannianClosedBallOf g (x : M) (2 * R) ⊆ V →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ v : TangentSpace Topology.Manifold.ThreeSpaceModel y,
          (g.restrictOpen V).inner y v v ≤ 2 * (localPullMetric hm φ hφ).inner y v v) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) → ∀ r : ℕ,
          r ≤ ⌈(2 * alpha)⁻¹⌉₊ → CheegerGromovCompactness.metricDerivNorm r
            (g.restrictOpen V) (localPullMetric hm φ hφ) (localPullMetric hm φ hφ) y ≤ delta) →
        (∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) →
          |metricScalarAt (g.restrictOpen V) y - metricScalarAt (localPullMetric hm φ hφ) y| <
            ε) →
        (Nonempty (Geometry.Neck.SpatialNeck hm (Geometry.Neck.neckModelTolerance alpha) (φ x)) ∨
          (∃ w : Wm, Nonempty (Geometry.Neck.SpatialNeck hm (Geometry.Neck.neckModelTolerance alpha) w) ∧
            metricScalarAt hm (φ x) ≤ C * metricScalarAt hm w ∧
            metricScalarAt hm w ≤ C * metricScalarAt hm (φ x) ∧
            riemannianEDistOf hm (φ x) w <
              ENNReal.ofReal (C / Real.sqrt (metricScalarAt hm (φ x))))) →
        Nonempty (Geometry.Neck.SpatialNeck g (2 * alpha) (x : M)) ∨
          (∃ w : M, Nonempty (Geometry.Neck.SpatialNeck g (2 * alpha) w) ∧
            metricScalarAt g (x : M) ≤ 4 * max C 1 * metricScalarAt g w ∧
            riemannianEDistOf g (x : M) w < ENNReal.ofReal (4 * max C 1 / Real.sqrt a)) := by
  set C' := max C 1 with hC'_def
  have hC' : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 < C' := lt_of_lt_of_le zero_lt_one hC'
  have hCle : C ≤ C' := le_max_left _ _
  set r₀ := a / (2 * C') with hr₀_def
  set r₁ := 2 * C' * a with hr₁_def
  have hr₀ : 0 < r₀ := by positivity
  obtain ⟨D, δ, η, hD, hδ, hη, hNT⟩ :=
    Geometry.Neck.exists_neck_transfer_of_edist_lt (r₀ := r₀) (r₁ := r₁) halpha hsmall hr₀
  set ε := min η (a / (8 * C')) with hε_def
  have hε : 0 < ε := lt_min hη (by positivity)
  have hεη : ε ≤ η := min_le_left _ _
  have hεa : ε ≤ a / (8 * C') := min_le_right _ _
  have hεa' : ε ≤ a / 8 := hεa.trans (div_le_div_of_nonneg_left ha.le (by norm_num)
    (by linarith only [hC']))
  set eps := Geometry.Neck.neckModelTolerance alpha with heps_def
  have heps0 : 0 < eps := Geometry.Neck.neckModelTolerance_pos halpha
  set Dn := (D + 2 * eps⁻¹) / Real.sqrt r₀ with hDn_def
  have hDn : 0 ≤ Dn := by positivity
  set d := |C| / Real.sqrt (a / 2) with hd_def
  have hd : 0 ≤ d := by positivity
  set R := Real.sqrt 2 * (d + Dn + 1) with hR_def
  have hR : 0 < R := by positivity
  have hRρ : R / Real.sqrt 2 = d + Dn + 1 := by
    rw [hR_def]
    field_simp
  refine ⟨R, δ, ε, hR, hδ, hε, hεa', ?_⟩
  intro M _ _ _ _ _ g hg V _ Wm _ _ _ _ _ hm φ hφ hinj x hxa hball hquad hjet hscal halt
  have hscV : ∀ y : V, (y : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) →
      |metricScalarAt (g.restrictOpen V) y - metricScalarAt (localPullMetric hm φ hφ) y| < η :=
    fun y hy => (hscal y hy).trans_le hεη
  have hxball : (x : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) := by
    change riemannianEDistOf g (x : M) (x : M) ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hax : |a - metricScalarAt hm (φ x)| < ε := by
    have := hscal x hxball
    rwa [CheegerGromovCompactness.metricScalarAt_restrictOpen, metricScalarAt_localPull,
      hxa] at this
  have hz_lo : 7 * a / 8 < metricScalarAt hm (φ x) := by
    linarith only [hεa', (abs_lt.mp hax).2]
  have hz_hi : metricScalarAt hm (φ x) < 9 * a / 8 := by
    linarith only [hεa', (abs_lt.mp hax).1]
  have hz0 : 0 < metricScalarAt hm (φ x) := by linarith only [ha, hz_lo]
  have hr0a : r₀ ≤ a / 2 :=
    div_le_div_of_nonneg_left ha.le (by norm_num) (by linarith only [hC'])
  rcases halt with hnk | ⟨v, hnkv, hzv, hvz, hdist⟩
  · obtain ⟨nk⟩ := hnk
    have hzr1 : metricScalarAt hm (φ x) ≤ r₁ := by
      rw [hr₁_def]
      nlinarith only [ha, hC', hz_hi]
    obtain ⟨w, hwz, -, hnkw⟩ := hNT g hg V hm φ hφ hinj x hR hball hquad hjet hscV nk
      (by linarith only [hr0a, hz_lo, ha]) hzr1 (d := 1) (by
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.mpr one_pos) (by
          rw [hRρ]
          linarith only [hd])
    left
    rw [hinj hwz] at hnkw
    exact hnkw
  · obtain ⟨nk⟩ := hnkv
    have hv0 : 0 ≤ metricScalarAt hm v :=
      (pos_of_mul_pos_right (hz0.trans_le hzv) (le_trans zero_le_one hC)).le
    have hzC : metricScalarAt hm (φ x) ≤ C' * metricScalarAt hm v :=
      hzv.trans (mul_le_mul_of_nonneg_right hCle hv0)
    have hvr0 : r₀ ≤ metricScalarAt hm v := by
      rw [hr₀_def, div_le_iff₀ (mul_pos two_pos hC'0)]
      linarith only [ha, hz_lo, hzC]
    have hvr1 : metricScalarAt hm v ≤ r₁ := by
      have h1 : metricScalarAt hm v ≤ C' * metricScalarAt hm (φ x) :=
        hvz.trans (mul_le_mul_of_nonneg_right hCle hz0.le)
      rw [hr₁_def]
      nlinarith only [ha, hC', hz_hi, h1]
    have hsa : Real.sqrt (a / 2) ≤ Real.sqrt (metricScalarAt hm (φ x)) :=
      Real.sqrt_le_sqrt (by linarith only [ha, hz_lo])
    have hsa0 : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (by positivity)
    have hdist' : riemannianEDistOf hm (φ x) v < ENNReal.ofReal d := by
      refine hdist.trans_le (ENNReal.ofReal_le_ofReal ?_)
      exact (div_le_div_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans
        (div_le_div_of_nonneg_left (abs_nonneg C) hsa0 hsa)
    obtain ⟨w, hwv, hwball, hnkw⟩ := hNT g hg V hm φ hφ hinj x hR hball hquad hjet hscV nk
      hvr0 hvr1 hdist' (by
        rw [hRρ]
        exact le_add_of_nonneg_right zero_le_one)
    right
    refine ⟨(w : M), hnkw, ?_, ?_⟩
    · have hwK : (w : M) ∈ riemannianClosedBallOf g (x : M) (2 * R) :=
        riemannianClosedBallOf_mono _ _ (by linarith only [hR]) hwball
      have hw_sc := hscal w hwK
      rw [CheegerGromovCompactness.metricScalarAt_restrictOpen, metricScalarAt_localPull,
        hwv] at hw_sc
      rw [hxa]
      exact Geometry.Neck.le_four_mul_of_near_neck_scalars ha hC' hax hzC hw_sc hvr0 hεa
    · obtain ⟨z, hzdef⟩ : ∃ z, z = metricScalarAt hm (φ x) := ⟨_, rfl⟩
      rw [← hzdef] at hdist hsa hz_lo
      have hz0 : 0 < z := by linarith only [ha, hz_lo]
      have hsz : 0 < Real.sqrt z := Real.sqrt_pos.mpr hz0
      have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
      have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
      obtain ⟨rr, hrr_def⟩ : ∃ rr, rr = Real.sqrt 2 * (C / Real.sqrt z) := ⟨_, rfl⟩
      have hrr : 0 < rr := by rw [hrr_def]; exact mul_pos hs2 (div_pos hC0 hsz)
      have hdC : d = C / Real.sqrt (a / 2) := by rw [hd_def, abs_of_pos hC0]
      have hrrd : rr ≤ Real.sqrt 2 * d := by
        rw [hrr_def, hdC]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC0.le hsa0 hsa) hs2.le
      have hrrR : rr ≤ 2 * R := by
        have hRd : Real.sqrt 2 * d ≤ R := by
          rw [hR_def]
          exact mul_le_mul_of_nonneg_left (by linarith only [hDn]) hs2.le
        linarith only [hrrd, hRd, hR]
      have hsub : riemannianClosedBallOf g (x : M) rr ⊆ V :=
        (riemannianClosedBallOf_mono _ _ hrrR).trans hball
      have hcap := DifferentialGeometry.Geometry.Metric.ball_subset_image_of_metric_lower_on_opens
        hm g V φ hφ hinj x hrr hs2 (RiemannianMetricComplete.closedEBall_isCompact hg (x : M) rr)
        hsub (fun y hy v' => by
          have h1 := hquad y (riemannianClosedBallOf_mono _ _ hrrR hy) v'
          rw [localPullMetric_inner] at h1
          rw [Real.sq_sqrt zero_le_two]
          exact h1)
      have hvball : v ∈ riemannianBallOf hm (φ x) (rr / Real.sqrt 2) := by
        have hrr2 : rr / Real.sqrt 2 = C / Real.sqrt z := by
          rw [hrr_def]
          field_simp
        change riemannianEDistOf hm (φ x) v < _
        rw [hrr2]
        exact hdist
      obtain ⟨w', hw', hw'v⟩ := hcap hvball
      have hww : w' = w := hinj (hw'v.trans hwv.symm)
      rw [← hww]
      refine lt_of_le_of_lt hw' ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have hsa' : Real.sqrt a / 2 ≤ Real.sqrt z := by
        have h4 : Real.sqrt a / 2 = Real.sqrt (a / 4) := by
          rw [Real.sqrt_div' a (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h4]
        exact Real.sqrt_le_sqrt (by linarith only [ha, hz_lo])
      have hsa1 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hs2lt : Real.sqrt 2 < 2 := by
        rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      rw [hrr_def, lt_div_iff₀ hsa1]
      have h1 : C / Real.sqrt z ≤ 2 * C / Real.sqrt a := by
        rw [div_le_div_iff₀ hsz hsa1]
        have h5 := mul_le_mul_of_nonneg_left
          (by linarith only [hsa'] : Real.sqrt a ≤ 2 * Real.sqrt z) hC0.le
        linarith only [h5]
      have h2 : Real.sqrt 2 * (C / Real.sqrt z) * Real.sqrt a ≤
          Real.sqrt 2 * (2 * C / Real.sqrt a) * Real.sqrt a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hs2.le) hsa1.le
      have h3 : Real.sqrt 2 * (2 * C / Real.sqrt a) * Real.sqrt a = 2 * Real.sqrt 2 * C := by
        field_simp
      have h4 := mul_lt_mul_of_pos_right hs2lt hC0
      have h5 : C ≤ max C 1 := le_max_left _ _
      linarith only [h2, h3, h4, h5]

private local instance opensSigmaCompactWindow {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)

theorem neck_alternatives_of_local_flow_limit_on_window {alpha : ℝ} (halpha : 0 < alpha)
    (hsmall : 2 * alpha < 1 / 11)
    {X : PointedRiemannianSeq.{w, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{w, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    (hWF : ∀ k, ∀ᶠ j in atTop, ((W k (f j) : Set (X.obj (f j)).M)) ⊆ F.target j)
    {T : ℝ} {c : ℕ → ℝ} (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {σ : ℝ → ℕ → ℝ}
    (hconvσ : ∀ s ∈ Ioc (-T) 0, ∀ k : ℕ, -c k < s → ∀ (K : Set (V k)), IsCompact K →
      ∀ p : ℕ, ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        σ s (f (ψ i)) ∈ Icc (-c k) 0 ∧
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t)) {E : ℕ → Set ℝ}
    (hσE : ∀ s ∈ Ioc (-T) 0, ∀ᶠ n in atTop, σ s n ∉ E n) {q C2 : ℝ} (hC2 : 1 ≤ C2)
    (hW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-c k) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      q < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        IsCompact (connectedComponent z)) :
    ∀ s ∈ Ioc (-T) 0, ∀ x : P.M, 4 * max q 1 < metricScalarAt (G s) x →
      Nonempty (Geometry.Neck.SpatialNeck (G s) (2 * alpha) x) ∨
      (∃ w : P.M, Nonempty (Geometry.Neck.SpatialNeck (G s) (2 * alpha) w) ∧
        metricScalarAt (G s) x ≤ 4 * max C2 1 * metricScalarAt (G s) w ∧
        riemannianEDistOf (G s) x w <
          ENNReal.ofReal (4 * max C2 1 / Real.sqrt (metricScalarAt (G s) x))) ∨
      CompactSpace P.M := by
  intro s hs x hxq
  set a := metricScalarAt (G s) x with ha_def
  set C2' := max C2 1 with hC2'_def
  have ha : 0 < a := by linarith [le_max_right q 1]
  have hqa : q < a / 4 := by linarith [le_max_left q 1]
  by_cases hcptP : CompactSpace P.M
  · exact Or.inr (Or.inr hcptP)
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hgs := hcomplete s hs
  obtain ⟨R, δ, ε, hR, hδ, hε, hεa, hcore⟩ :=
    exists_neck_alternatives_transfer_constants_near.{w} halpha hsmall hC2 ha
  have hcpt2R : IsCompact (riemannianClosedBallOf (G s) x (2 * R)) :=
    RiemannianMetricComplete.closedEBall_isCompact hgs x (2 * R)
  obtain ⟨k₁, hk₁⟩ := hcpt2R.elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun z _ => mem_iUnion.mpr (hVcover z)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := hcT s hs
  set k := max k₁ k₂ with hk_def
  have hball_k : riemannianClosedBallOf (G s) x (2 * R) ⊆ V k :=
    hk₁.trans (hVmono (le_max_left _ _))
  have hxself : x ∈ riemannianClosedBallOf (G s) x (2 * R) := by
    change riemannianEDistOf (G s) x x ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hs_k : -c k < s := lt_of_le_of_lt (neg_le_neg (hcmono (le_max_right _ _))) hk₂
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  let seq : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (V k) := fun i =>
    if hi : N k ≤ ψ i then
      localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G s).restrictOpen (V k)
  have hseq_eq : ∀ i (hi : N k ≤ ψ i),
      seq i = localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi) :=
    fun i hi => dite_eq_left hi
  have hconvk : MetricCInfConvergenceOnCompacts seq
      ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) := by
    intro K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconvσ s hs k hs_k K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', -, hb⟩ := hj₀ i hi
    rw [hseq_eq i hi']
    exact hb
  have hσI : ∀ᶠ i in atTop, σ s (f (ψ i)) ∈ Icc (-c k) 0 := by
    obtain ⟨j₀, hj₀⟩ := hconvσ s hs k hs_k ∅ isCompact_empty 0 1 one_pos
    exact eventually_atTop.mpr ⟨j₀, fun i hi => (hj₀ i hi).choose_spec.1⟩
  have hinj : ∀ j (hj : N k ≤ j), Function.Injective (φ k j hj) := by
    intro j hj z z' hzz
    have h1 : F.map j z = F.map j z' := by
      rw [← hφF k j hj z, ← hφF k j hj z', hzz]
    exact Subtype.ext ((F.partialDiffeomorph j).injOn (hVF k j hj z.2) (hVF k j hj z'.2) h1)
  have href : ∀ i, (Cd.domain i).referenceMetric = (Cd.domain i).limitMetric := by
    intro i
    rw [hcan i]
    rfl
  set xk : V k := ⟨x, hball_k hxself⟩ with hxk_def
  let Kbig : Set (V k) := Subtype.val ⁻¹' riemannianClosedBallOf (G s) x (2 * R)
  have hKbig : IsCompact Kbig := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' Kbig = riemannianClosedBallOf (G s) x (2 * R) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, hball_k hz⟩, hz, rfl⟩
    rw [himg]
    exact hcpt2R
  have hunif := (hconvk Kbig hKbig 2).tendstoUniformlyOn_metricScalarAt hKbig
  have hquad := (hconvk Kbig hKbig 0).eventually_quadratic_bounds hKbig
    (show (0 : ℝ) < 1 / 2 by norm_num)
  have hjet := Geometry.Neck.eventually_metricDerivNorm_swap_le hconvk hKbig
    ⌈(2 * alpha)⁻¹⌉₊ hδ
  have hkr : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 2 := by positivity
  have himage := F.eventually_image_closed_ball_subset Cd href hPc P.basepoint hkr
    (show (1 : ℝ) < 3 / 2 by norm_num)
  have hxball : x ∈ riemannianClosedBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) := by
    have hx' : x ∈ (V k : Set P.M) := xk.2
    rw [hV] at hx'
    exact (show riemannianEDistOf P.metric P.basepoint x < _ from hx').le
  have hEv := (hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
    ((hfψ.eventually ((hW k).and (hσE s hs))).and (hσI.and
      ((hψ.tendsto_atTop.eventually himage).and
        ((hψ.tendsto_atTop.eventually (hWF k)).and
          ((Metric.tendstoUniformlyOn_iff.mp hunif ε hε).and (hquad.and hjet))))))
  obtain ⟨i, hi, ⟨hWi, hsE⟩, hσIi, himg, hWFi, hsc, hq2, hj⟩ := hEv.exists
  have hseq := hseq_eq i hi
  have hzball : ((φ k (ψ i) hi xk : W k (f (ψ i))) : (X.obj (f (ψ i))).M) ∈
      riemannianClosedBallOf (X.obj (f (ψ i))).metric (X.obj (f (ψ i))).basepoint
        ((k + 1 : ℕ) : ℝ) := by
    rw [hφF]
    have h1 := himg.2 ⟨x, hxball, rfl⟩
    have hb : F.map (ψ i) P.basepoint = (X.obj (f (ψ i))).basepoint := F.basepoint_map (ψ i)
    rw [hb] at h1
    exact riemannianClosedBallOf_mono _ _ (by linarith) h1
  have hzpos : a / 2 < metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi xk) := by
    have h1 := hsc xk hxself
    rw [Real.dist_eq, hseq, metricScalarAt_localPull, metricScalarAt_restrictOpen] at h1
    have h2 := (abs_lt.mp h1).2
    have h3 : metricScalarAt (G s) x = a := rfl
    linarith
  have hzq : q < metricScalarAt (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi xk) := by linarith
  have halt := hWi (σ s (f (ψ i))) hσIi hsE _ hzball hzq
  rw [← or_assoc] at halt
  rcases halt with hneck | hZ
  swap
  · refine (hcptP ?_).elim
    have : LocallyConnectedSpace (W k (f (ψ i))) :=
      ChartedSpace.locallyConnectedSpace ThreeSpace _
    let e := (F.partialDiffeomorph (ψ i)).toOpenPartialHomeomorph
    have hZo : IsOpen (Subtype.val '' connectedComponent (φ k (ψ i) hi xk) :
        Set (X.obj (f (ψ i))).M) :=
      (W k (f (ψ i))).isOpen.isOpenMap_subtype_val _ isOpen_connectedComponent
    refine Topology.compactSpace_of_isCompact_isOpen_subset_target e (hZ.image continuous_subtype_val)
      hZo (fun y hy => ?_) (hVF k (ψ i) hi xk.2) ?_
    · obtain ⟨y', -, rfl⟩ := hy
      exact hWFi y'.2
    · refine ⟨φ k (ψ i) hi xk, mem_connectedComponent, ?_⟩
      exact hφF k (ψ i) hi xk
  have hcases := hcore (G s) hgs (V k) (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi)
    (hφ k (ψ i) hi)
    (hinj (ψ i) hi) xk rfl hball_k
    (fun y hy v => by
      have h1 := ((hq2 y hy v).1)
      rw [hseq] at h1
      linarith)
    (fun y hy r hr => by
      have h1 := hj y hy r hr
      rw [hseq] at h1
      exact h1)
    (fun y hy => by
      have h1 := hsc y hy
      rw [Real.dist_eq, hseq] at h1
      exact h1)
    hneck
  exact hcases.imp_right Or.inl

end DifferentialGeometry.CheegerGromovCompactness
end
end

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem exists_metricNoncollapsed_of_parabolic_of_curvatureOperator_nonnegative
    {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {T : ℝ} (hT : 0 < T)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M}
    (hG : IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩)))
    (hG0 : G 0 = P.metric)
    (hcone : ∀ τ ∈ Ioc (-T) 0, ∀ x : P.M,
      metricAlgebraicCurvatureTensorAt (G τ) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    {q Ctime κ : ℝ} (hκ : 0 < κ)
    (hderiv : ∀ τ ∈ Ioo (-T) 0, ∀ x : P.M, q < metricScalarAt (G τ) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic τ) τ| ≤
        Ctime * metricScalarAt (G τ) x ^ 2)
    (hpar : Perelman.ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
        (RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩)) κ 1) :
    ∃ κ' : ℝ, 0 < κ' ∧ MetricNoncollapsed P κ' (Ioc 0 1) := by
  let D := RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩
  let S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M) D := { base.metric := G }
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  set K := max Ctime 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  set c₄ := 10 + max q 0 with hc₄def
  have hc₄ : 10 ≤ c₄ := by
    linarith only [hc₄def, le_max_right q 0]
  obtain ⟨C₀sq, hC₀def⟩ : ∃ C₀sq : ℝ, C₀sq = 200 * c₄ + 2 * (K + 1) * c₄ + 1 / T + 1 :=
    ⟨_, rfl⟩
  have hc₄0 : 0 ≤ c₄ := by linarith only [hc₄]
  have hKc : 0 ≤ 2 * (K + 1) * c₄ := by positivity
  have hT1 : 0 < 1 / T := by positivity
  have hC₀sq : 0 < C₀sq := by rw [hC₀def]; positivity
  set C₀ := Real.sqrt C₀sq with hC₀
  have hC₀pos : 0 < C₀ := Real.sqrt_pos.mpr hC₀sq
  have hC₀sq' : C₀ ^ 2 = C₀sq := Real.sq_sqrt hC₀sq.le
  refine ⟨κ / C₀ ^ 3, by positivity, ?_⟩
  intro x r hr hr0 hbound
  have hr1 : r ≤ 1 := hr.2
  set r' := r / C₀ with hr'def
  have hr'0 : 0 < r' := div_pos hr0 hC₀pos
  have hr'sq : r' ^ 2 = r ^ 2 / C₀sq := by rw [hr'def, div_pow, hC₀sq']
  have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
  have hr20 : 0 < r ^ 2 := by positivity
  set B := 9 / r ^ 2 + max q 0 + 1 with hBdef
  have hB0 : 0 < B := by positivity
  have hBc : B ≤ c₄ / r ^ 2 := by
    rw [hBdef, hc₄def, le_div_iff₀ hr20]
    have h1 : (9 / r ^ 2 + max q 0 + 1) * r ^ 2 = 9 + (max q 0 + 1) * r ^ 2 := by
      field_simp
      ring
    rw [h1]
    have h2 : (max q 0 + 1) * r ^ 2 ≤ max q 0 + 1 :=
      mul_le_of_le_one_right (by positivity) hr2
    linarith only [h2]
  have hqB : q < B := by
    have hq : q ≤ max q 0 := le_max_left q 0
    have hfrac : 0 ≤ 9 / r ^ 2 := by positivity
    linarith only [hBdef, hq, hfrac]
  have hC₀ge1 : 1 ≤ C₀sq := by
    linarith only [hC₀def, hc₄0, hKc, hT1]
  have hC₀ge : 1 ≤ C₀ := by
    rw [hC₀, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hC₀ge1
  have hr'T : r' ^ 2 < T := by
    rw [hr'sq, div_lt_iff₀ hC₀sq]
    have hTC : 1 < T * C₀sq := by
      have h1 : T * C₀sq = T * (200 * c₄ + 2 * (K + 1) * c₄) + T * (1 / T) + T := by
        rw [hC₀def]
        ring
      have h2 : T * (1 / T) = 1 := by field_simp
      have h3 : 0 ≤ T * (200 * c₄ + 2 * (K + 1) * c₄) := by positivity
      linarith only [h1, h2, h3, hT]
    exact hr2.trans_lt hTC
  have hlen : K * (0 - -r' ^ 2) ≤ 1 / (2 * B) := by
    rw [sub_neg_eq_add, zero_add, hr'sq, le_div_iff₀ (by positivity)]
    have h1 : K * (r ^ 2 / C₀sq) * (2 * B) ≤ K * (r ^ 2 / C₀sq) * (2 * (c₄ / r ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hBc]) (by positivity)
    have h2 : K * (r ^ 2 / C₀sq) * (2 * (c₄ / r ^ 2)) = 2 * K * c₄ / C₀sq := by
      field_simp
    have h3 : 2 * K * c₄ ≤ C₀sq := by
      have : 2 * K * c₄ ≤ 2 * (K + 1) * c₄ := by nlinarith only [hc₄0]
      linarith only [this, hC₀def, hc₄0, hT1]
    have h4 : 2 * K * c₄ / C₀sq ≤ 1 := (div_le_one hC₀sq).mpr h3
    linarith only [h1, h2, h4]
  have hmemD : ∀ s ∈ Icc (-r' ^ 2) 0, s ∈ Ioc (-T) 0 := fun s hs => ⟨by linarith only [hr'T, hs.1], hs.2⟩
  have hR0 : ∀ y ∈ riemannianBallOf P.metric x r, metricScalarAt (G 0) y ≤ 9 / r ^ 2 := by
    intro y hy
    have h1 := hbound y hy
    have h2 := scalar_abs_le_rm P.metric y
    have hdimy : (Module.finrank ℝ (TangentSpace Topology.Manifold.ThreeSpaceModel y) : ℝ) = 3 := by
      change (Module.finrank ℝ ThreeSpace : ℝ) = 3
      rw [hdim]
      norm_num
    rw [hdimy] at h2
    have h3 : Real.sqrt (Tensor0SBundle.normSq0S P.metric y 4 (metricRm04At P.metric y)) ≤
        1 / r ^ 2 := by
      rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity)]
      calc Tensor0SBundle.normSq0S P.metric y 4 (metricRm04At P.metric y) * (r ^ 2) ^ 2
          = r ^ 4 * Tensor0SBundle.normSq0S P.metric y 4 (metricRm04At P.metric y) := by ring
        _ ≤ 1 := h1
    rw [hG0]
    have h4 := (abs_le.mp h2).2
    have h5 : (3 : ℝ) ^ 2 * (1 / r ^ 2) = 9 / r ^ 2 := by ring
    calc metricScalarAt P.metric y
        ≤ (3 : ℝ) ^ 2 * Real.sqrt
          (Tensor0SBundle.normSq0S P.metric y 4 (metricRm04At P.metric y)) := h4
      _ ≤ (3 : ℝ) ^ 2 * (1 / r ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = 9 / r ^ 2 := h5
  have hball' : riemannianBallOf P.metric x r' ⊆ riemannianBallOf P.metric x r :=
    riemannianBallOf_mono _ _ (div_le_self hr0.le hC₀ge)
  have hRs : ∀ y ∈ riemannianBallOf P.metric x r', ∀ s ∈ Icc (-r' ^ 2) 0,
      metricScalarAt (G s) y ≤ 2 * B := by
    intro y hy
    have hcont : ContinuousOn (fun w => metricScalarAt (G w) y) (Icc (-r' ^ 2) 0) := by
      have hc : ContinuousOn (fun w : ℝ => S.scalar w y) (Ioc (-T) 0) :=
        hG.scalarCont.comp (f := fun w : ℝ => (w, y))
          (continuousOn_id.prodMk continuousOn_const) (fun w hw => ⟨hw, mem_univ y⟩)
      exact hc.mono hmemD
    have hdiffAt : ∀ v ∈ Ioo (-r' ^ 2) 0,
        DifferentiableAt ℝ (fun w => metricScalarAt (G w) y) v := by
      intro v hv
      have hv' : v ∈ Ioo (-T) 0 := ⟨by linarith only [hr'T, hv.1], hv.2⟩
      have h := hG.scalarTime (K := Ioo (-T) 0) (t := v) hv' (fun w hw => ⟨hw.1, hw.2.le⟩) y
      exact h.differentiableAt (Ioo_mem_nhds hv'.1 hv'.2)
    refine DifferentialGeometry.Analysis.le_two_mul_of_abs_deriv_le_mul_sq hB0 hK hcont hdiffAt
      ?_ ((hR0 y (hball' hy)).trans (by linarith only [hBdef, le_max_right q 0])) hlen
    intro v hv hBv
    have hv' : v ∈ Ioo (-T) 0 := ⟨by linarith only [hr'T, hv.1], hv.2⟩
    have h := hderiv v hv' y (hqB.trans hBv)
    rw [(hdiffAt v hv).derivWithin (uniqueDiffWithinAt_Iic v)] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have h0D : (0 : ℝ) ∈ D.carrier := ⟨neg_lt_zero.mpr hT, le_rfl⟩
  let B' : Perelman.FlowMetricBall S ⟨0, h0D⟩ := ⟨x, r', hr'0⟩
  have hctrl : B'.IsParabolicallyRmControlled := by
    refine ⟨fun s hs => ?_, fun s hs y hy => ?_⟩
    · change s ∈ Icc ((0 : ℝ) - r' ^ 2) 0 at hs
      exact hmemD s ⟨by linarith only [hs.1], hs.2⟩
    change s ∈ Icc ((0 : ℝ) - r' ^ 2) 0 at hs
    have hs' : s ∈ Icc (-r' ^ 2) 0 := ⟨by linarith only [hs.1], hs.2⟩
    have hy' : y ∈ riemannianBallOf P.metric x r' := by
      change riemannianEDistOf (G 0) x y < ENNReal.ofReal r' at hy
      rw [hG0] at hy
      exact hy
    have hRy := hRs y hy' s hs'
    have hcone' := hcone s (hmemD s hs') y
    have hnorm := normSq_metricRm04_le_scalar_sq_of_curvatureOperator_nonnegative
      (G s) y hdim hcone'
    have hnn := metricScalarAt_nonnegative_of_curvatureOperator_nonnegative (G s) y hcone'
    change r' ^ 4 * Tensor0SBundle.normSq0S (G s) y 4 (metricRm04 (G s) y) ≤ 1
    have h1 : Tensor0SBundle.normSq0S (G s) y 4 (metricRm04 (G s) y) ≤ 100 ^ 2 * (2 * B) ^ 2 :=
      hnorm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hRy 2) (by norm_num))
    have h2 : r' ^ 2 * (200 * B) ≤ 1 := by
      rw [hr'sq]
      have h3 : r ^ 2 / C₀sq * (200 * B) ≤ r ^ 2 / C₀sq * (200 * (c₄ / r ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hBc]) (by positivity)
      have h4 : r ^ 2 / C₀sq * (200 * (c₄ / r ^ 2)) = 200 * c₄ / C₀sq := by field_simp
      have h5 : 200 * c₄ ≤ C₀sq := by linarith only [hC₀def, hKc, hT1]
      have h6 : 200 * c₄ / C₀sq ≤ 1 := (div_le_one hC₀sq).mpr h5
      linarith only [h3, h4, h6]
    have hn0 : 0 ≤ Tensor0SBundle.normSq0S (G s) y 4 (metricRm04 (G s) y) :=
      Tensor0SBundle.normSq0S_nonneg _ _ _ _
    have h7 : r' ^ 4 * (100 ^ 2 * (2 * B) ^ 2) = (r' ^ 2 * (200 * B)) ^ 2 := by ring
    have h8 : (r' ^ 2 * (200 * B)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) h2
    calc r' ^ 4 * Tensor0SBundle.normSq0S (G s) y 4 (metricRm04 (G s) y)
        ≤ r' ^ 4 * (100 ^ 2 * (2 * B) ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ 1 := by rw [h7]; exact h8
  have hr'1 : B'.radius ≤ 1 := (div_le_self hr0.le hC₀ge).trans hr1
  obtain ⟨-, hvol⟩ := hpar.2 ⟨0, h0D⟩ B' hr'1 hctrl
  have hvolB : B'.volume = Integral.Measure.riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P.M P.metric
      (riemannianBallOf P.metric x r') := by
    simp only [Perelman.FlowMetricBall.volume, Perelman.FlowMetricBall.set,
      Perelman.FlowMetricBall.setAt, Integral.Measure.volumeMeasureOn_eq_metric,
      SolutionOn.family_metric]
    change Integral.Measure.riemannianVolumeMeasure Topology.Manifold.ThreeSpaceModel P.M (G 0)
      (riemannianBallOf (G 0) x r') = _
    rw [hG0]
  rw [hvolB, hdim] at hvol
  refine le_trans ?_ (hvol.trans (MeasureTheory.measure_mono hball'))
  change ENNReal.ofReal (κ / C₀ ^ 3 * r ^ 3) ≤ ENNReal.ofReal κ * ENNReal.ofReal (r / C₀) ^ 3
  rw [← ENNReal.ofReal_pow hr'0.le, ← ENNReal.ofReal_mul hκ.le]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [div_pow]
  field_simp

private local instance opensSigmaCompactMaximalWindow {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ThreeSpace Y] [SigmaCompactSpace Y] (U : TopologicalSpace.Opens Y) :
    SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen Topology.Manifold.ThreeSpaceModel U.isOpen)

theorem scalar_le_at_distance_of_local_flow_limit_on_window
    {X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), TopologicalSpace.Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    {V : ℕ → TopologicalSpace.Opens P.M} (hVmono : Monotone V) (hVcover : ∀ x : P.M, ∃ k, x ∈ V k)
    {N : ℕ → ℕ} {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    (hinj : ∀ k j (hj : N k ≤ j), Function.Injective (φ k j hj))
    {T : ℝ} {c : ℕ → ℝ} (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M}
    (hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (happrox : ∀ A Dd : ℝ, ∃ C : ℝ, ∀ k : ℕ, ∀ τ ∈ Icc (-c k) 0, τ < 0 → ∀ᶠ n in atTop,
      ∀ z x : W k n, metricScalarAt (h k n τ) z ≤ A →
        riemannianEDistOf (h k n τ) z x < ENNReal.ofReal Dd →
        metricScalarAt (h k n τ) x ≤ C) :
    ∀ A Dd : ℝ, ∃ C : ℝ, ∀ τ ∈ Ioo (-T) 0, ∀ z x : P.M,
      metricScalarAt (G τ) z ≤ A → riemannianEDistOf (G τ) z x < ENNReal.ofReal Dd →
        metricScalarAt (G τ) x ≤ C := by
  intro A Dd
  obtain ⟨C', hC'⟩ := happrox (A + 1) (Dd + 1)
  refine ⟨C' + 1, fun τ hτ z x hz hzx => ?_⟩
  have hDd : 0 < Dd := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hzx)
  have hτ' : τ ∈ Ioc (-T) 0 := ⟨hτ.1, hτ.2.le⟩
  have hgs := hcomplete τ hτ'
  set r := Dd + 1 / 2 with hrdef
  have hr : 0 < r := by positivity
  have hcptr : IsCompact (riemannianClosedBallOf (G τ) z r) :=
    RiemannianMetricComplete.closedEBall_isCompact hgs z r
  obtain ⟨k₁, hk₁⟩ := hcptr.elim_directed_cover (fun k => (V k : Set P.M))
    (fun k => (V k).isOpen) (fun w _ => mem_iUnion.mpr (hVcover w)) hVmono.directed_le
  obtain ⟨k₂, hk₂⟩ := hcT τ hτ'
  set k := max k₁ k₂ with hk_def
  have hball_k : riemannianClosedBallOf (G τ) z r ⊆ V k :=
    hk₁.trans (hVmono (le_max_left _ _))
  have hτk : τ ∈ Icc (-c k) 0 :=
    ⟨((neg_le_neg (hcmono (le_max_right _ _))).trans hk₂.le), hτ.2.le⟩
  have hzself : z ∈ riemannianClosedBallOf (G τ) z r := by
    change riemannianEDistOf (G τ) z z ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hdzx : riemannianEDistOf (G τ) z x < ENNReal.ofReal r :=
    hzx.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hrdef]))
  have hxself : x ∈ riemannianClosedBallOf (G τ) z r := hdzx.le
  set zk : V k := ⟨z, hball_k hzself⟩ with hzk_def
  set xk : V k := ⟨x, hball_k hxself⟩ with hxk_def
  let Kbig : Set (V k) := Subtype.val ⁻¹' riemannianClosedBallOf (G τ) z r
  have hKbig : IsCompact Kbig := by
    rw [Subtype.isCompact_iff]
    have himg : Subtype.val '' Kbig = riemannianClosedBallOf (G τ) z r := by
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩
        exact hw'
      · intro hw
        exact ⟨⟨w, hball_k hw⟩, hw, rfl⟩
    rw [himg]
    exact hcptr
  let seq : ℕ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (V k) := fun i =>
    if hi : N k ≤ ψ i then
      localPullMetric (h k (f (ψ i)) τ) (φ k (ψ i) hi) (hφ k (ψ i) hi)
    else (G τ).restrictOpen (V k)
  have hseq_eq : ∀ i (hi : N k ≤ ψ i),
      seq i = localPullMetric (h k (f (ψ i)) τ) (φ k (ψ i) hi) (hφ k (ψ i) hi) :=
    fun i hi => dite_eq_left hi
  have hconvk : MetricCInfConvergenceOnCompacts seq
      ((G τ).restrictOpen (V k)) (P.metric.restrictOpen (V k)) := by
    intro K hK p η hη
    obtain ⟨j₀, hj₀⟩ := hconv k K hK p η hη
    refine ⟨j₀, fun i hi => ?_⟩
    obtain ⟨hi', hb⟩ := hj₀ i hi
    rw [hseq_eq i hi']
    exact hb τ hτk
  set ε₀ := min 1 (1 / Dd) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min one_pos (by positivity)
  have hunif := (hconvk Kbig hKbig 2).tendstoUniformlyOn_metricScalarAt hKbig
  have hquad := hconvk.eventually_quadratic_bounds hKbig hε₀
  have hfψ : Tendsto (fun i => f (ψ i)) atTop atTop := (hf.comp hψ).tendsto_atTop
  obtain ⟨i, hi, hsc, hq2, happ⟩ :=
    ((hψ.tendsto_atTop.eventually (eventually_ge_atTop (N k))).and
      ((Metric.tendstoUniformlyOn_iff.mp hunif (1 / 2) (by norm_num)).and
        (hquad.and (hfψ.eventually (hC' k τ hτk hτ.2))))).exists
  have hseq := hseq_eq i hi
  set L := Real.sqrt (1 + ε₀) with hLdef
  have hL : 0 < L := Real.sqrt_pos.mpr (by linarith only [hε₀])
  have hdist := DifferentialGeometry.Geometry.Metric.edistOf_map_le_of_metric_upper_on_opens
    (h k (f (ψ i)) τ) (G τ) (V k) (φ k (ψ i) hi) (hφ k (ψ i) hi) (hinj k (ψ i) hi) zk xk hr hL
    hball_k (fun y hy v => by
      have h1 := (hq2 y hy v).2
      rw [hseq, localPullMetric_inner] at h1
      rw [hLdef, Real.sq_sqrt (by linarith only [hε₀])]
      exact h1) hdzx
  have hdist' : riemannianEDistOf (h k (f (ψ i)) τ) (φ k (ψ i) hi zk) (φ k (ψ i) hi xk) <
      ENNReal.ofReal (Dd + 1) := by
    refine lt_of_le_of_lt hdist ?_
    have hne : riemannianEDistOf (G τ) z x ≠ ⊤ := ne_top_of_lt hzx
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_mul hL.le]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hd : (riemannianEDistOf (G τ) z x).toReal < Dd :=
      (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr hzx |>.trans_le
        (le_of_eq (ENNReal.toReal_ofReal hDd.le))
    have hLDd : L * Dd ≤ Dd + 1 := by
      have h1 : L * Dd = Real.sqrt ((1 + ε₀) * Dd ^ 2) := by
        rw [Real.sqrt_mul (by linarith only [hε₀]), Real.sqrt_sq hDd.le]
      have hζD : ε₀ * Dd ≤ 1 := by
        calc ε₀ * Dd ≤ 1 / Dd * Dd := mul_le_mul_of_nonneg_right (min_le_right _ _) hDd.le
          _ = 1 := by field_simp
      have h2 : (1 + ε₀) * Dd ^ 2 ≤ (Dd + 1) ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hζD hDd.le, hDd]
      rw [h1]
      calc Real.sqrt ((1 + ε₀) * Dd ^ 2) ≤ Real.sqrt ((Dd + 1) ^ 2) := Real.sqrt_le_sqrt h2
        _ = Dd + 1 := Real.sqrt_sq (by linarith only [hDd])
    have h3 : L * (riemannianEDistOf (G τ) z x).toReal < L * Dd :=
      mul_lt_mul_of_pos_left hd hL
    exact h3.trans_le hLDd
  have hzsc : metricScalarAt (h k (f (ψ i)) τ) (φ k (ψ i) hi zk) ≤ A + 1 := by
    have h1 := hsc zk hzself
    rw [Real.dist_eq, hseq, metricScalarAt_localPull, metricScalarAt_restrictOpen] at h1
    have h2 := (abs_lt.mp h1).1
    change metricScalarAt (G τ) z ≤ A at hz
    linarith only [h2, hz]
  have hxsc := happ _ _ hzsc hdist'
  have h1 := hsc xk hxself
  rw [Real.dist_eq, hseq, metricScalarAt_localPull, metricScalarAt_restrictOpen] at h1
  have h2 := (abs_lt.mp h1).2
  change metricScalarAt (G τ) x - _ < _ at h2
  linarith only [h2, hxsc]

def crossingWindowNeckAccuracy : ℝ :=
  Geometry.Neck.neckModelTolerance (min (windowNeckAccuracy.{u} / 2) (1 / 44))

theorem crossingWindowNeckAccuracy_pos : 0 < crossingWindowNeckAccuracy.{u} :=
  Geometry.Neck.neckModelTolerance_pos (lt_min (half_pos windowNeckAccuracy_pos) (by norm_num))

theorem exists_uniform_scalar_bound_of_local_flow_limit_on_window
    {X : PointedRiemannianSeq.{u, 0, 0} Topology.Manifold.ThreeSpaceModel} {P : PointedRiemannianManifold.{u, 0, 0} Topology.Manifold.ThreeSpaceModel}
    {W : ∀ (_ : ℕ) (n : ℕ), TopologicalSpace.Opens (X.obj n).M}
    {h : ∀ k n, ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel (W k n)} {f : ℕ → ℕ} (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (Cd : MetricConvergenceData F)
    (hcan : ∀ n, Cd.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    (hPc : MetricComplete P) (hconn : ConnectedSpace P.M) {V : ℕ → TopologicalSpace.Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    {N : ℕ → ℕ} (hVF : ∀ k j, N k ≤ j → (V k : Set P.M) ⊆ F.source j)
    {φ : ∀ k j, N k ≤ j → V k → W k (f j)}
    {hφ : ∀ k j (hj : N k ≤ j), IsLocalDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel ∞ (φ k j hj)}
    (hφF : ∀ k j (hj : N k ≤ j) (z : V k),
      ((φ k j hj z : W k (f j)) : (X.obj (f j)).M) = F.map j z)
    (hWF : ∀ k, ∀ᶠ j in atTop, ((W k (f j) : Set (X.obj (f j)).M)) ⊆ F.target j)
    {T : ℝ} (hT : 0 < T) {c τ : ℕ → ℝ} (hτ : ∀ k, 0 < τ k) (hcτ : ∀ k, c k < τ k)
    (hcmono : Monotone c) (hcT : ∀ s ∈ Ioc (-T) 0, ∃ k, -c k < s)
    {G : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel P.M} (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
      (RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (K : Set (V k)), IsCompact K → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i, ∀ t ∈ Icc (-c k) 0,
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) t) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η)
    (hsol : ∀ k : ℕ, ∀ᶠ n in atTop, IsSolutionOn ({ base.metric := h k n } :
      SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := W k n)
        (RealTimeInterval.closed (-τ k) 0 (neg_nonpos.mpr (hτ k).le))))
    {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {Phi : ℝ → ℝ}
    (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ t ∈ Icc (-c k) 0, ∀ x : W k n,
      curvatureOperatorLowerBoundAt (h k n t) x (metricAlgebraicCurvatureTensorAt (h k n t) x)
        (DifferentialGeometry.Analysis.rescalePinchingFunction (Q n) Phi (metricScalarAt (h k n t) x)))
    (hLip : ∀ k p : ℕ, ∃ L : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-c k) 0,
      ∀ σ' ∈ Icc (-c k) 0,
        ∀ z : W k n, (z : (X.obj n).M) ∈
            riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 2 : ℕ) : ℝ) →
          ∀ a : ℕ, a ≤ p → metricDerivNorm a (h k n σ) (h k n σ') (h k n 0) z ≤ L * |σ - σ'|)
    {E : ℕ → Set ℝ} {ζ : ℕ → ℝ} (hζ : Tendsto ζ atTop (𝓝 0))
    (hE : ∀ n, (E n \ Icc (-(ζ n)) 0).Finite)
    {eps qW C2 qD Ctime κ : ℝ} (heps : eps ≤ crossingWindowNeckAccuracy.{u}) (hC2 : 1 ≤ C2)
    (hκ : 0 < κ)
    (hW : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-c k) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      qW < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) eps w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        IsCompact (connectedComponent z))
    (hderiv : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Ioo (-τ k) 0, s ∉ E n →
      ∀ z : W k n, qD < metricScalarAt (h k n s) z →
        |derivWithin (fun v => metricScalarAt (h k n v) z) (Iic s) s| ≤
          Ctime * metricScalarAt (h k n s) z ^ 2)
    (hpar : (∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t)) →
      Perelman.ParabolicallyKappaNoncollapsedBelowScale ({ base.metric := G } :
        SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
          (RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩)) κ 1)
    (happrox : ∀ A Dd : ℝ, ∃ C : ℝ, ∀ k : ℕ, ∀ τ ∈ Icc (-c k) 0, τ < 0 → ∀ᶠ n in atTop,
      ∀ z x : W k n, metricScalarAt (h k n τ) z ≤ A →
        riemannianEDistOf (h k n τ) z x < ENNReal.ofReal Dd →
        metricScalarAt (h k n τ) x ≤ C) :
    ∃ C : ℝ, ∀ t ∈ Ioc (-T) 0, ∀ x : P.M, metricScalarAt (G t) x ≤ C := by
  set alpha := min (windowNeckAccuracy.{u} / 2) (1 / 44) with halpha_def
  have halpha : 0 < alpha := lt_min (half_pos windowNeckAccuracy_pos) (by norm_num)
  have h2α : 2 * alpha ≤ windowNeckAccuracy.{u} := by
    have := min_le_left (windowNeckAccuracy.{u} / 2) (1 / 44 : ℝ)
    linarith only [halpha_def, this]
  have hsmall : 2 * alpha < 1 / 11 := by
    have := min_le_right (windowNeckAccuracy.{u} / 2) (1 / 44 : ℝ)
    linarith only [halpha_def, this]
  have hnmt : Geometry.Neck.neckModelTolerance alpha < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le alpha).trans_lt (by linarith only [halpha, hsmall])
  obtain ⟨hVmono, hVcover⟩ := Geometry.Metric.monotone_and_cover_of_riemannianBallOf_eq hconn hV
  have hcone := curvatureOperator_nonnegative_of_local_pinching_limit_on_window hf hVmono hVcover
    hcmono hcT hψ hconv hQ hPhi hpinch
  have hcompl0 : RiemannianMetricComplete (G 0) := by
    rw [hG0]
    exact ⟨CheegerGromovCompactness.MetricComplete.complete P hPc⟩
  have hcomplete : ∀ t ∈ Ioc (-T) 0, RiemannianMetricComplete (G t) := by
    as_aux_lemma =>
      exact fun t ht =>
        complete_at_earlier_time_of_ricci_nonnegative
          ({ base.metric := G } : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := P.M)
            (RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩)) hGsol
          (a := t) (b := 0) (fun r hr => ⟨ht.1.trans_le hr.1, hr.2⟩)
          (fun r hr => ⟨ht.1.trans hr.1, hr.2⟩)
          (fun r hr x v => metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
            (G r) x (hcone r ⟨ht.1.trans hr.1, hr.2.le⟩ x) v) hcompl0 ⟨le_rfl, ht.2⟩
  have hder := abs_derivWithin_scalar_le_of_local_flow_limit_of_shrinking_sliver_on_window hf
    hVmono hVcover hT hτ hcτ hcmono hcT hGsol hψ hconv hsol hζ hE hderiv
  obtain ⟨κ', hκ', hnc⟩ := exists_metricNoncollapsed_of_parabolic_of_curvatureOperator_nonnegative
    hT hGsol hG0 hcone hκ hder (hpar hcomplete)
  have hinj : ∀ k j (hj : N k ≤ j), Function.Injective (φ k j hj) := by
    as_aux_lemma =>
      intro k j hj z z' hzz
      have h1 : F.map j z = F.map j z' := by
        rw [← hφF k j hj z, ← hφF k j hj z', hzz]
      exact Subtype.ext ((F.partialDiffeomorph j).injOn (hVF k j hj z.2) (hVF k j hj z'.2) h1)
  have hRP := scalar_le_at_distance_of_local_flow_limit_on_window hf hVmono hVcover hinj hcmono
    hcT hcomplete hψ hconv happrox
  have hsel : ∀ s : ℝ, ∃ σ : ℕ → ℝ, s ≤ 0 →
      Tendsto σ atTop (𝓝 s) ∧ ∀ n, σ n ≤ s ∧ σ n ∉ E n := fun s =>
    if hs : s ≤ 0 then (exists_tendsto_forall_notMem_of_finite_diff_Icc hζ hE hs).imp
      fun _ hσ _ => hσ
    else ⟨0, fun h => absurd h hs⟩
  choose σ hσ using hsel
  have hσE : ∀ s ∈ Ioc (-T) 0, ∀ᶠ n in atTop, σ s n ∉ E n := fun s hs =>
    Eventually.of_forall fun n => ((hσ s hs.2).2 n).2
  have hconvσ : ∀ s ∈ Ioc (-T) 0, ∀ k : ℕ, -c k < s → ∀ (K : Set (V k)), IsCompact K →
      ∀ p : ℕ, ∀ η : ℝ, 0 < η → ∃ j₀ : ℕ, ∀ i ≥ j₀, ∃ hi : N k ≤ ψ i,
        σ s (f (ψ i)) ∈ Icc (-c k) 0 ∧
        metricDerivNormSupOn K p
          (localPullMetric (h k (f (ψ i)) (σ s (f (ψ i)))) (φ k (ψ i) hi) (hφ k (ψ i) hi))
          ((G s).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < η :=
    fun s hs k hk K hK p η hη =>
      tendsto_metricDerivNormSupOn_localPull_shifted_of_time_lipschitz_on_window hf F Cd hcan hPc
        hV hφF hG0 hψ hconv hLip hs.2 (hσ s hs.2).1 (fun n => ((hσ s hs.2).2 n).1) k hk K hK p hη
  have hW' : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ s ∈ Icc (-c k) 0, s ∉ E n → ∀ z : W k n,
      (z : (X.obj n).M) ∈
        riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint ((k + 1 : ℕ) : ℝ) →
      qW < metricScalarAt (h k n s) z →
      Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) z) ∨
        (∃ w : W k n, Nonempty (Geometry.Neck.SpatialNeck (h k n s) (Geometry.Neck.neckModelTolerance alpha) w) ∧
          metricScalarAt (h k n s) z ≤ C2 * metricScalarAt (h k n s) w ∧
          metricScalarAt (h k n s) w ≤ C2 * metricScalarAt (h k n s) z ∧
          riemannianEDistOf (h k n s) z w <
            ENNReal.ofReal (C2 / Real.sqrt (metricScalarAt (h k n s) z))) ∨
        IsCompact (connectedComponent z) := by
    as_aux_lemma =>
      intro k
      filter_upwards [hW k] with n hn s hs hsE z hz hq
      rcases hn s hs hsE z hz hq with hnk | ⟨w, hnk, h1⟩ | h3
      · obtain ⟨nk⟩ := hnk
        exact Or.inl ⟨nk.mono heps hnmt⟩
      · obtain ⟨nk⟩ := hnk
        exact Or.inr (Or.inl ⟨w, ⟨nk.mono heps hnmt⟩, h1⟩)
      · exact Or.inr (Or.inr h3)
  have halt := neck_alternatives_of_local_flow_limit_on_window halpha hsmall hf F Cd hcan hPc hconn
    hV hVF hφF hWF hcmono hcT hψ hconvσ hcomplete hσE hC2 hW'
  set C4 := 4 * max C2 1 with hC4def
  set qA := max (4 * max qW 1) (max (4 * max qD 1) ((2 * max C2 1) ^ 2)) with hqAdef
  have hqW : 4 * max qW 1 ≤ qA := le_max_left _ _
  have hqD : 4 * max qD 1 ≤ qA := (le_max_left _ _).trans (le_max_right _ _)
  have hqC : (2 * max C2 1) ^ 2 ≤ qA := (le_max_right _ _).trans (le_max_right _ _)
  have hW4 : ∀ t ∈ Ioc (-T) 0, ∀ x : P.M, qA < metricScalarAt (G t) x →
      Nonempty (Geometry.Neck.SpatialNeck (G t) (2 * alpha) x) ∨
      (∃ w : P.M, Nonempty (Geometry.Neck.SpatialNeck (G t) (2 * alpha) w) ∧
        metricScalarAt (G t) x ≤ C4 * metricScalarAt (G t) w ∧
        riemannianEDistOf (G t) x w < ENNReal.ofReal 2) ∨
      CompactSpace P.M := by
    as_aux_lemma =>
      intro t ht x hx
      rcases halt t ht x (hqW.trans_lt hx) with h1 | ⟨w, hw, hxw, hd⟩ | h3
      · exact Or.inl h1
      · refine Or.inr (Or.inl ⟨w, hw, hxw, hd.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩)
        have hC1 : 0 < max C2 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have hsq : 2 * max C2 1 < Real.sqrt (metricScalarAt (G t) x) :=
          (Real.lt_sqrt (by positivity)).mpr (hqC.trans_lt hx)
        have hs0 : 0 < Real.sqrt (metricScalarAt (G t) x) := by linarith only [hC1, hsq]
        rw [div_le_iff₀ hs0, hC4def]
        linarith only [hsq]
      · exact Or.inr (Or.inr h3)
  have hC0 : 0 ≤ 16 * max Ctime 0 := by positivity
  have hder4 : ∀ t ∈ Ioo (-T) 0, ∀ x : P.M, qA < metricScalarAt (G t) x →
      |derivWithin (fun v => metricScalarAt (G v) x) (Iic t) t| ≤
        ((⟨16 * max Ctime 0, hC0⟩ : ℝ≥0) : ℝ) * metricScalarAt (G t) x ^ 2 :=
    fun t ht x hx => hder t ht x (hqD.trans_lt hx)
  let _ : ConnectedSpace P.M := hconn
  exact exists_uniform_scalar_bound_on_openClosed_window_of_neck_alternatives.{u}.choose_spec.2
    hT G hGsol hG0 hcomplete hcone ⟨κ', hκ', hnc⟩ h2α hW4 hder4 hRP

end DifferentialGeometry.RicciFlow.Surgery.Topology

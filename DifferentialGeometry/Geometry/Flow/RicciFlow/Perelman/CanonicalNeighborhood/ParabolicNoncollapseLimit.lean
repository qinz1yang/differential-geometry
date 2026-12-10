module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence
public import DifferentialGeometry.Geometry.Neck.CompactDomainVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessTransport
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Comparison.ScalarComparison

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology ContDiff ENNReal


namespace DifferentialGeometry.Geometry.Metric.Comparison

end DifferentialGeometry.Geometry.Metric.Comparison


namespace DifferentialGeometry.RicciFlow.Compactness.Limits.ConvergesOn

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Neck
open scoped _root_.Manifold

universe u

section Limit

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem isKappaNoncollapsed_of_isParabolicallyRmControlled
    {X : Foundations.FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    (hconv : ConvergesOn F S D) {time : D.FlowTime}
    (hcomplete : RiemannianMetricComplete (S.metric time))
    (B : Noncollapsing.FlowMetricBall S time) (hB : B.IsParabolicallyRmControlled) {kappa : ℝ}
    (hseq : ∀ᶠ i in atTop,
      Perelman.ParabolicallyKappaNoncollapsedBelowScale (X.term (f i)).S (X.interval (f i)) kappa (B.radius / 5)) :
    B.IsKappaNoncollapsed (kappa / 250) := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hdim : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  set t : ℝ := (time : ℝ)
  set r : ℝ := B.radius
  set p : P.M := B.center
  have hr : 0 < r := B.radius_pos
  have hcpt : ∀ ρ : ℝ, IsCompact (riemannianClosedBallOf (S.metric t) p ρ) :=
    fun ρ => RiemannianMetricComplete.closedEBall_isCompact hcomplete p ρ
  set eps : ℝ := min (1 / 10) (1 / (40 * r ^ 2))
  have hr2 : 0 < r ^ 2 := by positivity
  have heps : 0 < eps := lt_min (by norm_num) (by positivity)
  have heps10 : eps ≤ 1 / 10 := min_le_left _ _
  have hepsK : 40 * eps ≤ 1 / r ^ 2 := by
    have h1 : eps ≤ 1 / (40 * r ^ 2) := min_le_right _ _
    have h2 : 40 * (1 / (40 * r ^ 2)) = 1 / r ^ 2 := by field_simp
    linarith only [h1, h2]
  have hev := hconv (riemannianClosedBallOf (S.metric t) p r) (hcpt r) (t - r ^ 2) t
    (by linarith only [hr2]) hB.1 2 eps heps
  obtain ⟨i, ⟨hwin, hsrc, ⟨C⟩⟩, hk⟩ := (hev.and hseq).exists
  have httimes : t ∈ Icc (t - r ^ 2) t := ⟨by linarith only [hr2], le_rfl⟩
  have hti : t ∈ (X.interval (f i)).carrier := hwin httimes
  let G := F.partialDiffeomorph i
  let τ : (X.interval (f i)).FlowTime := ⟨t, hti⟩
  let Bi : Noncollapsing.FlowMetricBall (X.term (f i)).S τ := ⟨G p, r / 5, by positivity⟩
  have hsmall : riemannianClosedBallOf (S.metric t) p (r / 4) ⊆
      riemannianClosedBallOf (S.metric t) p r :=
    riemannianClosedBallOf_mono _ _ (by linarith only [hr])
  have hsmallB : riemannianClosedBallOf (S.metric t) p (r / 4) ⊆ B.set := by
    intro y hy
    change riemannianEDistOf (S.metric t) p y < ENNReal.ofReal r
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith only [hr]))
  have hcap : riemannianBallOf ((X.term (f i)).S.metric t) (G p) (r / 5) ⊆
      (G : P.M → (X.term (f i)).M) '' riemannianClosedBallOf (S.metric t) p (r / 4) := by
    have hcap := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (S.metric t)
      ((X.term (f i)).S.metric t) G p (R := r / 4) (L := 5 / 4) (by positivity)
      (by norm_num) (hcpt _) (hsmall.trans hsrc) (by
        intro y hy v
        have hy' := hsmall hy
        have he := (C.equivalence t httimes y hy' v).1
        rw [C.pullback_eq t y hy' (fun _ => v)] at he
        have h0 := Bounds.HasCurvDerivBound.inner_self_nonneg (S.metric t) y v
        change (1 - eps) * (S.metric t).inner y v v ≤ _ at he
        nlinarith only [he, h0, heps10])
    have hrad : r / 4 / (5 / 4) = r / 5 := by ring
    rwa [hrad] at hcap
  have hsub : Icc (t - (r / 5) ^ 2) t ⊆ Icc (t - r ^ 2) t := by
    intro s hs
    exact ⟨by nlinarith only [hs.1, sq_nonneg r], hs.2⟩
  have hBi : Bi.IsParabolicallyRmControlled := by
    refine ⟨fun s hs => hwin (hsub hs), fun s hs z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hcap hz
    have hyr := hsmall hy
    have hlim := hB.2 s (hsub hs) y (hsmallB hy)
    have hrm : normSq0S (S.metric s) y 4 (metricRm04At (S.metric s) y) ≤
        (1 / r ^ 2) ^ 2 := by
      have hr4 : 0 < r ^ 4 := by positivity
      have hval : (1 / r ^ 2) ^ 2 = 1 / r ^ 4 := by ring
      rw [hval, le_div_iff₀ hr4]
      change r ^ 4 * normSq0S (S.metric s) y 4 (metricRm04At (S.metric s) y) ≤ 1
        at hlim
      linarith only [hlim]
    have htr := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.rmNormSq_image_le_of_rmNormSq_le (S.metric t) hcomplete p hr C heps.le
      heps10 hepsK le_rfl (hsub hs) (hsrc hyr) hyr hrm
    change (r / 5) ^ 4 * normSq0S ((X.term (f i)).S.metric s) (G y) 4
      (metricRm04At ((X.term (f i)).S.metric s) (G y)) ≤ 1
    have hnn := normSq0S_nonneg ((X.term (f i)).S.metric s) (G y) 4
      (metricRm04At ((X.term (f i)).S.metric s) (G y))
    have hval : (r / 5) ^ 4 * (324 * (1 / r ^ 2) ^ 2) = 324 / 625 := by
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_left htr (by positivity : (0 : ℝ) ≤ (r / 5) ^ 4)
    linarith only [hmul, hval]
  obtain ⟨hkpos, hvol⟩ := hk.2 τ Bi le_rfl hBi
  refine ⟨by positivity, ?_⟩
  have hV : IsOpen (riemannianBallOf (S.metric t) p r) :=
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist (S.metric t) p)
      continuous_const
  have hballsub : riemannianBallOf (S.metric t) p r ⊆
      riemannianClosedBallOf (S.metric t) p r := fun y hy =>
    show riemannianEDistOf (S.metric t) p y ≤ ENNReal.ofReal r from le_of_lt hy
  have hKV : riemannianClosedBallOf (S.metric t) p (r / 4) ⊆
      riemannianBallOf (S.metric t) p r := hsmallB
  have himg := MetricComparisonOn.volume_image_le G C httimes heps.le
    (by linarith only [heps10]) hV hballsub
    (hballsub.trans hsrc) (hcpt _) hKV
  have hsqrt : Real.sqrt ((1 + eps) ^ Module.finrank ℝ ThreeSpace) ≤ 2 := by
    rw [hdim, Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have h1 : 1 + eps ≤ 11 / 10 := by linarith only [heps10]
    have h2 : (1 + eps) ^ 3 ≤ (11 / 10) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [heps]) h1 3
    linarith only [h2]
  have hBvol : B.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M (S.metric t)
      (riemannianBallOf (S.metric t) p r) := rfl
  have hBivol : Bi.volume = riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term (f i)).M
      ((X.term (f i)).S.metric t)
      (riemannianBallOf ((X.term (f i)).S.metric t) (G p) (r / 5)) := rfl
  have hchain : ENNReal.ofReal kappa * ENNReal.ofReal (r / 5) ^ 3 ≤
      ENNReal.ofReal 2 * B.volume := by
    rw [hBvol]
    calc ENNReal.ofReal kappa * ENNReal.ofReal (r / 5) ^ 3 ≤ Bi.volume := by
          simpa only [hdim] using hvol
      _ ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.term (f i)).M ((X.term (f i)).S.metric t)
          ((G : P.M → (X.term (f i)).M) '' riemannianClosedBallOf (S.metric t) p (r / 4)) :=
          hBivol ▸ MeasureTheory.measure_mono hcap
      _ ≤ ENNReal.ofReal (Real.sqrt ((1 + eps) ^ Module.finrank ℝ ThreeSpace)) *
          riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M (S.metric t)
            (riemannianClosedBallOf (S.metric t) p (r / 4)) := himg
      _ ≤ ENNReal.ofReal 2 * riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M (S.metric t)
            (riemannianBallOf (S.metric t) p r) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hsqrt) (MeasureTheory.measure_mono hKV)
  have heq : ENNReal.ofReal kappa * ENNReal.ofReal (r / 5) ^ 3 =
      ENNReal.ofReal 2 * (ENNReal.ofReal (kappa / 250) * ENNReal.ofReal r ^ 3) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul hkpos.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [heq] at hchain
  rw [hdim]
  exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).mp hchain

theorem parabolicallyKappaNoncollapsedBelowScale
    {X : Foundations.FlowSequence.{u}} {P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    {F : Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) P f}
    {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P.M)}
    (hconv : ConvergesOn F S D)
    (hcomplete : ∀ t ∈ D.carrier, RiemannianMetricComplete (S.metric t))
    (hf : StrictMono f) {radii : ℕ → ℝ} (hradii : Tendsto radii atTop atTop) {kappa : ℝ}
    (hseq : ∀ i, Perelman.ParabolicallyKappaNoncollapsedBelowScale (X.term i).S (X.interval i) kappa (radii i))
    {rho : ℝ} (hrho : 0 < rho) :
    Perelman.ParabolicallyKappaNoncollapsedBelowScale S D (kappa / 250) rho := by
  refine ⟨hrho, fun time B _ hB => ?_⟩
  refine hconv.isKappaNoncollapsed_of_isParabolicallyRmControlled
    (hcomplete time time.property) B hB ?_
  filter_upwards [(hradii.comp hf.tendsto_atTop).eventually_ge_atTop (B.radius / 5)]
    with i hi
  exact ⟨div_pos B.radius_pos (by norm_num), fun t' B' hr' hB' =>
    (hseq (f i)).2 t' B' (hr'.trans hi) hB'⟩

end Limit

end DifferentialGeometry.RicciFlow.Compactness.Limits.ConvergesOn

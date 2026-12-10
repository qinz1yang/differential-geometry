module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.VariableIntervals
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.ClosedInterval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianInputRegularWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.SlidingRegularWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.TerminalRegularity
public import DifferentialGeometry.Geometry.Metric.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.SolutionBasic
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

public section

noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Estimates

open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.RicciFlow.Estimates.eventually_pointed_metric_uniformly_equivalent_on_compact_of_curvature_bound
    {X : FlowSequence.{u}} {L : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel} {f : ℕ → ℕ}
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps (X.atTime 0) L f)
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData F)
    (hreference : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    {K : Set L.M} (hK : IsCompact K) {width : ℝ} (hw : 0 < width) {Bcurv : ℝ}
    (hcurv : ∀ᶠ i in atTop,
      Icc (-width) 0 ⊆ (X.interval (f i)).carrier ∧
      Ioo (-width) 0 ⊆ (X.interval (f i)).regular ∧
      ∀ t ∈ Icc (-width) 0, ∀ x ∈ K,
        PointedFlowData.rmNormSq (X.term (f i)) t (F.partialDiffeomorph i x) ≤ Bcurv) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ i in atTop,
      K ⊆ (F.partialDiffeomorph i).source ∧
      ∀ t ∈ Icc (-width) 0, ∀ x ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x,
        B⁻¹ * L.metric.inner x v v ≤
          ((X.term (f i)).S.metric t).inner (F.partialDiffeomorph i x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v) ∧
        ((X.term (f i)).S.metric t).inner (F.partialDiffeomorph i x)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v) ≤
          B * L.metric.inner x v v := by
  let _ : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let A : ℝ := (Module.finrank ℝ ThreeSpace : ℝ) ^ 2 * Real.sqrt Bcurv
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let Bt : ℝ := Real.exp (2 * A * width)
  have hBt : 1 ≤ Bt := Real.one_le_exp (by positivity)
  have hBt0 : 0 ≤ Bt := zero_le_one.trans hBt
  obtain ⟨N, hN⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
    C hreference K hK (1 / 2) (by norm_num)
  refine ⟨2 * Bt, by linarith only [hBt], ?_⟩
  filter_upwards [hcurv, eventually_ge_atTop N] with i hi hiN
  obtain ⟨hcarrier, hregular, hbound⟩ := hi
  obtain ⟨hsource, hinit⟩ := hN i hiN
  refine ⟨hsource, ?_⟩
  let U : Set (X.term (f i)).M := F.partialDiffeomorph i '' K
  have hquad := DifferentialGeometry.Geometry.Metric.Family.twoTensorQuadBound_of_solutions (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (fun _ => (X.term (f i)).S) U (-width) 0 Bcurv
    (fun _ t ht y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact hbound t ht x hx)
  have hEq := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Bounds.metric_uniform_equivalent_on_closed_interval_of_solution
    (X.term (f i)).S (X.term (f i)).isSolution
    (show -width < 0 from neg_lt_zero.mpr hw) hcarrier hregular
    (show (0 : ℝ) ∈ Icc (-width) 0 from ⟨neg_nonpos.mpr hw.le, le_rfl⟩)
    hA (fun t ht y hy v => hquad.2 0 t ht y hy v)
  intro t ht x hx v
  have hfactor : DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor 1 A t 0 ≤ Bt := by
    simp only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricEquivalenceFactor, one_mul, sub_zero]
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨ht.1, ht.2.trans hw.le⟩)
      (mul_nonneg (by norm_num) hA)
  have htime := (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricUniformEquivalentOn_of_le (hEq 0 t ht) hfactor).2
    (F.partialDiffeomorph i x) (Set.mem_image_of_mem _ hx)
    (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
  have hstartAbs :
      |((X.term (f i)).S.metric 0).inner (F.partialDiffeomorph i x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v) - L.metric.inner x v v| ≤
        (1 / 2 : ℝ) * L.metric.inner x v v := hinit x hx v
  have hstart := abs_le.mp hstartAbs
  have hnn : 0 ≤ L.metric.inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg L.metric x v
  constructor
  · calc
      _ = Bt⁻¹ * ((1 - (1 / 2 : ℝ)) * L.metric.inner x v v) := by
        rw [mul_inv_rev]
        ring
      _ ≤ Bt⁻¹ * (((X.term (f i)).S.metric 0).inner (F.partialDiffeomorph i x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hstart.1]) (inv_nonneg.mpr hBt0)
      _ ≤ _ := htime.1
  · calc
      _ ≤ Bt * (((X.term (f i)).S.metric 0).inner (F.partialDiffeomorph i x)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)
          (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (F.partialDiffeomorph i) x v)) := htime.2
      _ ≤ Bt * ((1 + (1 / 2 : ℝ)) * L.metric.inner x v v) :=
        mul_le_mul_of_nonneg_left (by linarith only [hstart.2]) hBt0
      _ ≤ _ := by nlinarith only [mul_nonneg hBt0 hnn]

theorem _root_.DifferentialGeometry.RicciFlow.Estimates.source_curvature_jets_uniform_on_closed_ball
    {X : FlowSequence.{u}} (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ i, P.convergence.metrics.domain i =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData P.maps i)
    {width depthBound : ℝ} (hw : 0 < width) (hwd : width < depthBound)
    (p : P.limit.M) {radius : ℝ} (hradius : 0 ≤ radius) {C₀ : ℝ}
    (hslab : ∀ᶠ i in atTop,
      Icc (-depthBound) 0 ⊆ (X.interval (P.subseq i)).carrier ∧
      Ioo (-depthBound) 0 ⊆ (X.interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-depthBound) 0,
        ∀ x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p (radius + 1),
          PointedFlowData.rmNormSq (X.term (P.subseq i)) t (P.maps.partialDiffeomorph i x) ≤ C₀) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ᶠ i in atTop,
      ∀ m : ℕ, ∀ t ∈ Icc (-width) 0,
      ∀ x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius,
        Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term (P.subseq i)).S
          m t (P.maps.partialDiffeomorph i x)) ≤ C m := by
  let width' := (width + depthBound) / 2
  have hww' : width < width' := by dsimp only [width']; linarith only [hwd]
  have hw'd : width' < depthBound := by dsimp only [width']; linarith only [hwd]
  have hw' : 0 < width' := hw.trans hww'
  let tau := (width' - width) / 2
  have htau : 0 < tau := by dsimp only [tau]; linarith only [hww']
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit P.limit_complete⟩
  let K := riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p (radius + 1)
  have hK : IsCompact K := hcomplete.closedEBall_isCompact p (radius + 1)
  have href : ∀ i, (P.convergence.metrics.domain i).referenceMetric =
      (P.convergence.metrics.domain i).limitMetric := by
    intro i
    rw [hcanonical i]
    rfl
  have hwindow : ∀ᶠ i in atTop,
      Icc (-width') 0 ⊆ (X.interval (P.subseq i)).carrier ∧
      Ioo (-width') 0 ⊆ (X.interval (P.subseq i)).regular ∧
      ∀ t ∈ Icc (-width') 0, ∀ x ∈ K,
        PointedFlowData.rmNormSq (X.term (P.subseq i)) t (P.maps.partialDiffeomorph i x) ≤ C₀ :=
    hslab.mono fun i hi =>
      ⟨(Icc_subset_Icc (by linarith only [hw'd]) le_rfl).trans hi.1,
        (Ioo_subset_Ioo (by linarith only [hw'd]) le_rfl).trans hi.2.1,
        fun t ht x hx => hi.2.2 t ⟨by linarith only [hw'd, ht.1], ht.2⟩ x hx⟩
  obtain ⟨B, hB, heq⟩ :=
    DifferentialGeometry.RicciFlow.Estimates.eventually_pointed_metric_uniformly_equivalent_on_compact_of_curvature_bound
      P.maps P.convergence.metrics href hK hw' hwindow
  have hBp : 0 < B := zero_lt_one.trans_le hB
  let Kc := Real.sqrt (max C₀ 0) + 1
  have hKc : 0 < Kc := by dsimp only [Kc]; positivity
  have hCK : C₀ ≤ Kc ^ 2 := by
    have hs := Real.sq_sqrt (le_max_right C₀ 0)
    have hn := Real.sqrt_nonneg (max C₀ 0)
    dsimp only [Kc]
    nlinarith only [hs, hn, le_max_left C₀ 0]
  let r := 1 / (2 * B)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrB : r < 1 / B := by
    dsimp only [r]
    exact div_lt_div_of_pos_left zero_lt_one hBp (by linarith only [hBp])
  let R := r * Real.sqrt Kc
  have hR : 0 < R := mul_pos hr (Real.sqrt_pos.mpr hKc)
  have hrad : R / Real.sqrt Kc = r := by
    dsimp only [R]
    exact mul_div_cancel_right₀ r (Real.sqrt_pos.mpr hKc).ne'
  let C : ℕ → ℝ := fun m => max 0
    (shiLocalUniformBound (Module.finrank ℝ ThreeSpace) m (Kc * tau) R *
      Kc / Real.sqrt tau ^ m)
  refine ⟨C, fun m => le_max_left _ _, ?_⟩
  filter_upwards [heq, hwindow] with i hi hwindowi
  obtain ⟨hcarrier, hregular, hcurv⟩ := hwindowi
  have hsource : K ⊆ (P.maps.partialDiffeomorph i).source := hi.1
  have hsub (x : P.limit.M)
      (hx : x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius) :
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric x 1 ⊆ K := by
    intro y hy
    calc
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p y ≤
          riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p x +
            riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric x y :=
        riemannianEDistOf_triangle P.limit.metric p x y
      _ ≤ ENNReal.ofReal radius + ENNReal.ofReal 1 := add_le_add hx hy
      _ = ENNReal.ofReal (radius + 1) := (ENNReal.ofReal_add hradius zero_le_one).symm
  have hcpt (s : ℝ) (hs : s ∈ Set.Icc (-width') 0)
      (x : P.limit.M) (hx : x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius) :
      IsCompact (riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
        ((X.term (P.subseq i)).S.metric s) (P.maps.map i x) r) ∧
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) ((X.term (P.subseq i)).S.metric s)
        (P.maps.map i x) r ⊆ (P.maps.partialDiffeomorph i) '' K := by
    have hball := hcomplete.closedEBall_isCompact x 1
    have hsmall := hsub x hx
    have himage : IsCompact ((P.maps.partialDiffeomorph i) ''
        riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric x 1) :=
      hball.image_of_continuousOn
        ((P.maps.partialDiffeomorph i).contMDiffOn_toFun.continuousOn.mono (hsmall.trans hsource))
    have hcap := Geometry.Metric.Comparison.closedBall_subset_image_of_metric_lower P.limit.metric
      ((X.term (P.subseq i)).S.metric s) (P.maps.partialDiffeomorph i) x
      zero_lt_one hBp hrB hball (hsmall.trans hsource) (fun y hy v => by
        have hh := (hi.2 s hs y (hsmall hy) v).1
        have hmul := mul_le_mul_of_nonneg_left hh hBp.le
        rw [← mul_assoc, mul_inv_cancel₀ hBp.ne', one_mul] at hmul
        have hnn : 0 ≤ ((X.term (P.subseq i)).S.metric s).inner
            (P.maps.map i y) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.map i) y v)
            (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.map i) y v) := by
          let g := (X.term (P.subseq i)).S.metric s
          let z : (X.term (P.subseq i)).M := P.maps.map i y
          let w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z := mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (P.maps.map i) y v
          change 0 ≤ g.inner z w w
          by_cases hw : w = 0
          · rw [hw]
            simp only [map_zero, le_refl]
          · exact (g.pos z w hw).le
        exact hmul.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hB] : B ≤ B ^ 2) hnn))
    refine ⟨himage.of_isClosed_subset ?_ hcap, hcap.trans (Set.image_mono hsmall)⟩
    exact isClosed_le
      (continuous_riemannianEDist ((X.term (P.subseq i)).S.metric s) (P.maps.map i x))
      continuous_const
  have hbound (m : ℕ) (t : ℝ) (ht : t ∈ Set.Ico (-width) 0)
      (x : P.limit.M) (hx : x ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.limit.metric p radius) :
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X.term (P.subseq i)).S
        m t (P.maps.map i x)) ≤ C m := by
    have hstart : t - tau ∈ Set.Icc (-width') 0 := by
      dsimp only [tau]
      constructor <;> linarith only [ht.1, ht.2, hww']
    have hshi := Shi.shi_bound_on_sliding_regular_window
      (X.term (P.subseq i)).S (X.term (P.subseq i)).isSolution
      (show -width' < 0 from neg_lt_zero.mpr hw') htau hKc hR
      hcarrier
      hregular
      (show t ∈ Set.Ioo (-width' + tau) 0 from
        ⟨by dsimp only [tau]; linarith only [ht.1, hww'], ht.2⟩) (P.maps.map i x)
      (by simpa only [hrad, riemannianClosedBallOf] using (hcpt _ hstart x hx).1)
      (by
        intro s hs y hy
        have hy' : y ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
            ((X.term (P.subseq i)).S.metric (t - tau)) (P.maps.map i x) r := by
          simpa only [hrad, riemannianClosedBallOf, Set.mem_ofPred_eq] using hy
        obtain ⟨y, hyK, rfl⟩ := (hcpt _ hstart x hx).2 hy'
        have hh := (hcurv s ⟨hstart.1.trans hs.1, hs.2.trans ht.2.le⟩ y hyK).trans hCK
        simpa only [nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero,
          PointedFlowData.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04] using hh)
      m (P.maps.map i x) (by erw [riemannianEDistOf_self]; exact bot_le)
    exact hshi.trans (le_max_right _ _)
  intro m t ht x hx
  by_cases ht0 : t = 0
  · subst t
    have hc := solution_nablaKRm04NormSqIntrinsic_continuousWithinAt_terminal
      (X.term (P.subseq i)).S (X.term (P.subseq i)).isSolution
      (show -width' < 0 from neg_lt_zero.mpr hw') hcarrier
      hregular m (P.maps.map i x)
    apply le_of_tendsto ((hc.mono Set.Iio_subset_Iic_self).sqrt)
    filter_upwards [Ioo_mem_nhdsLT (show -width < (0 : ℝ) from neg_lt_zero.mpr hw)] with s hs
    exact hbound m s ⟨hs.1.le, hs.2⟩ x hx
  · exact hbound m t ⟨ht.1, lt_of_le_of_ne ht.2 ht0⟩ x hx

end DifferentialGeometry.RicciFlow.Estimates

end

import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Monotonicity
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.Average.Weights.Convergence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.AtomWeights.Convergence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Transition.Pairwise
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Orthogonality
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.ChartTensor0SCovariantDerivativeAgreement
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SSlotShift
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.Tensor0SIntrinsicChartCurryFactor
import DifferentialGeometry.Geometry.Connection.Coordinates.CovariantDerivativeLinear
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.ParsevalFrameField
import DifferentialGeometry.Geometry.Connection.TensorNabla.Curvature.TensorRS
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Weitzenbock
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.ParsevalTrace
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivativeBounds
import DifferentialGeometry.Topology.Equicontinuity

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Filter Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.Exponential

universe u uE uH

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}

noncomputable local instance sourceCoverModelModelDualNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance sourceCoverModelModelDualNormedSpace :
    NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

noncomputable local instance sourceCoverModelModelBilinearNormedAddCommGroup :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance sourceCoverModelModelBilinearNormedSpace :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

theorem liveMetric0_close
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    {psi : Nat → Nat}
    {gInf : E → (LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))}
    (hconv : MapCInfConvergenceOnCompacts Set.univ
      (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
      gInf) :
    ∀ᶠ k in atTop, ∀ alpha : LiveSlot L inp.pack r, ∀ v : E,
      |normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v v -
        gInf 0 alpha v v| ≤ (1 / 10 : Real) * ‖v‖ ^ 2 := by
  have htend := tendsto_of_cInf hconv (Set.mem_univ (0 : E))
  have hcoord : ∀ alpha : LiveSlot L inp.pack r,
      Tendsto
        (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        atTop (𝓝 (gInf 0 alpha)) :=
    tendsto_pi_nhds.mp htend
  have hall : ∀ᶠ k in atTop, ∀ alpha : LiveSlot L inp.pack r,
      dist
        (normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        (gInf 0 alpha) < (1 / 10 : Real) :=
    Filter.eventually_all.mpr fun alpha =>
      (hcoord alpha).eventually <|
        Metric.ball_mem_nhds (gInf 0 alpha) (by norm_num : (0 : Real) < 1 / 10)
  filter_upwards [hall] with k hk
  intro alpha v
  have halpha :
      ‖normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
        gInf 0 alpha‖ ≤ (1 / 10 : Real) := by
    have hdist := (hk alpha).le
    let inst : SeminormedAddCommGroup (E →L[Real] E →L[Real] Real) :=
      inferInstance
    have hnorm_eq (B : E →L[Real] E →L[Real] Real) :
        @norm (E →L[Real] E →L[Real] Real) inst.toNorm B = ‖B‖ := by
      rfl
    rw [@dist_eq_norm _ inst, hnorm_eq] at hdist
    exact hdist
  rw [show normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
      (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v v -
        gInf 0 alpha v v =
      (normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
          gInf 0 alpha) v v by
    simp only [sub_apply]]
  rw [← Real.norm_eq_abs]
  calc
    ‖(normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
        gInf 0 alpha) v v‖ ≤
        ‖normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
            (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 -
          gInf 0 alpha‖ * ‖v‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm₂ _ v v
    _ ≤ (1 / 10 : Real) * ‖v‖ * ‖v‖ := by gcongr
    _ = (1 / 10 : Real) * ‖v‖ ^ 2 := by ring

theorem liveMetric0_symm
    (inp : MetricCompactnessAssumptions (I := I) X)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real)
    {psi : Nat → Nat}
    {gInf : E → (LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))}
    (hconv : MapCInfConvergenceOnCompacts Set.univ
      (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
      gInf) :
    ∀ alpha : LiveSlot L inp.pack r, ∀ v w : E,
      gInf 0 alpha v w = gInf 0 alpha w v := by
  intro alpha v w
  have htendAll := tendsto_of_cInf hconv (Set.mem_univ (0 : E))
  have htend := (tendsto_pi_nhds.mp htendAll) alpha
  have heval (a b : E) : Continuous
      (fun B : E →L[Real] E →L[Real] Real => B a b) := by
    fun_prop
  have hvw := (heval v w).tendsto (gInf 0 alpha) |>.comp htend
  have hwv := (heval w v).tendsto (gInf 0 alpha) |>.comp htend
  have hstage :
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v w) =
      fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 w v := by
    funext k
    let Y := X.obj (L.φ (psi k))
    let : TopologicalSpace Y.M := Y.topology
    let : ChartedSpace H Y.M := Y.charted
    let : IsManifold I ∞ Y.M := Y.smooth
    let : T2Space Y.M := Y.t2
    let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    rw [normal_coord_metric_apply (I := I), normal_coord_metric_apply (I := I)]
    exact Y.metric.symm _ _ _
  have hvw' : Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v w)
      Filter.atTop (nhds (gInf 0 alpha v w)) := by
    change Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 v w)
      Filter.atTop (nhds (gInf 0 alpha v w)) at hvw
    exact hvw
  have hwv' : Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 w v)
      Filter.atTop (nhds (gInf 0 alpha w v)) := by
    change Filter.Tendsto
      (fun k => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
        (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0 w v)
      Filter.atTop (nhds (gInf 0 alpha w v)) at hwv
    exact hwv
  rw [hstage] at hvw'
  exact tendsto_nhds_unique hvw' hwv'

private theorem norm_lt_of_quadratic_bound
    (n q l : Real) (hn : 0 ≤ n) (hl : 0 < l)
    (hlower : (1 / 2 : Real) * n ^ 2 ≤ q)
    (hupper : q < ((5 / 2 : Real) * l) ^ 2) : n < 8 * l := by
  apply (sq_lt_sq₀ hn (mul_nonneg (by norm_num) hl.le)).mp
  linarith only [hlower, hupper, sq_nonneg l]

private theorem metric_lt_of_quadratic_error
    (n q m l : Real)
    (hlower : (1 / 2 : Real) * n ^ 2 ≤ q)
    (hupper : q < ((5 / 2 : Real) * l) ^ 2)
    (herror : m - q ≤ (1 / 10 : Real) * n ^ 2) :
    m < (3 * l) ^ 2 := by
  linarith only [hlower, hupper, herror, sq_nonneg l]

private theorem quadratic_sublevel_of_metric_error
    (n m q d l : Real)
    (hlower : (1 / 2 : Real) * n ≤ m)
    (herror : -((1 / 10 : Real) * n) ≤ m - q)
    (hmetric : m = d ^ 2)
    (hdist : d ^ 2 < ((9 / 4 : Real) * l) ^ 2) :
    q ≤ (243 / 40 : Real) * l ^ 2 := by
  rw [hmetric] at hlower herror
  have hq : q ≤ (6 / 5 : Real) * d ^ 2 := by
    linarith only [hlower, herror]
  have hscale : (6 / 5 : Real) * d ^ 2 < (243 / 40 : Real) * l ^ 2 := by
    linarith only [hdist]
  exact (hq.trans_lt hscale).le

omit [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E] in
private theorem convex_bilinear_sublevel
    (B : E →L[Real] E →L[Real] Real)
    (hsymm : ∀ v w, B v w = B w v)
    (hnonneg : ∀ v, 0 ≤ B v v) (t : Real) :
    Convex Real {v : E | B v v ≤ t} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  change B x x ≤ t at hx
  change B y y ≤ t at hy
  change B (a • x + b • y) (a • x + b • y) ≤ t
  calc
    B (a • x + b • y) (a • x + b • y) =
        a * B x x + b * B y y - a * b * B (x - y) (x - y) := by
      simp only [map_add, map_smul, map_sub, add_apply, sub_apply,
        smul_apply, smul_eq_mul]
      rw [hsymm y x]
      have hb_eq : b = 1 - a := by linarith only [hab]
      rw [hb_eq]
      ring
    _ ≤ a * B x x + b * B y y :=
      sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (hnonneg (x - y)))
    _ ≤ a * t + b * t :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = t := by rw [← add_mul, hab, one_mul]

theorem MetricCompactnessAssumptions.exists_live_cores
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi)
        (gInf : E →
          LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))
        (U C0 C1 : LiveSlot L inp.pack r → Set E),
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
      MapCInfConvergenceOnCompacts Set.univ
        (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        gInf ∧
      (∀ alpha, IsOpen (U alpha)) ∧
      (∀ alpha, U alpha ⊆
        Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      (∀ alpha, IsCompact (C0 alpha)) ∧
      (∀ alpha, IsCompact (C1 alpha)) ∧
      (∀ alpha, C0 alpha ⊆ interior (C1 alpha)) ∧
      (∀ alpha, C1 alpha ⊆ U alpha) ∧
      (∀ alpha, Convex Real (C0 alpha)) ∧
      (∀ alpha, (0 : E) ∈ C0 alpha) ∧
      ∃ eta : LiveSlot L inp.pack r → Real,
      (∀ alpha, 0 < eta alpha) ∧
      ∀ᶠ k in atTop,
        let Y := X.obj (L.φ (psi k))
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space Y.M := Y.t2
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (L.φ (psi k))).ms
        (∀ alpha : LiveSlot L inp.pack r,
          U alpha ⊆ Metric.ball 0
              (inp.normalBounds.radius (L.φ (psi k))
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          U alpha ⊆ Metric.ball 0
              (expMapC2Radius (I := I) (X.obj (L.φ (psi k))).metric
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
            (U alpha)
            (L.hatBall inp.decay inp.D P inp.pack r (psi k) alpha.1 ∩
              ⋃ gamma : Fin (inp.pack.A r),
                L.innerBall inp.decay inp.D P inp.pack r (psi k) gamma)) ∧
        L.hatSourceBall inp.decay P r (psi k) ⊆
          ⋃ alpha : LiveSlot L inp.pack r,
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z) ''
                interior (C0 alpha) ∧
        ∀ y ∈ L.hatSourceBall inp.decay P r (psi k),
          ∃ (alpha : LiveSlot L inp.pack r) (z : E),
            expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z = y ∧
              Metric.closedBall z (eta alpha) ⊆ interior (C0 alpha) := by
  classical
  obtain ⟨psi, gInf, hpsi, hginf, hconv⟩ :=
    existsLiveMetric0 (I := I) inp.normalBounds P L inp.pack r
  let U : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v < ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2}
  let C0 : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2}
  let C1 : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v ≤
      (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2}
  let Cdeep : LiveSlot L inp.pack r → Set E := fun alpha =>
    {v | gInf 0 alpha v v ≤
      (243 / 40 : Real) * L.lamInf (alpha.1 : Nat) ^ 2}
  have hequiv := liveMetric0_equiv (I := I) inp.normalBounds P L inp.pack r hconv
  have hsymm := liveMetric0_symm (I := I) inp P L r hconv
  have hclose := liveMetric0_close (I := I) inp P L r hconv
  have hscaled := hpsi.tendsto_atTop.eventually
    (L.scaled_cover inp.decay inp.divisor_pos P inp.realizes inp.pack r (9 / 4 : Real) (by norm_num))
  have halive : ∀ᶠ k in atTop, ∀ gamma ∈ Finset.range (inp.pack.A r),
      (seqCenter inp.decay inp.D P (L.φ (psi k)) gamma).isSome = L.alive gamma :=
    hpsi.tendsto_atTop.eventually <|
      (Filter.eventually_all_finset _).mpr fun gamma _ => L.alive_eventually gamma
  obtain ⟨hgp, hrad⟩ := inp.exponential_scale_tails h8 hradRatio P L r
  have hgpPsi := hpsi.tendsto_atTop.eventually hgp
  have hradPsi := hpsi.tendsto_atTop.eventually hrad
  have hmetric := inp.normalRadius.metric_scale_tail inp.divisor_pos
    (exponential_ball_radius_factor_pos inp.decay inp.D) hradRatio
    P inp.realizes L inp.pack r
  have hmetricPsi := hpsi.tendsto_atTop.eventually hmetric
  have hcenters : ∀ᶠ k in atTop, ∀ alpha : LiveSlot L inp.pack r,
      seqCenter inp.decay inp.D P (L.φ (psi k)) (alpha.1 : Nat) =
        some (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) :=
    Filter.eventually_all.mpr fun alpha =>
      hpsi.tendsto_atTop.eventually
        (seqCenterD_live inp.decay P L (alpha.1 : Nat) alpha.2)
  have hfactor : (8 : Real) ≤ exponentialBallRadiusFactor inp.decay inp.D := by
    have hExp : (1 : Real) ≤
        Real.exp (inp.decay.C * (20 * inp.decay.lambda inp.D 0)) := by
      rw [show (1 : Real) = Real.exp 0 from Real.exp_zero.symm]
      exact Real.exp_le_exp.mpr
        (mul_nonneg inp.decay.C_nonneg
          (mul_nonneg (by norm_num) (inp.decay.lambda_pos inp.divisor_pos 0).le))
    rw [exponentialBallRadiusFactor]
    linarith only [hExp]
  have hopen : ∀ alpha, IsOpen (U alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    exact isOpen_lt hquad continuous_const
  have hU8 : ∀ alpha, U alpha ⊆
      Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat)) := by
    intro alpha v hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have hlower := (hequiv alpha v).1
    have hvlt : gInf 0 alpha v v <
        ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2 := hv
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_lt_of_quadratic_bound ‖v‖ (gInf 0 alpha v v)
      (L.lamInf (alpha.1 : Nat)) (norm_nonneg v) hlambda hlower hvlt
  have hC01 : ∀ alpha, C0 alpha ⊆ interior (C1 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hopen1 : IsOpen {v : E | gInf 0 alpha v v <
        (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} :=
      isOpen_lt hquad continuous_const
    have hstrictSub : {v : E | gInf 0 alpha v v <
        (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} ⊆ C1 alpha := by
      intro v hv
      change gInf 0 alpha v v <
        (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
      exact hv.le
    intro v hv
    apply (interior_maximal hstrictSub hopen1)
    change gInf 0 alpha v v <
      (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2
    change gInf 0 alpha v v ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    linarith only [hv, sq_pos_of_pos hlambda]
  have hC1U : ∀ alpha, C1 alpha ⊆ U alpha := by
    intro alpha v hv
    change gInf 0 alpha v v <
      ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2
    change gInf 0 alpha v v ≤
      (99 / 16 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    linarith only [hv, sq_pos_of_pos hlambda]
  have hC0compact : ∀ alpha, IsCompact (C0 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hclosed : IsClosed (C0 alpha) := by
      exact isClosed_le hquad continuous_const
    have hbounded : Bornology.IsBounded (C0 alpha) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨8 * L.lamInf (alpha.1 : Nat), fun v hv => ?_⟩
      have hvU : v ∈ U alpha :=
        hC1U alpha (interior_subset (hC01 alpha hv))
      have hvlt : ‖v‖ < 8 * L.lamInf (alpha.1 : Nat) := by
        simpa only [Metric.mem_ball, dist_zero_right] using hU8 alpha hvU
      exact hvlt.le
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hC1compact : ∀ alpha, IsCompact (C1 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hclosed : IsClosed (C1 alpha) := by
      exact isClosed_le hquad continuous_const
    have hbounded : Bornology.IsBounded (C1 alpha) := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨8 * L.lamInf (alpha.1 : Nat), fun v hv => ?_⟩
      have hvlt : ‖v‖ < 8 * L.lamInf (alpha.1 : Nat) := by
        simpa only [Metric.mem_ball, dist_zero_right] using
          hU8 alpha (hC1U alpha hv)
      exact hvlt.le
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded
  have hC0convex : ∀ alpha, Convex Real (C0 alpha) := by
    intro alpha
    exact convex_bilinear_sublevel (gInf 0 alpha) (hsymm alpha)
      (fun v => (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans
        (hequiv alpha v).1) _
  have hC0zero : ∀ alpha, (0 : E) ∈ C0 alpha := by
    intro alpha
    change gInf 0 alpha 0 0 ≤
      (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2
    simp only [map_zero]
    positivity
  have hdeepC0 : ∀ alpha, Cdeep alpha ⊆ interior (C0 alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hopen0 : IsOpen {v : E | gInf 0 alpha v v <
        (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} :=
      isOpen_lt hquad continuous_const
    have hstrictSub : {v : E | gInf 0 alpha v v <
        (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2} ⊆ C0 alpha := by
      intro v hv
      change gInf 0 alpha v v <
        (49 / 8 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
      exact hv.le
    intro v hv
    apply interior_maximal hstrictSub hopen0
    change gInf 0 alpha v v ≤
      (243 / 40 : Real) * L.lamInf (alpha.1 : Nat) ^ 2 at hv
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    exact hv.trans_lt <| mul_lt_mul_of_pos_right (by norm_num)
      (sq_pos_of_pos hlambda)
  have hdeepCompact : ∀ alpha, IsCompact (Cdeep alpha) := by
    intro alpha
    have hquad : Continuous (fun v : E => gInf 0 alpha v v) :=
      (gInf 0 alpha).continuous.clm_apply continuous_id
    have hclosed : IsClosed (Cdeep alpha) := isClosed_le hquad continuous_const
    exact (hC0compact alpha).of_isClosed_subset hclosed
      ((hdeepC0 alpha).trans interior_subset)
  choose eta heta_pos heta_sub using fun alpha =>
    (hdeepCompact alpha).exists_cthickening_subset_open
      isOpen_interior (hdeepC0 alpha)
  refine ⟨psi, hpsi, gInf, U, C0, C1, hginf, hconv, hopen, hU8,
    hC0compact, hC1compact, hC01, hC1U, hC0convex, hC0zero,
    eta, heta_pos, ?_⟩
  filter_upwards [hclose, hscaled, halive, hgpPsi, hradPsi, hmetricPsi, hcenters]
    with k hclosek hscaledk halivek hgpk hradk hmetrick hcentersk
  let Y := X.obj (L.φ (psi k))
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := (P (L.φ (psi k))).ms
  constructor
  · intro alpha
    have hcenterk : seqCenter inp.decay inp.D P (L.φ (psi k)) (alpha.1 : Nat) =
        some (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) :=
      hcentersk alpha
    have hUfac : U alpha ⊆
        Metric.ball 0
          (exponentialBallRadiusFactor inp.decay inp.D * L.lamInf (alpha.1 : Nat)) :=
      (hU8 alpha).trans <| _root_.Metric.ball_subset_ball <|
        mul_le_mul_of_nonneg_right hfactor
          (inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))).le
    refine ⟨hUfac.trans (_root_.Metric.ball_subset_ball
      (hmetrick alpha.1 _ hcenterk)),
      hUfac.trans (_root_.Metric.ball_subset_ball (hradk alpha.1 _ hcenterk).2), ?_⟩
    intro v hv
    let c : Y.M := seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)
    have hlambda : 0 < L.lamInf (alpha.1 : Nat) :=
      inp.decay.lambda_pos inp.divisor_pos (L.rInf (alpha.1 : Nat))
    have hlower := (hequiv alpha v).1
    have hvlt : gInf 0 alpha v v <
        ((5 / 2 : Real) * L.lamInf (alpha.1 : Nat)) ^ 2 := hv
    have herr := hclosek alpha v
    have hstage : normalCoordMetric (I := I) Y c 0 v v <
        (3 * L.lamInf (alpha.1 : Nat)) ^ 2 := by
      rw [abs_le] at herr
      exact metric_lt_of_quadratic_error ‖v‖ (gInf 0 alpha v v)
        (normalCoordMetric (I := I) Y c 0 v v) (L.lamInf (alpha.1 : Nat))
        hlower hvlt herr.2
    rw [normal_coord_metric_zero] at hstage
    have hzero : (0 : E) ∈ Metric.ball 0
        (inp.normalBounds.radius (L.φ (psi k)) c) := by
      rw [Metric.mem_ball, dist_self]
      exact inp.normalBounds.radius_pos (L.φ (psi k)) c
    have hstageLower :=
      (inp.normalBounds.metric_equiv (L.φ (psi k)) c 0 hzero v).1
    rw [normal_coord_metric_zero (I := I) Y c] at hstageLower
    have hstageNonneg : 0 ≤ Y.metric.inner c v v :=
      (mul_nonneg (by norm_num) (sq_nonneg ‖v‖)).trans hstageLower
    have hsqrt : Real.sqrt (Y.metric.inner c v v) <
        3 * L.lamInf (alpha.1 : Nat) := by
      have hs := Real.sqrt_lt_sqrt hstageNonneg hstage
      rw [Real.sqrt_sq (mul_nonneg (by norm_num) hlambda.le)] at hs
      exact hs
    have hsmall : Real.sqrt (Y.metric.inner c v v) <
        metricCoerciveExpRadius (I := I) Y.metric c :=
      hsqrt.trans <| (by
        linarith only [hgpk alpha.1 c hcenterk, hlambda])
    have hvnorm : ‖v‖ <
        expMapC2Radius (I := I) Y.metric c :=
      norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) Y.metric c hsmall
    have hvsrc : v ∈ (expMapDiffeo (I := I) Y.metric c).source :=
      mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric c hvnorm
    have hdist := properExpDist (I := I) Y (P (L.φ (psi k))) c hsmall
    have hexp : expMapDiffeo (I := I) Y.metric c v =
        expMap (I := I) Y.metric c (show TangentSpace I c from v) :=
      expMapDiffeo_apply_eq (I := I) Y.metric c hvsrc
    have hinner : expMapDiffeo (I := I) Y.metric c v ∈
        L.innerBall inp.decay inp.D P inp.pack r (psi k) alpha.1 := by
      simp only [NetLimitData.innerBall, hcenterk]
      change dist (expMapDiffeo (I := I) Y.metric c v) c <
        3 * L.lamInf (alpha.1 : Nat)
      rw [hexp, dist_comm, hdist]
      exact hsqrt
    exact ⟨L.innerBall_subset_hat inp.decay inp.divisor_pos P inp.pack r (psi k) alpha.1 hinner,
      mem_iUnion.mpr ⟨alpha.1, hinner⟩⟩
  · have hselect : ∀ y ∈ L.hatSourceBall inp.decay P r (psi k),
        ∃ (alpha : LiveSlot L inp.pack r) (v : E),
          v ∈ Cdeep alpha ∧
            expMapDiffeo (I := I) Y.metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) v = y := by
      intro y hy
      have hydist : dist y Y.basepoint ≤ r := by
        simpa only [NetLimitData.hatSourceBall, Metric.mem_closedBall] using hy
      obtain ⟨gamma, hgamma, c, hcenter, hyc⟩ := hscaledk y hydist
      have haliveGamma : L.alive gamma = true := by
        have hsome : (seqCenter inp.decay inp.D P (L.φ (psi k)) gamma).isSome = true := by
          simp only [hcenter, Option.isSome_some]
        exact (halivek gamma (Finset.mem_range.mpr hgamma)).symm.trans hsome
      let alpha : LiveSlot L inp.pack r := ⟨⟨gamma, hgamma⟩, haliveGamma⟩
      have hcD : seqCenterD inp.decay P L (psi k) gamma = c := by
        have := seqCenterD_some inp.decay P L (psi k) gamma
          (by simp only [hcenter, Option.isSome_some])
        rw [hcenter] at this
        exact Option.some.inj this.symm
      have hgpC := hgpk ⟨gamma, hgamma⟩ c hcenter
      have hlambda : 0 < L.lamInf gamma :=
        inp.decay.lambda_pos inp.divisor_pos (L.rInf gamma)
      have hyball : y ∈ Metric.ball c (4 * L.lamInf gamma) := by
        rw [Metric.mem_ball]
        exact hyc.trans <|
          mul_lt_mul_of_pos_right (by norm_num : (9 / 4 : Real) < 4) hlambda
      obtain ⟨w, hwtgt, _hwdom, hwlen, hyexp⟩ :=
        properBallNormal (I := I) Y (P (L.φ (psi k))) hgpC hyball
      have hwsrc : w ∈ (expMapDiffeo (I := I) Y.metric c).source := by
        simpa only [normalChartAt_target_eq] using hwtgt
      have herr := hclosek alpha w
      rw [hcD, normal_coord_metric_zero (I := I) Y c] at herr
      rw [abs_le] at herr
      have hzero : (0 : E) ∈ Metric.ball 0
          (inp.normalBounds.radius (L.φ (psi k)) c) := by
        rw [Metric.mem_ball, dist_self]
        exact inp.normalBounds.radius_pos (L.φ (psi k)) c
      have hlowerMetric :=
        (inp.normalBounds.metric_equiv (L.φ (psi k)) c 0 hzero w).1
      rw [normal_coord_metric_zero (I := I) Y c] at hlowerMetric
      have hmetricNonneg : 0 ≤ Y.metric.inner c w w :=
        (mul_nonneg (by norm_num) (sq_nonneg ‖w‖)).trans hlowerMetric
      have hmetricSq : Y.metric.inner c w w = dist c y ^ 2 := by
        have hsquare := congrArg (fun t : Real => t ^ 2) hwlen
        change Real.sqrt (Y.metric.inner c w w) ^ 2 = dist c y ^ 2 at hsquare
        rw [Real.sq_sqrt hmetricNonneg] at hsquare
        exact hsquare
      have hdistLt : dist c y < (9 / 4 : Real) * L.lamInf gamma := by
        simpa only [dist_comm] using hyc
      have hdistSq : dist c y ^ 2 <
          ((9 / 4 : Real) * L.lamInf gamma) ^ 2 :=
        (sq_lt_sq₀ dist_nonneg
          (mul_nonneg (by norm_num) hlambda.le)).2 hdistLt
      have hvdeep : w ∈ Cdeep alpha := by
        exact quadratic_sublevel_of_metric_error (‖w‖ ^ 2)
          (Y.metric.inner c w w) (gInf 0 alpha w w) (dist c y) (L.lamInf gamma)
          hlowerMetric herr.1 hmetricSq hdistSq
      refine ⟨alpha, w, hvdeep, ?_⟩
      simp only [alpha]
      rw [hcD]
      rw [expMapDiffeo_apply_eq (I := I) Y.metric c hwsrc]
      exact hyexp.symm
    constructor
    · intro y hy
      obtain ⟨alpha, v, hvdeep, hvexp⟩ := hselect y hy
      exact mem_iUnion.mpr ⟨alpha, ⟨v, hdeepC0 alpha hvdeep, hvexp⟩⟩
    · intro y hy
      obtain ⟨alpha, v, hvdeep, hvexp⟩ := hselect y hy
      refine ⟨alpha, v, hvexp, ?_⟩
      exact (Metric.closedBall_subset_cthickening hvdeep (eta alpha)).trans
        (heta_sub alpha)

theorem MetricCompactnessAssumptions.exists_live_source_cover
    (inp : MetricCompactnessAssumptions (I := I) X)
    (h8 : (8 : Real) < inp.normalRadius.metricCoerciveRatio * inp.D)
    (hradRatio : 2 * exponentialBallRadiusFactor inp.decay inp.D <
      inp.normalRadius.ratio * inp.D)
    (P : ∀ k : Nat, ProperMetricOn (I := I) (X.obj k))
    (L : NetLimitData inp.decay inp.D P) (r : Real) :
    ∃ (psi : Nat → Nat) (_hpsi : StrictMono psi)
        (gInf : E →
          LiveSlot L inp.pack r → (E →L[Real] E →L[Real] Real))
        (U : LiveSlot L inp.pack r → Set E),
      ContDiffOn Real (∞ : WithTop ℕ∞) gInf Set.univ ∧
      MapCInfConvergenceOnCompacts Set.univ
        (fun k _ alpha => normalCoordMetric (I := I) (X.obj (L.φ (psi k)))
          (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) 0)
        gInf ∧
      (∀ alpha, IsOpen (U alpha)) ∧
      (∀ alpha, U alpha ⊆
        Metric.ball 0 (8 * L.lamInf (alpha.1 : Nat))) ∧
      ∀ᶠ k in atTop,
        let Y := X.obj (L.φ (psi k))
        letI : TopologicalSpace Y.M := Y.topology
        letI : ChartedSpace H Y.M := Y.charted
        letI : IsManifold I ∞ Y.M := Y.smooth
        letI : T2Space Y.M := Y.t2
        letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
        letI : MetricSpace Y.M := (P (L.φ (psi k))).ms
        (∀ alpha : LiveSlot L inp.pack r,
          U alpha ⊆ Metric.ball 0
              (inp.normalBounds.radius (L.φ (psi k))
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          U alpha ⊆ Metric.ball 0
              (expMapC2Radius (I := I) (X.obj (L.φ (psi k))).metric
                (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat))) ∧
          Set.MapsTo
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z)
            (U alpha)
            (L.hatBall inp.decay inp.D P inp.pack r (psi k) alpha.1 ∩
              ⋃ gamma : Fin (inp.pack.A r),
                L.innerBall inp.decay inp.D P inp.pack r (psi k) gamma)) ∧
        L.hatSourceBall inp.decay P r (psi k) ⊆
          ⋃ alpha : LiveSlot L inp.pack r,
            (fun z => expMapDiffeo (I := I) (X.obj (L.φ (psi k))).metric
              (seqCenterD inp.decay P L (psi k) (alpha.1 : Nat)) z) '' U alpha := by
  obtain ⟨psi, hpsi, gInf, U, C0, C1, hginf, hconv, hopen, hU8,
      _hC0, _hC1, hC01, hC1U, _hconvex, _hzero,
      _eta, _heta, hcover⟩ :=
    inp.exists_live_cores h8 hradRatio P L r
  refine ⟨psi, hpsi, gInf, U, hginf, hconv, hopen, hU8, ?_⟩
  filter_upwards [hcover] with k hk
  refine ⟨hk.1, ?_⟩
  intro y hy
  obtain ⟨alpha, v, hv, rfl⟩ := mem_iUnion.mp (hk.2.1 hy)
  refine mem_iUnion.mpr ⟨alpha, v, ?_, rfl⟩
  exact hC1U alpha (interior_subset (hC01 alpha (interior_subset hv)))

end CheegerGromovCompactness
end DifferentialGeometry

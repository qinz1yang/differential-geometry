module

public import DifferentialGeometry.Geometry.Metric.Splitting.LineVelocity
public import DifferentialGeometry.Geometry.Geodesic.Convergence.CoarseBorderDirectionTransfer
public import DifferentialGeometry.Geometry.Metric.Approximation.HeightConvergence
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreGraphApplications
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.VerticalDerivativeBridgeApplications
public import DifferentialGeometry.Geometry.Geodesic.Convergence.VerticalDirectionLimit
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Geometry.Collapse.EdgeRowEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.EdgeRowThreshold
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop

open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Function Filter Metric Manifold WithLp
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

private theorem exists_counterexample_family {ι : Sort*} {α : ι → Sort*}
    {P : ∀ i, α i → Prop} (h : ∀ i, ¬ ∀ a, P i a) :
    ∃ a : ∀ i, α i, ∀ i, ¬ P i (a i) := by
  classical
  exact ⟨fun i => Classical.choose (not_forall.mp (h i)),
    fun i => Classical.choose_spec (not_forall.mp (h i))⟩

theorem edgeSourceSlab_core_section_threshold {Δ σ ε μ τ : ℝ} {Λ : ℝ≥0} (hΔ : 1 ≤ Δ)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1 / 10 ^ 10) (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 10 ^ 8) (hμ : 0 < μ)
    (hμ1 : μ ≤ 1 / 10 ^ 8) (hτ : 0 < τ) (hτ1 : τ ≤ 1 / 10 ^ 30)
    (hΛ : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b < b₀ →
      ∀ (M : Type) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ManifoldOrientation (𝓡 3) M 3 → ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < b⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p b⁻¹, Comparison.SectionalBoundedBelowAt g y (-b ^ 2)) →
        ∀ (Y : Type) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) b)
          (Q : M → WithLp 2 (ℝ × ℝ)) (E : Set M) (F f ρ : M → ℝ) (OF Of : Set M),
        (∀ z, (Q z).fst = (α.toFun z).fst) → Q p = 0 →
        (∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
          |dist (Q x) (Q y) - dist x y| ≤ τ * Δ) →
        (∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd) →
        (∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
          ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ) →
        IsClosed E → p ∈ E →
        (∀ a ∈ E ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ) →
        (∀ t : ℝ, |t| ≤ 100 * Δ →
          ∃ a ∈ E ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ) →
        (∀ x, |F x - infDist x E| < μ * Δ) →
        IsOpen OF →
        closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ} ⊆ OF →
        ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F OF →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          ∀ u ∈ ContMDiffRiemannianMetric.finiteMinimizingDirectionsTo g E y,
            Real.sqrt (g.inner y (gradFun g F y + u) (gradFun g F y + u)) < ε) →
        (∀ y ∈ closedBall p (20 * Δ) ∩ {y | 3 / 4 * Δ ≤ infDist y E ∧ infDist y E ≤ 21 / 2 * Δ},
          Real.sqrt (g.inner y (gradFun g (fun z => F z / ρ z) y - gradFun g F y)
            (gradFun g (fun z => F z / ρ z) y - gradFun g F y)) ≤ 100 * Δ * Λ) →
        (∀ x ∈ ball p (20 * Δ), infDist x E < 41 / 4 * Δ →
          ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (edgeRowHeight Δ F ρ) x) →
        LipschitzWith Λ ρ → ρ p = 1 → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ ρ (ball p (100 * Δ)) →
        IsOpen Of → closedBall p (100 * Δ) ⊆ Of → ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ f Of →
        LipschitzWith (Real.toNNReal (1 + σ)) f →
        (∀ x ∈ ball p (100 * Δ), |f x - (α.toFun x).fst| < μ * Δ) →
        (∀ x ∈ ball p (100 * Δ), ∀ x' ∈ ball p (1000 * Δ), 100 * Δ < dist x x' →
          ∀ w : TangentSpace 𝓘(ℝ, E3) x, g.inner x w w = 1 →
          intrinsicGeodesic g hEnorm x w (dist x x') = x' →
          |mvfderiv 𝓘(ℝ, E3) f x w - ((α.toFun x').fst - (α.toFun x).fst) / dist x x'| < σ) →
        ∃ sec : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ) → M, Continuous sec ∧
          ∀ a : Ioo (-(17 / 2 * Δ)) (17 / 2 * Δ),
            f (sec a) = a ∧ F (sec a) / ρ (sec a) < Δ / 100 ∧ dist (sec a) p < 10 * Δ := by
  obtain ⟨b₁, hb₁, -⟩ := edgeSourceSlab_disk_bundle_threshold hΔ hσ hσ1 hε hε1 hμ hμ1 hτ hτ1 hΛ K hK
    hr hv A
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hk : 3 ≤ k := by omega
  refine DifferentialGeometry.Analysis.exists_threshold_of_sequence (c := min (1 / (1000 * Δ)) b₁) (lt_min (by positivity) hb₁)
    fun β hβ0 hβ hβc hneg => ?_
  obtain ⟨M, hn0⟩ := exists_counterexample_family hneg
  clear hneg
  obtain ⟨iMet, hn1⟩ := exists_counterexample_family hn0
  let := iMet
  clear hn0
  obtain ⟨iCh, hn2⟩ := exists_counterexample_family hn1
  let := iCh
  clear hn1
  obtain ⟨iMan, hn3⟩ := exists_counterexample_family hn2
  let := iMan
  clear hn2
  obtain ⟨iSig, hn4⟩ := exists_counterexample_family hn3
  let := iSig
  clear hn3
  obtain ⟨iT2, hn5⟩ := exists_counterexample_family hn4
  let := iT2
  clear hn4
  obtain ⟨iCo, hn6⟩ := exists_counterexample_family hn5
  let := iCo
  clear hn5
  obtain ⟨iCon, hn7⟩ := exists_counterexample_family hn6
  let := iCon
  clear hn6
  obtain ⟨iRB, hn8⟩ := exists_counterexample_family hn7
  let := iRB
  clear hn7
  obtain ⟨iRM, hn9⟩ := exists_counterexample_family hn8
  let := iRM
  clear hn8
  obtain ⟨iCRB, hn10⟩ := exists_counterexample_family hn9
  let := iCRB
  clear hn9
  obtain ⟨g, hn11⟩ := exists_counterexample_family hn10
  clear hn10
  obtain ⟨hEnorm, hn12⟩ := exists_counterexample_family hn11
  clear hn11
  obtain ⟨o, hn13⟩ := exists_counterexample_family hn12
  clear hn12
  obtain ⟨p, hn14⟩ := exists_counterexample_family hn13
  clear hn13
  obtain ⟨hvol, hn15⟩ := exists_counterexample_family hn14
  clear hn14
  obtain ⟨hcurv, hn16⟩ := exists_counterexample_family hn15
  clear hn15
  obtain ⟨hsec, hn17⟩ := exists_counterexample_family hn16
  clear hn16
  obtain ⟨Y, hn18⟩ := exists_counterexample_family hn17
  clear hn17
  obtain ⟨iY, hn19⟩ := exists_counterexample_family hn18
  let := iY
  clear hn18
  obtain ⟨y₀, hn20⟩ := exists_counterexample_family hn19
  clear hn19
  obtain ⟨α, hn21⟩ := exists_counterexample_family hn20
  clear hn20
  obtain ⟨Q, hn22⟩ := exists_counterexample_family hn21
  clear hn21
  obtain ⟨E, hn23⟩ := exists_counterexample_family hn22
  clear hn22
  obtain ⟨F, hn24⟩ := exists_counterexample_family hn23
  clear hn23
  obtain ⟨f, hn25⟩ := exists_counterexample_family hn24
  clear hn24
  obtain ⟨ρ, hn26⟩ := exists_counterexample_family hn25
  clear hn25
  obtain ⟨OF, hn27⟩ := exists_counterexample_family hn26
  clear hn26
  obtain ⟨Of, hn28⟩ := exists_counterexample_family hn27
  clear hn27
  obtain ⟨hQU, hn29⟩ := exists_counterexample_family hn28
  clear hn28
  obtain ⟨hQp, hn30⟩ := exists_counterexample_family hn29
  clear hn29
  obtain ⟨hQdist, hn31⟩ := exists_counterexample_family hn30
  clear hn30
  obtain ⟨hheight, hn32⟩ := exists_counterexample_family hn31
  clear hn31
  obtain ⟨hQcover, hn33⟩ := exists_counterexample_family hn32
  clear hn32
  obtain ⟨hEc, hn34⟩ := exists_counterexample_family hn33
  clear hn33
  obtain ⟨hpE, hn35⟩ := exists_counterexample_family hn34
  clear hn34
  obtain ⟨hborder, hn36⟩ := exists_counterexample_family hn35
  clear hn35
  obtain ⟨hbordercover, hn37⟩ := exists_counterexample_family hn36
  clear hn36
  obtain ⟨hF, hn38⟩ := exists_counterexample_family hn37
  clear hn37
  obtain ⟨hOF, hn39⟩ := exists_counterexample_family hn38
  clear hn38
  obtain ⟨hCO, hn40⟩ := exists_counterexample_family hn39
  clear hn39
  obtain ⟨hFs, hn41⟩ := exists_counterexample_family hn40
  clear hn40
  obtain ⟨hFgrad, hn42⟩ := exists_counterexample_family hn41
  clear hn41
  obtain ⟨hquot, hn43⟩ := exists_counterexample_family hn42
  clear hn42
  obtain ⟨hHs, hn44⟩ := exists_counterexample_family hn43
  clear hn43
  obtain ⟨hρ, hn45⟩ := exists_counterexample_family hn44
  clear hn44
  obtain ⟨hρp, hn46⟩ := exists_counterexample_family hn45
  clear hn45
  obtain ⟨hρs, hn47⟩ := exists_counterexample_family hn46
  clear hn46
  obtain ⟨hOf, hn48⟩ := exists_counterexample_family hn47
  clear hn47
  obtain ⟨hOfb, hn49⟩ := exists_counterexample_family hn48
  clear hn48
  obtain ⟨hfs, hn50⟩ := exists_counterexample_family hn49
  clear hn49
  obtain ⟨hflip, hn51⟩ := exists_counterexample_family hn50
  clear hn50
  obtain ⟨hfval, hn52⟩ := exists_counterexample_family hn51
  clear hn51
  obtain ⟨hftest, hC⟩ := exists_counterexample_family hn52
  clear hn52
  have hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b) :=
    fun n => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (g n) (hEnorm n)
  have hball : ∀ n R, riemannianBallOf (g n) (p n) R = ball (p n) R :=
    fun n R => DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm
      (g n) (hEnorm n) (p n) R
  have hL : Tendsto (fun n => (β n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hβ, Eventually.of_forall hβ0⟩).inv_tendsto_nhdsGT_zero
  have hη : Tendsto (fun n => β n ^ 2) atTop (𝓝 0) := by
    simpa using hβ.pow 2
  obtain ⟨φ, hφ, N, mN, cN, _hMN, G, q, j, oN, _hprop, _hconn, _hRiem, -, hbase, hexh, hconv, hdist,
      hcover, hcov, -, hsecG, W, mW, w, -, -, e, he, hU⟩ :=
    exists_lcons_merge_noncompact_oriented (k + 2) (by omega) hr hv A g hmetric p o
      (Eventually.of_forall fun n => by rw [hball]; exact hvol n)
      (fun R hR => by
        filter_upwards [hL.eventually (eventually_gt_atTop R)] with n hn k' hk' y hy
        rw [hball] at hy
        exact hcurv n R hR hn k' hk' y hy)
      hη hL (Eventually.of_forall fun n y hy => by rw [hball] at hy; exact hsec n y hy) α hβ
  let _ := mN
  let _ := cN
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ := mW
  let G' : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _) :=
    { G with contMDiff := by rw [withTop_natCast_add_one]; exact G.contMDiff }
  have hGnorm : ∀ (x : N) (u : TangentSpace 𝓘(ℝ, E3) x),
      ‖u‖ₑ = ENNReal.ofReal (Real.sqrt (G'.inner x u u)) := by
    intro x u
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hpt : ∀ i, j i q = p (φ i) := fun i => (hbase i).2
  have hpt : ∀ i, j i q = p (φ i) := fun i => (hbase i).2
  have hEv := eventually_edgeSourceSlab_core_section (M := fun i => M (φ i)) (by omega : 2 ≤ k) G'
    hGnorm (fun i => g (φ i)) (fun i => hEnorm (φ i)) (fun i => hmetric (φ i)) q j hexh
    (fun x L hL hLt => (hconv x L hL hLt).mono_order (by omega)) hdist
    (fun a b ha hab => by
      filter_upwards [hcover a b ha hab] with i hi
      rw [hpt i]
      exact hi)
    e he hΔ hσ (hσ1.trans (by norm_num)) (hμ1.trans (by norm_num)) hτ (hτ1.trans (by norm_num))
    (hΛ.trans (by norm_num)) (fun i => Q (φ i)) (fun i => E (φ i))
    (fun i z => ((α (φ i)).toFun z).fst) (fun i => F (φ i)) (fun i => f (φ i))
    (fun i => ρ (φ i)) (fun C hC => hU C hC.isBounded) (fun i => hQU (φ i))
    (fun i => by rw [hpt i]; exact hQp (φ i)) (fun i => by rw [hpt i]; exact hQdist (φ i))
    (fun i => by rw [hpt i]; exact hheight (φ i)) (fun i => by rw [hpt i]; exact hpE (φ i))
    (fun i => by rw [hpt i]; exact hborder (φ i))
    (fun i => by rw [hpt i]; exact hbordercover (φ i)) (fun i => hF (φ i))
    (fun i => hρ (φ i)) (fun i => by rw [hpt i]; exact hρp (φ i)) (fun i => Of (φ i))
    (fun i => hOf (φ i)) (fun i => by rw [hpt i]; exact hOfb (φ i)) (fun i => hfs (φ i))
    (fun i => hflip (φ i)) (fun i => by rw [hpt i]; exact hfval (φ i))
    (fun i => by rw [hpt i]; exact hftest (φ i))
  obtain ⟨i, hi⟩ := hEv.exists
  rw [hpt i] at hi
  exact hC (φ i) hi

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse

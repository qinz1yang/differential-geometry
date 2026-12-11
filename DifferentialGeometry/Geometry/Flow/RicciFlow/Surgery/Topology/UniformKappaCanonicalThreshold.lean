module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingModelCoverage

public section

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem curvatureOperatorLowerBoundAt_mono_three {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    (g : SmoothRiemannianMetric ThreeManifold.CapCore.ThreeSpaceModel M) (x : M)
    (A : algebraicCurvatureTensorSubmodule (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := M) x) {K K' : ℝ}
    (h : curvatureOperatorLowerBoundAt (I := ThreeManifold.CapCore.ThreeSpaceModel) g x A K) (hK : K ≤ K') :
    curvatureOperatorLowerBoundAt (I := ThreeManifold.CapCore.ThreeSpaceModel) g x A K' := by
  have hdim : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt (I := ThreeManifold.CapCore.ThreeSpaceModel) g x hdim
  exact (DimensionThree.curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
      (I := ThreeManifold.CapCore.ThreeSpaceModel) g basis horth).mpr
    (((DimensionThree.curvatureOperatorLowerBoundAt_iff_neg_sectionalMin_le
      (I := ThreeManifold.CapCore.ThreeSpaceModel) g basis horth).mp h).trans hK)

theorem exists_uniform_canonical_threshold_of_parabolically_noncollapsed
    {eps : ℝ} (heps : 0 < eps) (hsmall : eps < 1 / 11) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s), ∃ Q : ℝ, 0 < Q ∧
        ∀ (x : P.Carrier) (t : ℝ), t ∈ Ico a s → Q ≤ G.flow.scalar t x →
          ∃ K : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C C x t, K.capTubeHasNeckChart eps) ∧
      ∀ kappa : ℝ, 0 < kappa → ∀ rho : ℝ, 0 < rho → ∀ Phi : ℝ → ℝ,
        DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
        ∃ Q₀ theta : ℝ, 0 < Q₀ ∧ 0 < theta ∧
          ∀ (P : OrientedThreeStage.{u}) (a s : ℝ) (G : P.IncomingSlab a s)
            (x : P.Carrier) (t : ℝ), t < s → Q₀ ≤ G.flow.scalar t x →
            a ≤ t - theta / G.flow.scalar t x →
            RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Icc (t - theta / G.flow.scalar t x) t) Phi →
            (∀ (τ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).FlowTime)
              (B : RicciFlow.Noncollapsing.FlowMetricBall G.flow τ),
              t - theta / G.flow.scalar t x ≤ τ → (τ : ℝ) ≤ t → B.radius ≤ rho →
                B.IsParabolicallyRmControlled → B.IsKappaNoncollapsed kappa) →
            ∃ K : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C C x t, K.capTubeHasNeckChart eps := by
  obtain ⟨C, delta, hC, hd, hd1, htransfer⟩ :=
    exists_uniform_windowed_bufferedCanonical_with_cap_neck_charts.{u} heps hsmall 1
  refine ⟨C, hC, ?_, ?_⟩
  · intro P a s G
    obtain ⟨kappa, _, hm⟩ := G.exists_uniform_high_curvature_models
    obtain ⟨Q, hQ, hmodel⟩ := hm delta hd hd1
    refine ⟨Q, hQ, ?_⟩
    intro x t ht hR
    have hw := hmodel x t ht hR
    have hreg : Ioo (t - (delta * G.flow.scalar t x)⁻¹) t ⊆
        (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular := by
      obtain ⟨W, _⟩ := hw
      simpa only [Analysis.TimeInterval.RealTimeInterval.closedOpen, interior_Icc, interior_Ico] using
        interior_mono W.window_mem
    obtain ⟨B, hB⟩ := htransfer kappa P.Carrier _ G.flow G.equation delta
      P.orientation x t le_rfl hreg hw
    exact ⟨B.canonicalWitnessMono B.tolerance_lt.le hsmall,
      hB.mono_eps B.tolerance_lt.le hsmall⟩
  intro kappa hkappa rho hrho Phi hPhi
  have hA₀ : 0 < (rho ^ 2)⁻¹ := by positivity
  obtain ⟨kappa', hkappa', hkeq⟩ : ∃ kappa' : ℝ, 0 < kappa' ∧
      modelNoncollapseFactor * kappa' = kappa :=
    ⟨kappa / modelNoncollapseFactor, div_pos hkappa modelNoncollapseFactor_pos,
      mul_div_cancel₀ _ modelNoncollapseFactor_pos.ne'⟩
  obtain ⟨r, hr, -, hmodel⟩ := abstract_model_theorem.{u} (eps := delta) (kappa := kappa')
    (sigma := 1) (Phi := DifferentialGeometry.Analysis.rescalePinchingFunction (rho ^ 2)⁻¹ Phi) hd hd1 hkappa'
    one_pos (hPhi.rescale hA₀)
  refine ⟨(rho ^ 2)⁻¹ * (r ^ 2)⁻¹, (r ^ 2)⁻¹, by positivity, by positivity, ?_⟩
  intro P a s G x t hts hQ hwin hpinch hnc
  have hR : 0 < G.flow.scalar t x := lt_of_lt_of_le (by positivity) hQ
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = r ^ 2 * G.flow.scalar t x := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAdef]; positivity
  have hAinv : A⁻¹ = (r ^ 2)⁻¹ / G.flow.scalar t x := by
    rw [hAdef, mul_inv, div_eq_mul_inv]
  have hA0A : (rho ^ 2)⁻¹ ≤ A := by
    have h1 := mul_le_mul_of_nonneg_left hQ (sq_nonneg r)
    have e : r ^ 2 * ((rho ^ 2)⁻¹ * (r ^ 2)⁻¹) = (rho ^ 2)⁻¹ := by
      field_simp
    rw [hAdef]
    simpa only [e] using h1
  have hAi : 0 < A⁻¹ := inv_pos.mpr hA
  have hwin' : a ≤ t - A⁻¹ := by rw [hAinv]; exact hwin
  have htime : RicciFlow.parabolicTime (t - a - A⁻¹) A 1 + a = t := by
    simp only [RicciFlow.parabolicTime, one_div]
    ring
  let c := ConnectedComponents.mk x
  let U := P.componentOpen c
  let _ : CompactSpace U := P.component_compact c
  let _ : ConnectedSpace U := P.component_connected c
  let xU : U := ⟨x, rfl⟩
  have hτ0 : 0 ≤ t - a - A⁻¹ := by linarith only [hwin']
  have hτle : t - a - A⁻¹ ≤ t - a := sub_le_self _ hAi.le
  let W : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.closed (t - a - A⁻¹) (t - a) hτle
  have hWcar : W.carrier ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (s - a) (sub_pos.mpr G.lt)).carrier := by
    intro v hv
    change v ∈ Icc (t - a - A⁻¹) (t - a) at hv
    change v ∈ Ico 0 (s - a)
    exact ⟨hτ0.trans hv.1, by linarith only [hv.2, hts]⟩
  have hWreg : W.regular ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (s - a) (sub_pos.mpr G.lt)).regular := by
    intro v hv
    change v ∈ Ioo (t - a - A⁻¹) (t - a) at hv
    change v ∈ Ioo 0 (s - a)
    exact ⟨by linarith only [hv.1, hτ0], by linarith only [hv.2, hts]⟩
  let S1 := G.componentTimeShift c
  have hS1 : RicciFlow.IsSolutionOn S1 _ := G.isSolutionOn_componentTimeShift c
  let Sw := S1
  have hSw : RicciFlow.IsSolutionOn Sw W := RicciFlow.isSolutionOn_timeRestrict hS1 hWcar hWreg
  have hτW : t - a - A⁻¹ ∈ W.carrier := ⟨le_rfl, hτle⟩
  let S2 := RicciFlow.parabolicSolution Sw (t - a - A⁻¹) A hA
  have hS2 : RicciFlow.IsSolutionOn S2 (DifferentialGeometry.RicciFlow.parabolicInterval W (t - a - A⁻¹) A hτW) := RicciFlow.parabolicSolution_isSolutionOn Sw hSw _ A hA hτW
  let D3 : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.closed 0 1 zero_le_one
  have h3car : D3.carrier ⊆ (RicciFlow.parabolicInterval W (t - a - A⁻¹) A hτW).carrier := by
    intro v hv
    change v ∈ Icc 0 1 at hv
    change t - a - A⁻¹ + v / A ∈ Icc (t - a - A⁻¹) (t - a)
    have h1 : 0 ≤ v / A := div_nonneg hv.1 hA.le
    have h2 : v / A ≤ A⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left hAi.le hv.2
    constructor
    · linarith only [h1]
    · linarith only [h2]
  have h3reg : D3.regular ⊆ (RicciFlow.parabolicInterval W (t - a - A⁻¹) A hτW).regular := by
    intro v hv
    change v ∈ Ioo 0 1 at hv
    change t - a - A⁻¹ + v / A ∈ Ioo (t - a - A⁻¹) (t - a)
    have h1 : 0 < v / A := div_pos hv.1 hA
    have h2 : v / A < A⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_lt_of_lt_one_left hAi hv.2
    constructor
    · linarith only [h1]
    · linarith only [h2]
  let S3 := S2
  have hS3 : RicciFlow.IsSolutionOn S3 D3 := RicciFlow.isSolutionOn_timeRestrict hS2 h3car h3reg
  have hpinW : RicciFlow.Perelman.PhiAlmostNonnegative Sw W.carrier Phi := by
    intro v hv y
    change v ∈ Icc (t - a - A⁻¹) (t - a) at hv
    have hv' : v + a ∈ Icc (t - (r ^ 2)⁻¹ / G.flow.scalar t x) t := by
      rw [← hAinv]
      exact ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
    have hG := hpinch (v + a) hv' y.val
    change curvatureOperatorLowerBoundAt ((G.flow.metric (v + a)).restrictOpen U) y
      (metricAlgebraicCurvatureTensorAt ((G.flow.metric (v + a)).restrictOpen U) y)
      (Phi (metricScalarAt ((G.flow.metric (v + a)).restrictOpen U) y))
    rw [← DifferentialGeometry.localPullMetric_subtype_val, metricScalarAt_localPull,
      curvatureOperatorLowerBoundAt_localPullMetric_iff]
    exact hG
  have hpin2 := RicciFlow.Perelman.phiAlmostNonnegative_paraSolution (tau := t - a - A⁻¹) Sw hA hpinW
  have hpin3 : RicciFlow.Perelman.PhiAlmostNonnegative S3 D3.carrier
      (DifferentialGeometry.Analysis.rescalePinchingFunction (rho ^ 2)⁻¹ Phi) := by
    intro v hv y
    exact curvatureOperatorLowerBoundAt_mono_three _ _ _ (hpin2 v (h3car hv) y)
      (DifferentialGeometry.Analysis.rescalePinchingFunction_antitone hPhi hA₀ hA0A _)
  have hncAux : RicciFlow.Perelman.ParabolicallyKappaNoncollapsedBelowScale
      ((G.flow.timeShift a)) W kappa rho := by
    refine ⟨hrho, ?_⟩
    intro v B hB hctrl
    have hv : (v : ℝ) ∈ Icc (t - a - A⁻¹) (t - a) := v.2
    have hva : (v : ℝ) + a ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).carrier := by
      change (v : ℝ) + a ∈ Ico a s
      exact ⟨by linarith only [hv.1, hτ0], by linarith only [hv.2, hts]⟩
    have hlo : t - (r ^ 2)⁻¹ / G.flow.scalar t x ≤ (v : ℝ) + a := by
      rw [← hAinv]
      linarith only [hv.1]
    let B' : RicciFlow.Noncollapsing.FlowMetricBall G.flow ⟨(v : ℝ) + a, hva⟩ :=
      ⟨B.center, B.radius, B.radius_pos⟩
    have hctrl' : B'.IsParabolicallyRmControlled := by
      refine ⟨fun q hq => ?_, fun q hq y hy => ?_⟩
      · have hq' : q - a ∈ W.carrier :=
          hctrl.1 ⟨by linarith only [hq.1], by linarith only [hq.2]⟩
        change q - a ∈ Icc (t - a - A⁻¹) (t - a) at hq'
        change q ∈ Ico a s
        exact ⟨by linarith only [hq'.1, hτ0], by linarith only [hq'.2, hts]⟩
      · have h := hctrl.2 (q - a)
          ⟨by linarith only [hq.1], by linarith only [hq.2]⟩ y hy
        change B.radius ^ 4 * RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq G.flow (q - a + a) y ≤ 1 at h
        rwa [sub_add_cancel] at h
    exact hnc ⟨(v : ℝ) + a, hva⟩ B' hlo (by linarith only [hv.2]) hB hctrl'
  have hncW : RicciFlow.Perelman.ParabolicallyKappaNoncollapsedBelowScale Sw W kappa rho :=
    parabolicallyKappaNoncollapsedBelowScale_restrictOpen_of_isClosed hncAux U
      (P.componentOpen_isClosed c)
  have hnc2 := RicciFlow.Perelman.parabolicallyKappaNoncollapsedBelowScale_parabolicSolution Sw
    (t - a - A⁻¹) A hA hτW kappa rho hncW
  have hle : 1 ≤ Real.sqrt A * rho := by
    have h1 : Real.sqrt ((rho ^ 2)⁻¹) = rho⁻¹ := by
      rw [Real.sqrt_inv, Real.sqrt_sq hrho.le]
    have h2 : rho⁻¹ ≤ Real.sqrt A := h1 ▸ Real.sqrt_le_sqrt hA0A
    calc (1 : ℝ) = rho⁻¹ * rho := (inv_mul_cancel₀ hrho.ne').symm
      _ ≤ Real.sqrt A * rho := mul_le_mul_of_nonneg_right h2 hrho.le
  have hnc3 : RicciFlow.Perelman.ParabolicallyKappaNoncollapsedBelowScale S3 D3
      (modelNoncollapseFactor * kappa') 1 := by
    have hres := parabolicallyKappaNoncollapsedBelowScale_timeRestrict (S := S2) (D' := D3) h3car
      hnc2
    rw [hkeq]
    exact ⟨one_pos, fun v B hB => hres.2 v B (le_trans hB hle)⟩
  have hcurv : ∀ a' b' : ℝ, a' ≤ b' → Icc a' b' ⊆ D3.carrier → ∃ K : ℝ,
      ∀ v ∈ Icc a' b', ∀ y, RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq S3 v y ≤ K := by
    intro a' b' _ hsub
    obtain ⟨K, _, hK⟩ := RicciFlow.exists_curvature_bound_on_carrier_interval_of_isSolutionOn
      (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := U) S3 hS3 hsub
    refine ⟨K, fun v hv y => ?_⟩
    have h := hK v hv y
    simpa only [RicciFlow.Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using h
  have hhyp : ClosedModelHypotheses S3 D3 kappa' 1
      (DifferentialGeometry.Analysis.rescalePinchingFunction (rho ^ 2)⁻¹ Phi) :=
    { isSolution := hS3
      complete := fun v _ => RiemannianMetricComplete.of_compact (I := ThreeManifold.CapCore.ThreeSpaceModel) (M := U)
        (S3.metric v)
      curvature := hcurv
      pinching := hpin3
      noncollapse := hnc3 }
  have hthr : r⁻¹ ^ 2 ≤ S3.scalar 1 xU := by
    have h1 : S3.scalar 1 xU =
        A⁻¹ * S1.scalar (RicciFlow.parabolicTime (t - a - A⁻¹) A 1) xU := by
      rw [show S3.scalar = S2.scalar from rfl, RicciFlow.parabolicSolution_scalar]
    have h2 : A⁻¹ * G.flow.scalar t x = r⁻¹ ^ 2 := by
      rw [hAdef]
      field_simp
    rw [h1, G.componentTimeShift_scalar c, htime]
    exact h2.ge
  have hw3 : OrientedWitness S3 D3 (P.componentOrientation c) delta kappa' xU 1 :=
    hmodel U (P.componentOrientation c) 1 le_rfl S3 hhyp xU 1 ⟨le_rfl, le_rfl⟩ hthr
  have hw2 : OrientedWitness S2 (DifferentialGeometry.RicciFlow.parabolicInterval W (t - a - A⁻¹) A hτW) (P.componentOrientation c) delta kappa' xU 1 :=
    orientedWitness_of_timeRestrict h3car hw3
  have hwW : OrientedWitness Sw W (P.componentOrientation c) delta kappa' xU
      (RicciFlow.parabolicTime (t - a - A⁻¹) A 1) :=
    (orientedWitness_paraSolution_iff Sw (P.componentOrientation c) hA hτW 1 xU
      delta kappa').mp hw2
  have hw1 : OrientedWitness S1 _ (P.componentOrientation c) delta kappa' xU
      (RicciFlow.parabolicTime (t - a - A⁻¹) A 1) :=
    orientedWitness_of_timeRestrict hWcar hwW
  have hwG : OrientedWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) P.orientation delta kappa' x
      (RicciFlow.parabolicTime (t - a - A⁻¹) A 1 + a) :=
    hw1.ofComponentTimeShift
  rw [htime] at hwG
  have hreg : Ioo (t - (delta * G.flow.scalar t x)⁻¹) t ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen a s G.lt).regular := by
    obtain ⟨W', _⟩ := hwG
    simpa only [Analysis.TimeInterval.RealTimeInterval.closedOpen, interior_Icc, interior_Ico] using
      interior_mono W'.window_mem
  obtain ⟨B, hB⟩ := htransfer kappa' P.Carrier _ G.flow G.equation delta
    P.orientation x t le_rfl hreg hwG
  exact ⟨B.canonicalWitnessMono B.tolerance_lt.le hsmall,
    hB.mono_eps B.tolerance_lt.le hsmall⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

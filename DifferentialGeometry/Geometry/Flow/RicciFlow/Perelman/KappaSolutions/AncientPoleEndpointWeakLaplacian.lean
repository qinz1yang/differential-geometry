module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedLength.UpperSupportTrace
public import DifferentialGeometry.Geometry.Operator.GradientTouchingSupport
public import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.GradientPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.LocalLaplacianPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Differentiability
public import DifferentialGeometry.Geometry.Operator.Laplacian.ChartLineSupport
public import DifferentialGeometry.Analysis.Parabolic.WeakEquation.MatrixDrift
public import DifferentialGeometry.Geometry.Coordinates.Fields.ScalarDifferentiability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PositiveRankOneCoefficients
public import DifferentialGeometry.Geometry.Curve.Connecting
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientCurvatureBounds

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped BigOperators ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem Iic_subset_parabolicInterval_regular_of_neg
    (hreg : D.regular = Iio 0) {b Q : Real}
    (hb : b < 0) (hQ : 0 < Q) (hbmem : b ∈ D.carrier) :
    Iic (0 : Real) ⊆ (parabolicInterval D b Q hbmem).regular := by
  intro s hs
  change parabolicTime b Q s ∈ D.regular
  rw [hreg]
  exact add_neg_of_neg_of_nonpos hb (div_nonpos_of_nonpos_of_nonneg hs hQ.le)

theorem exists_contMDiffOn_curvatureNormalizedSolution_redLength_upper_support_hess_trace_lt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (hregD : D.regular = Iio 0) (b Q K : Real)
    (hb : b < 0) (hQ : 0 < Q) (hbmem : b ∈ D.carrier)
    (x : M) {Z : TangentSpace I x} {tau : Real}
    (hmin : (Z, tau) ∈ lMinDomain (parabolicSolution S b Q hQ) (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x)
    (hRm : ∀ q ∈ Icc (b - tau / Q) b, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    let Sraw := parabolicSolution S b Q hQ
    let Sres := curvatureNormalizedSolution S b Q hQ
    let y := lExp Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z tau
    ∃ (P : Fin (Module.finrank Real E) →
      ∀ s, TangentSpace I (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z s)) (Omega : Set Real),
      IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
      (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
        (fun s : Real ↦
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z s) (P i s) : TangentBundle I M)) Omega) ∧
      (∀ i, IsLAdapted Sraw 0 (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z) (P i) Omega) ∧
      (∀ i j, (Sres.metric (-tau)).inner y
        (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
      ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
        ∃ phi : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ phi U ∧
          phi y = redLength Sres 0 x y tau ∧
          (∀ y ∈ U, redLength Sres 0 x y tau ≤ phi y) ∧
          gradientFun (I := I) (Sres.metric (-tau)) phi
            y = (2 * Real.sqrt tau)⁻¹ •
              DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z) (Real.sqrt tau) ∧
          (∑ i : Fin (Module.finrank Real E),
            hessFun (I := I) (Sres.metric (-tau)) phi y
              (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) <
            (1 / 2 : Real) * (Sres.metric (-tau)).inner y
              (gradientFun (I := I) (Sres.metric (-tau)) phi y)
              (gradientFun (I := I) (Sres.metric (-tau)) phi y) -
              (1 / 2 : Real) * Sres.scalar (-tau) y +
              ((Module.finrank Real E : Real) -
                redLength Sres 0 x y tau) / (2 * tau) + epsilon := by
  dsimp only
  let Sraw := parabolicSolution S b Q hQ
  have hraw : IsSolutionOn (I := I) Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) :=
    parabolicSolution_isSolutionOn S hS b Q hQ hbmem
  have hreg : Icc (0 - tau) 0 ⊆ (parabolicInterval D b Q hbmem).regular := by
    intro s hs
    exact Iic_subset_parabolicInterval_regular_of_neg hregD hb hQ hbmem hs.2
  have hRmRaw : ∀ s ∈ Icc (0 - tau) 0, ∀ z : M,
      normSq0S (I := I) (Sraw.metric s) z 4 (Sraw.rm04 s z) ≤
        Q⁻¹ ^ 2 * K := by
    intro s hs z
    change normSq0S (I := I)
      ((parabolicSolution S b Q hQ).metric s) z 4
      ((parabolicSolution S b Q hQ).rm04 s z) ≤ _
    rw [parabolicRmNormSq]
    have htime : parabolicTime b Q s ∈ Icc (b - tau / Q) b := by
      constructor
      · have hlo : -(tau / Q) ≤ s / Q := by
          simpa only [zero_sub, neg_div] using
            div_le_div_of_nonneg_right hs.1 hQ.le
        change b - tau / Q ≤ b + s / Q
        linarith
      · exact add_le_of_nonpos_right
          (div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le)
    exact mul_le_mul_of_nonneg_left (hRm _ htime z) (sq_nonneg _)
  have hscalar : (curvatureNormalizedSolution S b Q hQ).scalar = Sraw.scalar := rfl
  have hredLength : redLength (curvatureNormalizedSolution S b Q hQ) =
      redLength Sraw := rfl
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, phi, hphism, hcontact, hupper, hgrad, htrace⟩ :=
    exists_contMDiffOn_redLength_upper_support_hess_trace_lt
      (I := I) Sraw hraw (Q⁻¹ ^ 2 * K) 0 x hmin hreg hRmRaw hepsilon
  refine ⟨P, Omega, hOmega, hsegment, hPsm, hDP, ?_,
    U, hUopen, hyU, phi, hphism, hcontact, hupper, ?_, ?_⟩
  · simpa only [curvatureNormalizedSolution, Sraw, zero_sub]
      using hON
  · simpa only [curvatureNormalizedSolution, Sraw, zero_sub]
      using hgrad
  · rw [hscalar, hredLength]
    simpa only [curvatureNormalizedSolution, Sraw, zero_sub]
      using htrace

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped BigOperators ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_lMinimizingVector_curvatureNormalizedSolution_redLength_upper_support_hess_trace_lt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (hregD : D.regular = Iio 0) (b Q K : Real)
    (hb : b < 0) (hQ : 0 < Q) (hbmem : b ∈ D.carrier)
    (hg : RiemannianMetricComplete (I := I) (S.metric b))
    (x y : M) (tau : Real) (htau : 0 < tau)
    (hRm : ∀ q ∈ Icc (b - tau / Q) b, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (alpha0 : Real → M) (halpha0 : ContMDiff 𝓘(Real, Real) I 1 alpha0)
    (h00 : alpha0 0 = x) (h0t : alpha0 (Real.sqrt tau) = y) :
    let Sraw := parabolicSolution S b Q hQ
    let Sres := curvatureNormalizedSolution S b Q hQ
    ∃ Z : TangentSpace I x,
      (Z, tau) ∈ lMinDomain Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x ∧ lExp Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z tau = y ∧
      ∀ epsilon : Real, 0 < epsilon →
        ∃ (P : Fin (Module.finrank Real E) →
          ∀ s, TangentSpace I (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z s)) (Omega : Set Real),
          IsOpen Omega ∧ Icc (0 : Real) (Real.sqrt tau) ⊆ Omega ∧
          (∀ i, ContMDiffOn 𝓘(Real, Real) I.tangent ∞
            (fun s : Real ↦
              (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
                (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z s) (P i s) : TangentBundle I M)) Omega) ∧
          (∀ i, IsLAdapted Sraw 0 (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z) (P i) Omega) ∧
          (∀ i j, (Sres.metric (-tau)).inner y
            (P i (Real.sqrt tau)) (P j (Real.sqrt tau)) = if i = j then 1 else 0) ∧
          ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
            ∃ phi : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ phi U ∧
              phi y = redLength Sres 0 x y tau ∧
              (∀ y ∈ U, redLength Sres 0 x y tau ≤ phi y) ∧
              gradientFun (I := I) (Sres.metric (-tau)) phi
                y = (2 * Real.sqrt tau)⁻¹ •
                  DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (lRegularizedCurve Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) 0 x Z) (Real.sqrt tau) ∧
              (∑ i : Fin (Module.finrank Real E),
                hessFun (I := I) (Sres.metric (-tau)) phi y
                  (P i (Real.sqrt tau)) (P i (Real.sqrt tau))) <
                (1 / 2 : Real) * (Sres.metric (-tau)).inner y
                  (gradientFun (I := I) (Sres.metric (-tau)) phi y)
                  (gradientFun (I := I) (Sres.metric (-tau)) phi y) -
                  (1 / 2 : Real) * Sres.scalar (-tau) y +
                  ((Module.finrank Real E : Real) -
                    redLength Sres 0 x y tau) / (2 * tau) + epsilon := by
  dsimp only
  let _ : T2Space (TangentBundle I M) := inferInstance
  let Sraw := parabolicSolution S b Q hQ
  have hraw : IsSolutionOn (I := I) Sraw (DifferentialGeometry.RicciFlow.parabolicInterval D b Q hbmem) :=
    parabolicSolution_isSolutionOn S hS b Q hQ hbmem
  have hgRaw : RiemannianMetricComplete (I := I) (Sraw.metric 0) := by
    have hbase : RiemannianMetricComplete (I := I)
        (S.metric (parabolicTime b Q 0)) := by
      simpa only [parabolicTime_zero] using hg
    simpa only [curvatureNormalizedSolution, Sraw] using
      curvatureNormalizedSolution_complete S b Q hQ 0 hbase
  have hreg : Icc (0 - tau) 0 ⊆ (parabolicInterval D b Q hbmem).regular := by
    intro s hs
    exact Iic_subset_parabolicInterval_regular_of_neg hregD hb hQ hbmem hs.2
  have hRmRaw : ∀ s ∈ Icc (0 - tau) 0, ∀ z : M,
      normSq0S (I := I) (Sraw.metric s) z 4 (Sraw.rm04 s z) ≤
        Q⁻¹ ^ 2 * K := by
    intro s hs z
    change normSq0S (I := I)
      ((parabolicSolution S b Q hQ).metric s) z 4
      ((parabolicSolution S b Q hQ).rm04 s z) ≤ _
    rw [parabolicRmNormSq]
    have htime : parabolicTime b Q s ∈ Icc (b - tau / Q) b := by
      constructor
      · have hlo : -(tau / Q) ≤ s / Q := by
          simpa only [zero_sub, neg_div] using
            div_le_div_of_nonneg_right hs.1 hQ.le
        change b - tau / Q ≤ b + s / Q
        linarith
      · exact add_le_of_nonpos_right
          (div_nonpos_of_nonpos_of_nonneg hs.2 hQ.le)
    exact mul_le_mul_of_nonneg_left (hRm _ htime z) (sq_nonneg _)
  obtain ⟨Z, hmin, hExp⟩ := exists_lMinimizingVector_rm (I := I)
    Sraw hraw (Q⁻¹ ^ 2 * K) 0 hgRaw tau htau hreg hRmRaw
      x y alpha0 halpha0 h00 h0t
  refine ⟨Z, hmin, hExp, ?_⟩
  intro epsilon hepsilon
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, phi, hphism, hcontact, hupper, hgrad, htrace⟩ :=
    exists_contMDiffOn_curvatureNormalizedSolution_redLength_upper_support_hess_trace_lt
      (I := I) S hS hregD b Q K hb hQ hbmem x hmin hRm hepsilon
  rw [hExp] at hyU hON hcontact hgrad htrace
  exact ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
    U, hUopen, hyU, phi, hphism, hcontact, hupper, hgrad, htrace⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
  [TopologicalSpace H] {I : ModelWithCorners Real E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_curvatureNormalizedSolution_redLength_upper_support_laplacian_lt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (hregD : D.regular = Iio 0) (b Q K : Real)
    (hb : b < 0) (hQ : 0 < Q) (hbmem : b ∈ D.carrier)
    (hg : RiemannianMetricComplete (I := I) (S.metric b))
    (x y : M) (tau : Real) (htau : 0 < tau)
    (hRm : ∀ q ∈ Icc (b - tau / Q) b, ∀ z : M,
      normSq0S (I := I) (S.metric q) z 4 (S.rm04 q z) ≤ K)
    (alpha0 : Real → M) (halpha0 : ContMDiff 𝓘(Real, Real) I 1 alpha0)
    (h00 : alpha0 0 = x) (h0t : alpha0 (Real.sqrt tau) = y)
    (hdiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun z ↦ redLength (curvatureNormalizedSolution S b Q hQ) 0 x z tau) y)
    {epsilon : Real} (hepsilon : 0 < epsilon) :
    let Sres := curvatureNormalizedSolution S b Q hQ
    ∃ U : Set M, IsOpen U ∧ y ∈ U ∧
      ∃ phi : M → Real, ContMDiffOn I 𝓘(Real, Real) ∞ phi U ∧
        phi y = redLength Sres 0 x y tau ∧
        (∀ z ∈ U, redLength Sres 0 x z tau ≤ phi z) ∧
        gradientFun (I := I) (Sres.metric (-tau)) phi y =
          gradientFun (I := I) (Sres.metric (-tau))
            (fun z ↦ redLength Sres 0 x z tau) y ∧
        laplacian (I := I) (leviCivitaConnection (I := I) (Sres.metric (-tau)))
          (Sres.metric (-tau)) phi y <
          (1 / 2 : Real) * (Sres.metric (-tau)).inner y
            (gradientFun (I := I) (Sres.metric (-tau))
              (fun z ↦ redLength Sres 0 x z tau) y)
            (gradientFun (I := I) (Sres.metric (-tau))
              (fun z ↦ redLength Sres 0 x z tau) y) -
            (1 / 2 : Real) * Sres.scalar (-tau) y +
            ((Module.finrank Real E : Real) - redLength Sres 0 x y tau) / (2 * tau) +
            epsilon := by
  dsimp only
  let Sres := curvatureNormalizedSolution S b Q hQ
  obtain ⟨Z, hmin, hExp, hsupports⟩ :=
    exists_lMinimizingVector_curvatureNormalizedSolution_redLength_upper_support_hess_trace_lt
      (I := I) S hS hregD b Q K hb hQ hbmem hg x y tau htau hRm
      alpha0 halpha0 h00 h0t
  obtain ⟨P, Omega, hOmega, hsegment, hPsm, hDP, hON,
      U, hUopen, hyU, phi, hphism, hphicontact, hupper, hgrad, htrace⟩ :=
    hsupports epsilon hepsilon
  have hphiAt : ContMDiffAt I 𝓘(Real, Real) ∞ phi y :=
    (hphism y hyU).contMDiffAt (hUopen.mem_nhds hyU)
  have hupperEv : ∀ᶠ z in nhds y, redLength Sres 0 x z tau ≤ phi z :=
    Filter.eventually_of_mem (hUopen.mem_nhds hyU) (fun z hz => hupper z hz)
  have hgradEq := gradientFun_eq_of_touching_upper_support
    (I := I) (Sres.metric (-tau)) hdiff
    (hphiAt.mdifferentiableAt (by simp)) hphicontact hupperEv
  refine ⟨U, hUopen, hyU, phi, hphism, hphicontact, hupper, hgradEq.symm, ?_⟩
  rw [laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal
    (I := I) (Sres.metric (-tau)) hUopen hphism hyU
    (fun i ↦ P i (Real.sqrt tau)) hON]
  rw [← hgradEq] at htrace
  exact htrace

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance AncientPoleEndpointWeakLaplacian.PoleEndpointPulledUpperSupport.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointPulledUpperSupport.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointPulledUpperSupport.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointPulledUpperSupport.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointPulledUpperSupport.instT2SpaceM_2 : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private theorem eventually_exists_poleEndpoint_redLength_upper_support_laplacian_lt
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (hb : b < 0) (hg : RiemannianMetricComplete (F.S.metric b))
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ k in atTop, ∀ (p : F.M) (y : P.M), y ∈ K → ∀ s : ℝ, 0 < s →
      ∀ B : ℝ,
      (∀ t ∈ Icc (b - s / (tau (phi k) + b)⁻¹) b, ∀ z : F.M,
        normSq0S (F.S.metric t) z 4 (F.S.rm04 t z) ≤ B) →
      ∀ alpha : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
        alpha 0 = p → alpha (Real.sqrt s) = Phi.map k y →
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun z => redLength ((U).term (phi k)).S 0 p (Phi.map k z) s) y →
      ∀ epsilon : ℝ, 0 < epsilon →
      ∃ V : Set P.M, IsOpen V ∧ y ∈ V ∧
        ∃ f : P.M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V ∧
          f y = redLength ((U).term (phi k)).S 0 p (Phi.map k y) s ∧
          (∀ z ∈ V, redLength ((U).term (phi k)).S 0 p (Phi.map k z) s ≤ f z) ∧
          laplacian (leviCivitaConnection (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)))
            (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)) f y <
              (1 / 2 : ℝ) * normGradSqFun (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s))
                (fun z => redLength ((U).term (phi k)).S 0 p (Phi.map k z) s) y -
              (1 / 2 : ℝ) * ((U).term (phi k)).S.scalar (-s) (Phi.map k y) +
              ((Module.finrank ℝ E : ℝ) -
                redLength ((U).term (phi k)).S 0 p (Phi.map k y) s) / (2 * s) +
              epsilon := by
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  filter_upwards [RicciFlow.Compactness.Fields.eventually_gSeqExt_eq_pullback Phi R bf hsrc K hK,
    Compactness.Fields.eventually_laplacian_gSeqExt_comp_map Phi R bf hsrc hK,
    Compactness.Fields.eventually_normGradSqFun_gSeqExt_eq_on_compact Phi R bf hsrc hK]
    with k hk hlap hgrad
  intro p y hy s hs B hB alpha halpha hstart hend hdiff epsilon hepsilon
  obtain ⟨W, hW, hKW, hWs, _⟩ := hk
  have hys : y ∈ Phi.source k := hWs (hKW hy)
  have hlocal := (Phi.partialDiffeomorph k).isLocalDiffeomorphAt I I ∞ hys
  have htarget : MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun z => redLength ((U).term (phi k)).S 0 p z s) (Phi.map k y) :=
    hlocal.mdifferentiableAt_of_comp (by simp) hdiff
  obtain ⟨V, hV, hyV, f, hf, hcontact, hupper, _, hbound⟩ :=
    exists_curvatureNormalizedSolution_redLength_upper_support_laplacian_lt
      F.S F.isSolution hreg b (tau (phi k) + b)⁻¹ B hb
      (inv_pos.mpr (hsigma (phi k))) hbmem hg p (Phi.map k y) s hs hB
      alpha halpha hstart hend htarget hepsilon
  have hmetric : ((Y).term (phi k)).S.metric (1 - s) =
      ((U).term (phi k)).S.metric (-s) := by
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift]
    congr 1
    ring
  have hPhi : ContMDiffOn I I ∞ (Phi.map k) (Phi.source k) :=
    (Phi.partialDiffeomorph k).contMDiffOn
  let V' : Set P.M := Phi.source k ∩ Phi.map k ⁻¹' V
  have hV' : IsOpen V' :=
    hPhi.continuousOn.isOpen_inter_preimage (Phi.source_open k) hV
  have hf' : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (f ∘ Phi.map k) V' :=
    hf.comp (hPhi.mono inter_subset_left) inter_subset_right
  refine ⟨V', hV', ⟨hys, hyV⟩, f ∘ Phi.map k, hf', hcontact,
    (fun z hz => hupper (Phi.map k z) hz.2), ?_⟩
  have hlap' := hlap (1 - s) f V hV hf y hy hyV
  have hgrad' := hgrad (1 - s) y hy
    (fun z => redLength ((U).term (phi k)).S 0 p z s) htarget
  rw [hmetric] at hlap' hgrad'
  erw [hlap', hgrad']
  exact hbound

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH uκ

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance AncientPoleEndpointWeakLaplacian.PoleEndpointChartUpperContact.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointChartUpperContact.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointChartUpperContact.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointChartUpperContact.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointChartUpperContact.instT2SpaceM_2 : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private theorem eventually_exists_poleEndpoint_redLength_chart_upper_contacts
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (hb : b < 0) (hg : RiemannianMetricComplete (F.S.metric b))
    {K : Set P.M} (hK : IsCompact K) :
    ∀ᶠ k in atTop, ∀ {κ : Type uκ} [Fintype κ], ∀ (p : F.M) (a : P.M) (z : E),
      z ∈ (extChartAt I a).target → (extChartAt I a).symm z ∈ K →
      ∀ s : ℝ, 0 < s → ∀ B : ℝ,
      (∀ t ∈ Icc (b - s / (tau (phi k) + b)⁻¹) b, ∀ y : F.M,
        normSq0S (F.S.metric t) y 4 (F.S.rm04 t y) ≤ B) →
      ∀ alpha : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
        alpha 0 = p → alpha (Real.sqrt s) = Phi.map k ((extChartAt I a).symm z) →
      MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y => redLength ((U).term (phi k)).S 0 p (Phi.map k y) s)
        ((extChartAt I a).symm z) →
      ∀ (v : κ → E) (w : κ → ℝ),
      (∀ i j : Fin (Module.finrank ℝ E),
        chartDensityOnE (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)) a z *
          chartInvGramOnE (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)) a i j z =
          ∑ l, w l * (chartModelBasis E).repr (v l) i * (chartModelBasis E).repr (v l) j) →
      ∀ epsilon : ℝ, 0 < epsilon →
      let g := Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)
      let f := fun y => redLength ((U).term (phi k)).S 0 p (Phi.map k y) s
      let y := (extChartAt I a).symm z
      ∃ ψ : κ → ℝ → ℝ,
        (∀ l, ContDiffAt ℝ 2 (ψ l) 0) ∧
        (∀ l, ∀ᶠ t in 𝓝 0, scalarOnE (I := I) a f (z + t • v l) ≤ ψ l t) ∧
        (∀ l, scalarOnE (I := I) a f z = ψ l 0) ∧
        (∑ l, w l * deriv (deriv (ψ l)) 0) ≤
          chartDensityOnE g a z *
            ((1 / 2 : ℝ) * normGradSqFun g f y -
              (1 / 2 : ℝ) * ((U).term (phi k)).S.scalar (-s) (Phi.map k y) +
              ((Module.finrank ℝ E : ℝ) - f y) / (2 * s)) -
            (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
              iteratedFDeriv ℝ 1
                (fun u => chartDensityOnE g a u * chartInvGramOnE g a ij.1 ij.2 u) z
                (fun _ => chartModelBasis E ij.1) *
                  iteratedFDeriv ℝ 1 (scalarOnE (I := I) a f) z
                    (fun _ => chartModelBasis E ij.2)) + epsilon := by
  filter_upwards [eventually_exists_poleEndpoint_redLength_upper_support_laplacian_lt
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc hb hg hK] with k hk
  intro κ _ p a z hz hyK s hs B hB alpha halpha hstart hend hdiff v w hC epsilon hepsilon
  dsimp only
  let g := Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)
  let f := fun y => redLength ((U).term (phi k)).S 0 p (Phi.map k y) s
  let y := (extChartAt I a).symm z
  let rho := chartDensityOnE g a z
  have hrho : 0 < rho :=
    chartDensity_pos g a (Coordinates.Frame.extChartAt_symm_mem_trivializationAt_baseSet a hz)
  obtain ⟨V, hV, hyV, fup, hfup, hcontact, hupper, hlap⟩ :=
    hk p y hyK s hs B hB alpha halpha hstart hend hdiff (epsilon / rho)
      (div_pos hepsilon hrho)
  have hsymm : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I a).symm z :=
    ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞ω)) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz)).mdifferentiableAt (by simp)
  have hdf : DifferentiableAt ℝ (scalarOnE (I := I) a f) z :=
    (hdiff.comp z hsymm).differentiableAt
  obtain ⟨ψ, hψ, hu, hc, hsum⟩ :=
    exists_affine_line_upper_supports_of_contMDiffOn
      g a hz hV hyV hfup hdf hcontact hupper v w hC
  refine ⟨ψ, hψ, hu, hc, ?_⟩
  rw [hsum]
  have hbound := mul_lt_mul_of_pos_left hlap hrho
  have hcancel : rho * (epsilon / rho) = epsilon :=
    mul_div_cancel₀ epsilon (ne_of_gt hrho)
  rw [mul_add, hcancel] at hbound
  dsimp only [g, f, y, rho] at hbound ⊢
  exact (sub_le_sub_right (le_of_lt hbound) _).trans_eq (add_sub_right_comm _ _ _)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators

universe u uE uH uκ

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance AncientPoleEndpointWeakLaplacian.PoleEndpointReducedLengthWeakLaplacian.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointReducedLengthWeakLaplacian.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointReducedLengthWeakLaplacian.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointReducedLengthWeakLaplacian.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance AncientPoleEndpointWeakLaplacian.PoleEndpointReducedLengthWeakLaplacian.instT2SpaceM_2 : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

private theorem eventually_ae_exists_poleEndpoint_redLength_chart_upper_contacts
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (p0 : F.M) (a : P.M)
    (hb : b < 0) (hg : RiemannianMetricComplete (F.S.metric b))
    {K : Set P.M} (hK : IsCompact K)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ᶠ k in atTop,
      let metric : ℝ → SmoothRiemannianMetric I P.M :=
        fun s => Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)
      let ell : ℝ → P.M → ℝ :=
        fun s y => redLength ((U).term (phi k)).S 0 p0 (Phi.map k y) s
      let f : ℝ × E → ℝ := fun p => scalarOnE (I := I) a (ell p.1) p.2
      let B : ℝ × E → ℝ := fun p => chartDensityOnE (metric p.1) a p.2 *
        ((1 / 2 : ℝ) * normGradSqFun (metric p.1) (ell p.1) ((extChartAt I a).symm p.2) -
          (1 / 2 : ℝ) * ((U).term (phi k)).S.scalar (-p.1)
            (Phi.map k ((extChartAt I a).symm p.2)) +
          ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1))
      ∀ {κ : Type uκ} [Fintype κ], ∀ (J : Set ℝ) (V : Set E), IsOpen J → IsOpen V →
      J ⊆ Ioi 0 → V ⊆ (extChartAt I a).target →
      MapsTo (extChartAt I a).symm V K →
      (∀ s ∈ J, ∃ L : ℝ, ∀ t ∈ Icc (b - s / (tau (phi k) + b)⁻¹) b, ∀ y : F.M,
        normSq0S (F.S.metric t) y 4 (F.S.rm04 t y) ≤ L) →
      (∀ s ∈ J, ∀ z ∈ V, ∃ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = p0 ∧
          alpha (Real.sqrt s) = Phi.map k ((extChartAt I a).symm z)) →
      LocallyLipschitzOn (J ×ˢ V) (f) →
      ∀ (v : κ → E) (w : κ → ℝ × E → ℝ),
      (∀ p ∈ J ×ˢ V, ∀ i j : Fin (Module.finrank ℝ E),
        chartDensityOnE (metric p.1) a p.2 *
          chartInvGramOnE (metric p.1) a i j p.2 =
          ∑ m, w m p * (chartModelBasis E).repr (v m) i *
            (chartModelBasis E).repr (v m) j) →
      ∀ᵐ p ∂volume.prod μ, p ∈ J ×ˢ V → ∀ ε : ℝ, 0 < ε →
      ∃ ψ : κ → ℝ → ℝ, (∀ j, ContDiffAt ℝ 2 (ψ j) 0) ∧
        (∀ j, ∀ᶠ t in 𝓝 0, f (p.1, p.2 + t • v j) ≤ ψ j t) ∧
        (∀ j, f p = ψ j 0) ∧
        (∑ j, w j p * deriv (deriv (ψ j)) 0) ≤ B p -
          (∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            fderiv ℝ (fun z => chartDensityOnE (metric p.1) a z *
              chartInvGramOnE (metric p.1) a ij.1 ij.2 z) p.2
                (chartModelBasis E ij.1) *
              fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E ij.2)) + ε := by
  classical
  filter_upwards [eventually_exists_poleEndpoint_redLength_chart_upper_contacts
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc hb hg hK] with k hk
  intro metric ell f B κ instκ J V hJ hV hJpos hVt hVK hRm hcurve hlip v w hC
  filter_upwards [hlip.ae_differentiableAt_of_isOpen
    (μ := volume.prod μ) (hJ.prod hV)] with p hp hpJV ε hε
  have hjoint : DifferentiableAt ℝ (f) p := hp hpJV
  have hslice : DifferentiableAt ℝ (fun z : E => (p.1, z)) p.2 :=
    (differentiableAt_const p.1).prodMk differentiableAt_id
  have hdf : DifferentiableAt ℝ (fun z => f (p.1, z)) p.2 := by
    simpa only [Function.comp_def] using
      DifferentiableAt.comp (𝕜 := ℝ) (g := f) (f := fun z : E => (p.1, z))
        p.2 hjoint hslice
  have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) (ell p.1)
      ((extChartAt I a).symm p.2) :=
    Coordinates.Fields.mdifferentiableAt_of_differentiableAt_scalarOnE (hVt hpJV.2) hdf
  obtain ⟨alpha, halpha, ha0, hat⟩ := hcurve p.1 hpJV.1 p.2 hpJV.2
  obtain ⟨L, hL⟩ := hRm p.1 hpJV.1
  have hcoeff : ∀ i j : Fin (Module.finrank ℝ E),
      chartDensityOnE (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - p.1)) a p.2 *
        chartInvGramOnE (Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - p.1)) a i j p.2 =
        ∑ m, w m p * (chartModelBasis E).repr (v m) i *
          (chartModelBasis E).repr (v m) j := hC p hpJV
  specialize hk (κ := κ) p0 a p.2 (hVt hpJV.2) (hVK hpJV.2)
    p.1 (hJpos hpJV.1) L hL alpha halpha ha0 hat hmd v (fun j => w j p)
  specialize hk hcoeff ε hε
  obtain ⟨ψ, hψ, hupper, heq, hbound⟩ := hk
  refine ⟨ψ, hψ, hupper, heq, ?_⟩
  convert hbound using 1
  simp only [B, f, ell, metric, iteratedFDeriv_one_apply, scalarOnE]
  rfl

private theorem eventually_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi)
    (p0 : F.M) (a : P.M)
    (hb : b < 0) (hg : RiemannianMetricComplete (F.S.metric b))
    {K : Set P.M} (hK : IsCompact K)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ᶠ k in atTop,
      let metric : ℝ → SmoothRiemannianMetric I P.M :=
        fun s => Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)
      let ell : ℝ → P.M → ℝ :=
        fun s y => redLength ((U).term (phi k)).S 0 p0 (Phi.map k y) s
      let f : ℝ × E → ℝ := fun p => scalarOnE (I := I) a (ell p.1) p.2
      let B : ℝ × E → ℝ := fun p => chartDensityOnE (metric p.1) a p.2 *
        ((1 / 2 : ℝ) * normGradSqFun (metric p.1) (ell p.1) ((extChartAt I a).symm p.2) -
          (1 / 2 : ℝ) * ((U).term (phi k)).S.scalar (-p.1)
            (Phi.map k ((extChartAt I a).symm p.2)) +
          ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1))
      ∀ {κ : Type uκ} [Fintype κ], ∀ (J : Set ℝ) (V : Set E), IsOpen J → IsOpen V →
      J ⊆ Ioi 0 → V ⊆ (extChartAt I a).target →
      MapsTo (extChartAt I a).symm V K →
      (∀ s ∈ J, ∃ L : ℝ, ∀ t ∈ Icc (b - s / (tau (phi k) + b)⁻¹) b, ∀ y : F.M,
        normSq0S (F.S.metric t) y 4 (F.S.rm04 t y) ≤ L) →
      (∀ s ∈ J, ∀ z ∈ V, ∃ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = p0 ∧
          alpha (Real.sqrt s) = Phi.map k ((extChartAt I a).symm z)) →
      LocallyLipschitzOn (J ×ˢ V) (f) →
      ∀ A : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ s ∈ J, ConcaveOn ℝ V (fun z => f (s, z) - A z z / 2)) →
      ∀ (v : κ → E) (w : κ → ℝ × E → ℝ),
      (∀ j, ContDiffOn ℝ 2 (w j) (J ×ˢ V)) →
      (∀ j, ∀ p ∈ J ×ˢ V, 0 ≤ w j p) →
      (∀ p ∈ J ×ˢ V, ∀ i j : Fin (Module.finrank ℝ E),
        chartDensityOnE (metric p.1) a p.2 *
          chartInvGramOnE (metric p.1) a i j p.2 =
          ∑ m, w m p * (chartModelBasis E).repr (v m) i *
            (chartModelBasis E).repr (v m) j) →
      LocallyIntegrableOn (B) (J ×ˢ V) (volume.prod μ) →
      ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ V → (∀ p, 0 ≤ φ p) →
      0 ≤ ∫ p, B p * φ p +
        ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
          (chartDensityOnE (metric p.1) a p.2 *
            chartInvGramOnE (metric p.1) a ij.1 ij.2 p.2) *
            fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E ij.1) *
            fderiv ℝ φ p (0, chartModelBasis E ij.2) ∂volume.prod μ := by
  classical
  filter_upwards [eventually_ae_exists_poleEndpoint_redLength_chart_upper_contacts
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc p0 a hb hg hK (μ := μ)] with k hk
  intro metric ell f B κ instκ J V hJ hV hJpos hVt hVK hRm hcurve hlip A hconc v w hw hwn hC hB
    φ hφ hφc hφV hφn
  have hcontact := hk (κ := κ) J V hJ hV hJpos hVt hVK hRm hcurve hlip v w hC
  exact Analysis.Parabolic.WeakEquation.integral_add_matrix_spatial_derivative_mul_nonneg_of_ae_approximate_upper_contacts
    hlip hJ hV A hconc (chartModelBasis E) v w hw hwn
    (fun i j p => chartDensityOnE (metric p.1) a p.2 *
      chartInvGramOnE (metric p.1) a i j p.2)
    hC (B) hB hcontact φ hφ hφc hφV hφn

private theorem eventually_exists_nhds_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (p0 : F.M) (a : P.M)
    (hb : b < 0) (hg : RiemannianMetricComplete (F.S.metric b))
    {K : Set P.M} (hK : IsCompact K)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ᶠ k in atTop,
      let metric : ℝ → SmoothRiemannianMetric I P.M :=
        fun s => Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)
      let ell : ℝ → P.M → ℝ :=
        fun s y => redLength ((U).term (phi k)).S 0 p0 (Phi.map k y) s
      let f : ℝ × E → ℝ := fun p => scalarOnE (I := I) a (ell p.1) p.2
      let B : ℝ × E → ℝ := fun p => chartDensityOnE (metric p.1) a p.2 *
        ((1 / 2 : ℝ) * normGradSqFun (metric p.1) (ell p.1) ((extChartAt I a).symm p.2) -
          (1 / 2 : ℝ) * ((U).term (phi k)).S.scalar (-p.1)
            (Phi.map k ((extChartAt I a).symm p.2)) +
          ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1))
      ∀ (J : Set ℝ) (V : Set E), IsOpen J → IsOpen V →
      J ⊆ Ioi 1 → V ⊆ (extChartAt I a).target →
      MapsTo (extChartAt I a).symm V K →
      (∀ s ∈ J, ∃ L : ℝ, ∀ t ∈ Icc (b - s / (tau (phi k) + b)⁻¹) b, ∀ y : F.M,
        normSq0S (F.S.metric t) y 4 (F.S.rm04 t y) ≤ L) →
      (∀ s ∈ J, ∀ z ∈ V, ∃ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = p0 ∧
          alpha (Real.sqrt s) = Phi.map k ((extChartAt I a).symm z)) →
      LocallyLipschitzOn (J ×ˢ V) (f) →
      ∀ A : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ s ∈ J, ConcaveOn ℝ V (fun z => f (s, z) - A z z / 2)) →
      LocallyIntegrableOn (B) (J ×ˢ V) (volume.prod μ) →
      ∀ q0 : ℝ × E, q0 ∈ J ×ˢ V →
      ∃ (J' : Set ℝ) (r : ℝ), IsOpen J' ∧ q0.1 ∈ J' ∧ J' ⊆ J ∧
        0 < r ∧ Metric.ball q0.2 r ⊆ V ∧
        ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        tsupport φ ⊆ J' ×ˢ Metric.ball q0.2 r → (∀ p, 0 ≤ φ p) →
        0 ≤ ∫ p, B p * φ p +
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            (chartDensityOnE (metric p.1) a p.2 *
              chartInvGramOnE (metric p.1) a ij.1 ij.2 p.2) *
              fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E ij.1) *
              fderiv ℝ φ p (0, chartModelBasis E ij.2) ∂volume.prod μ := by
  classical
  obtain ⟨N0, hN0⟩ := bf.grow_cover K hK
  filter_upwards [eventually_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc p0 a hb hg hK (μ := μ),
    eventually_ge_atTop N0] with k hk hkN
  intro metric ell f B J V hJ hV hJpos hVt hVK hRm hcurve hlip A hconc hB q0 hq0
  have hqt : 1 - q0.1 ∈ (Y).D.regular := by
    change 1 - q0.1 < 0
    have hpos : 1 < q0.1 := hJpos hq0.1
    linarith
  obtain ⟨N, v, w, O, hO, hqO, _, hw, hwp, hrep⟩ :=
    Compactness.Fields.exists_contDiffOn_gSeqExt_positive_rank_one_decomposition_one_sub
      Phi R bf hsrc htgt k a q0 hqt (hVt hq0.2) (hN0 k hkN (hVK hq0.2)) 2
  obtain ⟨J', V', hJ', hV', hqJ', hqV', hrect⟩ :=
    isOpen_prod_iff.mp (hO.inter (hJ.prod hV)) q0.1 q0.2 ⟨hqO, hq0⟩
  obtain ⟨r, hr, hrV'⟩ := Metric.isOpen_iff.mp hV' q0.2 hqV'
  have hJ'J : J' ⊆ J := fun s hs => (hrect (a := (s, q0.2)) ⟨hs, hqV'⟩).2.1
  have hballV : Metric.ball q0.2 r ⊆ V :=
    fun z hz => (hrect (a := (q0.1, z)) ⟨hqJ', hrV' hz⟩).2.2
  have hsmallO : J' ×ˢ Metric.ball q0.2 r ⊆ O :=
    fun p hp => (hrect (a := p) ⟨hp.1, hrV' hp.2⟩).1
  have hsmallJV : J' ×ˢ Metric.ball q0.2 r ⊆ J ×ˢ V :=
    fun p hp => ⟨hJ'J hp.1, hballV hp.2⟩
  refine ⟨J', r, hJ', hqJ', hJ'J, hr, hballV, ?_⟩
  intro φ hφ hφc hφV hφn
  apply hk (κ := Fin N) J' (Metric.ball q0.2 r) hJ' Metric.isOpen_ball
    (fun s hs => (show (0 : ℝ) < s from lt_trans zero_lt_one (hJpos (hJ'J hs)))) (hballV.trans hVt)
    (fun _ hz => hVK (hballV hz))
    (fun s hs => hRm s (hJ'J hs))
    (fun s hs z hz => hcurve s (hJ'J hs) z (hballV hz))
    (hlip.mono hsmallJV) A
    (fun s hs => (hconc s (hJ'J hs)).subset hballV (convex_ball _ _)) v w
    (fun j => (hw j).mono hsmallO)
    (fun j p hp => (hwp p (hsmallO hp) j).le)
    (fun p hp => hrep p (hsmallO hp))
    (hB.mono_set hsmallJV) φ hφ hφc hφV hφn

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ContDiff _root_.Manifold _root_.Topology BigOperators

universe u uE uH uκ

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance AncientPoleEndpointWeakLaplacian.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance AncientPoleEndpointWeakLaplacian.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance AncientPoleEndpointWeakLaplacian.instIsManifoldRealSomeENatTopM_2 : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem eventually_exists_nhds_integral_poleEndpoint_redLength_chart_laplacian_nonneg_of_ancient
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily Phi) (hsrc : Compactness.Fields.SourceIsSigmaCompact Phi) (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (p0 : F.M) (a : P.M)
    (hb : b < 0) {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {K : Set P.M} (hK : IsCompact K)
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] :
    ∀ᶠ k in atTop,
      let metric : ℝ → SmoothRiemannianMetric I P.M :=
        fun s => Compactness.Fields.gSeqExt Phi R bf hsrc k (1 - s)
      let ell : ℝ → P.M → ℝ :=
        fun s y => redLength ((U).term (phi k)).S 0 p0 (Phi.map k y) s
      let f : ℝ × E → ℝ := fun p => scalarOnE (I := I) a (ell p.1) p.2
      let B : ℝ × E → ℝ := fun p => chartDensityOnE (metric p.1) a p.2 *
        ((1 / 2 : ℝ) * normGradSqFun (metric p.1) (ell p.1) ((extChartAt I a).symm p.2) -
          (1 / 2 : ℝ) * ((U).term (phi k)).S.scalar (-p.1)
            (Phi.map k ((extChartAt I a).symm p.2)) +
          ((Module.finrank ℝ E : ℝ) - f p) / (2 * p.1))
      ∀ (J : Set ℝ) (V : Set E), IsOpen J → IsOpen V →
      J ⊆ Ioi 1 → V ⊆ (extChartAt I a).target →
      MapsTo (extChartAt I a).symm V K →
      LocallyLipschitzOn (J ×ˢ V) (f) →
      ∀ A : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ s ∈ J, ConcaveOn ℝ V (fun z => f (s, z) - A z z / 2)) →
      LocallyIntegrableOn (B) (J ×ˢ V) (volume.prod μ) →
      ∀ q0 : ℝ × E, q0 ∈ J ×ˢ V →
      ∃ (J' : Set ℝ) (r : ℝ), IsOpen J' ∧ q0.1 ∈ J' ∧ J' ⊆ J ∧
        0 < r ∧ Metric.ball q0.2 r ⊆ V ∧
        ∀ φ : ℝ × E → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        tsupport φ ⊆ J' ×ˢ Metric.ball q0.2 r → (∀ p, 0 ≤ φ p) →
        0 ≤ ∫ p, B p * φ p +
          ∑ ij : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            (chartDensityOnE (metric p.1) a p.2 *
              chartInvGramOnE (metric p.1) a ij.1 ij.2 p.2) *
              fderiv ℝ (fun z => f (p.1, z)) p.2 (chartModelBasis E ij.1) *
              fderiv ℝ φ p (0, chartModelBasis E ij.2) ∂volume.prod μ := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _, x, hx⟩ := hF.notFlat
    exact ⟨finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) x (by decide : 0 < 4) (F.S.rm04 t x) hx⟩
  let _ : ConnectedSpace F.M := hF.connected
  have hg : RiemannianMetricComplete (F.S.metric b) := ⟨hF.complete b hbmem⟩
  obtain ⟨L, hL⟩ := hF.exists_rmNormSq_le
  filter_upwards [eventually_exists_nhds_integral_poleEndpoint_redLength_chart_laplacian_nonneg
    F hcar hreg b hbmem tau q hsigma Phi R bf hsrc htgt p0 a hb hg hK (μ := μ)] with k hk
  intro metric ell f B J V hJ hV hJpos hVt hVK hlip A hconc hB q0 hq0
  apply hk J V hJ hV hJpos hVt hVK ?_ ?_ hlip A hconc hB q0 hq0
  · intro s hs
    refine ⟨L, ?_⟩
    intro t ht y
    apply hL t
    rw [hcar]
    exact ht.2.trans hb.le
  · intro s hs z hz
    exact DifferentialGeometry.exists_contMDiff_curve_endpoints
      (F.S.metric b) p0 (Phi.map k ((extChartAt I a).symm z))
      (ne_of_lt (Real.sqrt_pos.mpr (lt_trans zero_lt_one (hJpos hs))))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

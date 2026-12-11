module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import DifferentialGeometry.Analysis.Schauder.Holder.LocalDerivativeLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineCoefficientBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointJointLipschitz
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChartHessianBounds

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal NNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance instTopologicalSpacePoleEndpointChartGradientBound : TopologicalSpace F.M := F.topology
local instance instChartedSpacePoleEndpointChartGradientBound : ChartedSpace H F.M := F.charted
local instance instIsManifoldPoleEndpointChartGradientBound : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_poleEndpoint_redLength_limit_chart_fderiv_bound
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A a c : ℝ} (ha : 1 ≤ a)
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc a c,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (x : P.M) (z : E) {r rOut : ℝ} (hr : r < rOut)
    (hWt : Metric.closedBall z rOut ⊆ (extChartAt I x).target)
    (hWJ : MapsTo (extChartAt I x).symm (Metric.closedBall z rOut) J) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc a c, ∀ y ∈ Metric.closedBall z r,
      ‖fderiv ℝ (fun w : E => ell ((extChartAt I x).symm w, t)) y‖ ≤ K := by
  have hLL : LocallyLipschitzOn (Metric.closedBall z rOut ×ˢ Icc a c)
      (fun v : E × ℝ => ell ((extChartAt I x).symm v.1, v.2)) :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.locallyLipschitzOn_poleEndpoint_redLength_limit_chart (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ ha hbase
      rho hrho ell hconv x hWt hWJ
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall z rOut).prod isCompact_Icc) hLL
  refine ⟨K, ?_⟩
  intro t ht y hy
  have hslice : LipschitzOnWith K
      (fun w : E => ell ((extChartAt I x).symm w, t)) (Metric.closedBall z rOut) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw w' hw'
    simpa only [dist_prod_same_right] using
      hK.dist_le_mul (w, t) ⟨hw, ht⟩ (w', t) ⟨hw', ht⟩
  have hyOut : y ∈ Metric.ball z rOut :=
    Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt hr)
  exact norm_fderiv_le_of_lipschitzOn ℝ
    (Metric.closedBall_mem_nhds_of_mem hyOut) hslice

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions
end

noncomputable section

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Analysis.Schauder
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal BigOperators NNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointTerminalFirstDerivative.instTopologicalSpace : TopologicalSpace F.M := F.topology
local instance PoleEndpointTerminalFirstDerivative.instChartedSpace : ChartedSpace H F.M := F.charted
local instance PoleEndpointTerminalFirstDerivative.instIsManifold : IsManifold I ∞ F.M := F.smooth
private local instance : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : T2Space F.M := F.t2

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "θ" => (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1))

namespace HalfLineMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData.poleEndpoint_redLength_limit_chart_terminal_fderiv
    [ConnectedSpace P.M]
    (Phi : Compactness.Foundations.PointedCGHMaps Y P phi) (R : SmoothRiemannianMetric I P.M)
    (hR : RiemannianMetricComplete R)
    {bf : Compactness.Fields.BumpFamily Phi} {hsrc : Compactness.Fields.SourceIsSigmaCompact Phi} (htgt : Compactness.Fields.TargetIsSigmaCompact Phi)
    (co : Compactness.Fields.Open.HalfLineMetricConvergenceData Phi R bf hsrc)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J : Set P.M} (hJ : IsCompact J) {A : ℝ}
    (hbase : ∀ᶠ k in atTop, redLength ((U).term (phi (co.φ k))).S 0 p
      (q (phi (co.φ k))) 1 ≤ A)
    (rho : ℕ → ℕ) (hrho : Tendsto rho atTop atTop)
    (ell : P.M × ℝ → ℝ)
    (hconv : ∀ y ∈ J, ∀ t ∈ Icc 1 2,
      Tendsto (fun k => redLength ((U).term (phi (co.φ (rho k)))).S 0 p
        (Phi.map (co.φ (rho k)) y) t) atTop (𝓝 (ell (y, t))))
    (hsmooth : ∀ n : ℕ, ContMDiff I 𝓘(ℝ) ∞ (fun x => ell (x, θ n)))
    (hsol : ∀ n : ℕ, gradientRicciSoliton (co.gInf (1 - θ n))
      (⟨fun x => ell (x, θ n), hsmooth n⟩ : C^∞⟮I, P.M; ℝ⟯) (1 / θ n))
    (α : P.M) (center : E) {r rMid rOut : ℝ}
    (hr : r < rMid) (hMid : rMid < rOut)
    (hWt : Metric.closedBall center rOut ⊆ (extChartAt I α).target)
    (hWJ : MapsTo (extChartAt I α).symm (Metric.closedBall center rOut) J) :
    (∀ y ∈ Metric.ball center rMid,
      DifferentiableAt ℝ (fun w : E => ell ((extChartAt I α).symm w, 1)) y) ∧
      TendstoUniformlyOn
        (fun n => fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, θ n)))
        (fderiv ℝ (fun w : E => ell ((extChartAt I α).symm w, 1)))
        atTop (Metric.ball center r) := by
  classical
  have hθpos (n : ℕ) : 1 < θ n := by
    change 1 < 1 + 1 / ((n : ℝ) + 1)
    have h : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact lt_add_of_pos_right 1 h
  have hθband (n : ℕ) : θ n ∈ Icc (1 : ℝ) 2 := by
    refine ⟨(hθpos n).le, ?_⟩
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 :=
      le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr hn
    change 1 + 1 / ((n : ℝ) + 1) ≤ 2
    calc
      1 + 1 / ((n : ℝ) + 1) ≤ 1 + (1 : ℝ) := add_le_add le_rfl hdiv
      _ = 2 := by norm_num
  have hθlim : Tendsto θ atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let fn : ℕ → E → ℝ := fun n w => ell ((extChartAt I α).symm w, θ n)
  let f₁ : E → ℝ := fun w => ell ((extChartAt I α).symm w, 1)
  have hinner : Metric.ball center rMid ⊆ Metric.closedBall center rOut := by
    intro y hy
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hy).trans hMid).le
  have hLL : LocallyLipschitzOn (Metric.closedBall center rOut ×ˢ Icc (1 : ℝ) 2)
      (fun v : E × ℝ => ell ((extChartAt I α).symm v.1, v.2)) :=
    Compactness.Fields.Open.HalfLineMetricConvergenceData.locallyLipschitzOn_poleEndpoint_redLength_limit_chart (htgt := htgt)
      F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ le_rfl hbase
      rho hrho ell hconv α hWt hWJ
  obtain ⟨Ktime, hKtime⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((isCompact_closedBall center rOut).prod isCompact_Icc) hLL
  have hvalue : TendstoUniformlyOn fn f₁ atTop (Metric.ball center rMid) := by
    have hzero : Tendsto (fun n => (Ktime : ℝ) * dist (1 : ℝ) (θ n)) atTop (𝓝 0) := by
      simpa only [dist_self, mul_zero] using
        (tendsto_const_nhds (x := (Ktime : ℝ))).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).dist hθlim)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn
    intro y hy
    have hv := hKtime.dist_le_mul (y, 1) ⟨hinner hy, by norm_num⟩
      (y, θ n) ⟨hinner hy, hθband n⟩
    have hval : dist (f₁ y) (fn n y) ≤ (Ktime : ℝ) * dist (1 : ℝ) (θ n) := by
      simpa only [fn, f₁, dist_prod_same_left] using hv
    exact hval.trans_lt hn
  obtain ⟨Kgrad, hKgrad⟩ := Compactness.Fields.Open.HalfLineMetricConvergenceData.exists_poleEndpoint_redLength_limit_chart_fderiv_bound (htgt := htgt)
    F hcar hreg b hbmem tau q hsigma Phi R hR co kappa hancient p hJ le_rfl hbase
      rho hrho ell hconv α center hMid hWt hWJ
  obtain ⟨B, hB⟩ := co.exists_chart_coefficient_bound_on_closed_band (htgt := htgt) Phi
    (by rfl : (Y).D.carrier = Iic 0) (by intro t ht; exact ht)
    α (isCompact_closedBall center rOut) hWt (by norm_num : (1 : ℝ) < 2)
  let L : ℝ≥0 := Kgrad * ∑ k : Fin (Module.finrank ℝ E), ‖chartModelBasis E k‖₊
  let Kbasis : ℝ≥0 := (Module.finrank ℝ E : ℝ≥0) *
    ‖(chartModelBasis E).equivFunL.toContinuousLinearMap‖₊
  let C : ℝ≥0 := (B + B + (Module.finrank ℝ E : ℝ≥0) * B * L) * Kbasis ^ 2
  have hfn (n : ℕ) (y : E) (hy : y ∈ Metric.ball center rMid) :
      ContDiffAt ℝ ∞ (fn n) y := by
    exact (Coordinates.Fields.scalarOnE_contDiffOn (I := I) α (hsmooth n)).contDiffAt
      ((isOpen_extChartAt_target (I := I) α).mem_nhds (hWt (hinner hy)))
  have hsecond (n : ℕ) (y : E) (hy : y ∈ Metric.ball center rMid) :
      ‖fderiv ℝ (fderiv ℝ (fn n)) y‖ ≤ (C : ℝ) := by
    let x := (extChartAt I α).symm y
    let f : C^∞⟮I, P.M; ℝ⟯ := ⟨fun x => ell (x, θ n), hsmooth n⟩
    have hyT : y ∈ (extChartAt I α).target := hWt (hinner hy)
    have hx : x ∈ (chartAt H α).source := by
      simpa only [extChartAt_source] using (extChartAt I α).map_target hyT
    have hxy : extChartAt I α x = y := (extChartAt I α).right_inv hyT
    obtain ⟨hG, hQ, hΓ⟩ := hB (θ n) (hθband n) y (hinner hy)
    have hL (k : Fin (Module.finrank ℝ E)) :
        |partialDeriv k (Coordinates.Fields.scalarOnE (I := I) α f) (extChartAt I α x)| ≤ (L : ℝ) := by
      rw [hxy]
      change ‖fderiv ℝ (fn n) y (chartModelBasis E k)‖ ≤ (L : ℝ)
      calc
        _ ≤ ‖fderiv ℝ (fn n) y‖ * ‖chartModelBasis E k‖ :=
          (fderiv ℝ (fn n) y).le_opNorm _
        _ ≤ (Kgrad : ℝ) * ‖chartModelBasis E k‖ :=
          mul_le_mul_of_nonneg_right
            (hKgrad (θ n) (hθband n) y (Metric.mem_closedBall.mpr
              (Metric.mem_ball.mp hy).le)) (norm_nonneg _)
        _ ≤ (L : ℝ) := by
          have hk : ‖chartModelBasis E k‖ ≤
              ∑ j : Fin (Module.finrank ℝ E), ‖chartModelBasis E j‖ :=
            Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ k)
          simpa only [L, NNReal.coe_mul, NNReal.coe_sum, coe_nnNorm] using
            mul_le_mul_of_nonneg_left hk Kgrad.coe_nonneg
    have hnorm := gradientRicciSoliton_norm_fderiv_fderiv_scalarOnE_le
      (hsol n) α hx B B B L hG hQ
      (by intro i j k; simpa only [hxy] using hΓ i j k) hL
    rw [hxy] at hnorm
    have hσ : |(1 / θ n) / 2| ≤ (1 : ℝ) := by
      have htn : 0 < θ n := zero_lt_one.trans (hθpos n)
      rw [abs_of_nonneg (by positivity)]
      have h1 : (1 : ℝ) / θ n ≤ 1 := (div_le_one htn).mpr
        (hθpos n).le
      exact (div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2)).trans
        (by norm_num)
    have hT : |(1 / θ n) / 2| * (B : ℝ) + B +
        (Module.finrank ℝ E : ℝ) * B * L ≤
        B + B + (Module.finrank ℝ E : ℝ) * B * L := by
      have hmul : |(1 / θ n) / 2| * (B : ℝ) ≤ B :=
        (mul_le_mul_of_nonneg_right hσ B.coe_nonneg).trans_eq (one_mul _)
      exact add_le_add (add_le_add hmul le_rfl) le_rfl
    refine hnorm.trans ?_
    change _ ≤ ((B : ℝ) + B + (Module.finrank ℝ E : ℝ) * B * L) *
      ((Module.finrank ℝ E : ℝ) *
        ‖(chartModelBasis E).equivFunL.toContinuousLinearMap‖) ^ 2
    exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)
  have hholder (n : ℕ) : HolderOnWith C 1 (fderiv ℝ (fn n))
      (Metric.ball center rMid) := by
    apply LipschitzOnWith.holderOnWith
    apply (convex_ball center rMid).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
    · intro y hy
      exact ((hfn n y hy).fderiv_right (m := 1) (by decide)).differentiableAt_one
    · intro y hy
      exact_mod_cast hsecond n y hy
  have hdiff : ∀ n, ∀ y ∈ Metric.ball center rMid, DifferentiableAt ℝ (fn n) y :=
    fun n y hy => (hfn n y hy).differentiableAt (by simp)
  have hlimit := differentiableOn_ball_of_tendstoUniformlyOn_of_holder_fderiv
    (by norm_num : (0 : ℝ≥0) < 1) hdiff hholder hvalue
  refine ⟨fun y hy => (hlimit y hy).differentiableAt (Metric.isOpen_ball.mem_nhds hy), ?_⟩
  exact tendstoUniformlyOn_fderiv_ball_of_holderOnWith hr
    (by norm_num : (0 : ℝ≥0) < 1) hdiff hholder hvalue

end HalfLineMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

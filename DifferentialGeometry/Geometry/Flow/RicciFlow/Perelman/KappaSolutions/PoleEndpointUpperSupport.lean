module

public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.SpecialFunctions.SqrtTailBounds
public import DifferentialGeometry.Geometry.Comparison.Variation.IntervalNormBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIndexCoefficientBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceReferenceMetricBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSpeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientTerminalMinimizer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.NormalizedSecondVariation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.ReferenceFieldSecondDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.UpperSupport.TerminalUpperSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ClosedIntervalExtension
public import DifferentialGeometry.Geometry.Geodesic.Local
public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Germ
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_uniform_lRegularizedGeodesic_interval_variation_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval},
      ∀ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
      IsSolutionOn (I := I) S D → ∀ (g : SmoothRiemannianMetric I M) (T : ℝ)
      (alpha beta : ℝ → M) (c b : ℝ), 0 < c → c < b →
      IsLRegularizedGeodesicOn S D T alpha (Ioc 0 b) →
      IsGeodesicAt (I := I) g beta 0 →
      beta 0 = alpha b →
      ∃ f : ℝ → ℝ → M,
        IsSmoothVariation (I := I) f ∧
        EqOn (f 0) alpha (Icc c b) ∧
        IsLRegularizedGeodesicOn S D T (f 0) (Icc c b) ∧
        (∀ u, f u =ᶠ[𝓝 c] alpha) ∧
        (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta ∧
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) b = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b ∧
        ∃ chi : ℝ → ℝ, ContDiff ℝ ∞ chi ∧
          chi =ᶠ[𝓝 c] 0 ∧ chi b = 1 ∧
          (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
        ∃ V : ∀ t, TangentSpace I (f 0 t),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (f 0 t) (V t) : TangentBundle I M)) ∧
          (∀ t ∈ Icc c b, covDerivAlong (I := I) g (f 0) V t = 0) ∧
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f 0 b) (V b) : TangentBundle I M) =
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) : TangentBundle I M) ∧
          (∀ t ∈ Icc c b,
            g.inner (f 0 t) (V t) (V t) =
              g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ∧
        let Y : ∀ t, TangentSpace I (f 0 t) :=
          fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
        (∀ t ∈ Icc c b, Y t = (chi t * ((t - c) / (b - c))) • V t) ∧
        (∀ t ∈ Icc c b,
          covDerivAlong (I := I) g (f 0) Y t =
            (deriv chi t * ((t - c) / (b - c)) + chi t / (b - c)) • V t) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤
            Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t)
            (covDerivAlong (I := I) g (f 0) Y t)
            (covDerivAlong (I := I) g (f 0) Y t)) ≤
            C / (b - c) * Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) := by
  obtain ⟨C, hC, hproducer⟩ :=
    DifferentialGeometry.Geometry.Comparison.Variation.exists_uniform_smooth_interval_variation_with_geodesic_endpoint_norm_bounds
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ D S hS g T alpha beta c b hc hcb halpha hbeta hbeta0
  obtain ⟨gamma, hgamma, hgammaGeo, hgammaEq, hgammaGerms, hgammaVel⟩ :=
    exists_global_lRegularizedGeodesic_smooth_extension_on_Icc S hS T hc hcb halpha
  have hgammaGerm : gamma =ᶠ[𝓝 c] alpha := hgammaGerms c ⟨le_rfl, hcb⟩
  have hbmem : b ∈ Icc c b := ⟨hcb.le, le_rfl⟩
  have hbetaGamma : beta 0 = gamma b := hbeta0.trans (hgammaEq hbmem).symm
  obtain ⟨f, hf, hcenter, hfix, hterminal, chi, hchi, hchiGerm, hchiEnd,
      hchiRange, V, hVtotal, hVpar, hVterminal, hVnorm, hY, hDY, hYbound, hDYbound⟩ :=
    hproducer g gamma beta c b hcb hgamma hbeta hbetaGamma
  refine ⟨f, hf, ?_, ?_, ?_, hterminal, ?_, chi, hchi, hchiGerm, hchiEnd,
    hchiRange, V, hVtotal, hVpar, hVterminal, hVnorm, hY, hDY, hYbound, hDYbound⟩
  · intro t ht
    exact (hcenter t ht).self_of_nhds.trans (hgammaEq ht)
  · intro t ht
    exact lRegularizedData_congr S T t (hcenter t ht) (hgammaGeo t ht)
  · intro u
    exact (hfix u).trans hgammaGerm
  · unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity at hgammaVel ⊢
    rw [(hcenter b hbmem).mfderiv_eq]
    exact hgammaVel

theorem exists_lRegularizedGeodesic_interval_variation_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
      IsSolutionOn (I := I) S D → ∀ (g : SmoothRiemannianMetric I M) (T : ℝ)
      (alpha beta : ℝ → M) (c b : ℝ), 0 < c → c < b →
      IsLRegularizedGeodesicOn S D T alpha (Ioc 0 b) →
      IsGeodesicAt (I := I) g beta 0 →
      beta 0 = alpha b →
      ∃ f : ℝ → ℝ → M,
        IsSmoothVariation (I := I) f ∧
        EqOn (f 0) alpha (Icc c b) ∧
        IsLRegularizedGeodesicOn S D T (f 0) (Icc c b) ∧
        (∀ u, f u =ᶠ[𝓝 c] alpha) ∧
        (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta ∧
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) b = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b ∧
        ∃ chi : ℝ → ℝ, ContDiff ℝ ∞ chi ∧
          chi =ᶠ[𝓝 c] 0 ∧ chi b = 1 ∧
          (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
        ∃ V : ∀ t, TangentSpace I (f 0 t),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (f 0 t) (V t) : TangentBundle I M)) ∧
          (∀ t ∈ Icc c b, covDerivAlong (I := I) g (f 0) V t = 0) ∧
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f 0 b) (V b) : TangentBundle I M) =
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) : TangentBundle I M) ∧
          (∀ t ∈ Icc c b,
            g.inner (f 0 t) (V t) (V t) =
              g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ∧
        let Y : ∀ t, TangentSpace I (f 0 t) :=
          fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
        (∀ t ∈ Icc c b, Y t = (chi t * ((t - c) / (b - c))) • V t) ∧
        (∀ t ∈ Icc c b,
          covDerivAlong (I := I) g (f 0) Y t =
            (deriv chi t * ((t - c) / (b - c)) + chi t / (b - c)) • V t) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤
            Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t)
            (covDerivAlong (I := I) g (f 0) Y t)
            (covDerivAlong (I := I) g (f 0) Y t)) ≤
            C / (b - c) * Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uniform_lRegularizedGeodesic_interval_variation_norm_bounds
  exact ⟨C, hC, hproducer⟩

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

section AncientTailSpeed

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood Set MeasureTheory
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance tailSpeedTopology : TopologicalSpace F.M := F.topology
local instance tailSpeedCharted : ChartedSpace H F.M := F.charted
local instance tailSpeedSmooth : IsManifold I ∞ F.M := F.smooth
local instance tailSpeedT2 : T2Space F.M := F.t2
local instance tailSpeedSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem lRegularizedSpeedSq_le_six_action_div_on_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    {c s b : ℝ} (hc : 0 < c) (hcs : c ≤ s) (hsb : s ≤ b)
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 b)) :
    lRegularizedSpeedSq F.S 0 alpha s ≤
      6 * lRegularizedAction F.S 0 alpha 0 b / c := by
  have hs : 0 < s := hc.trans_le hcs
  have hspeed := lRegularizedSpeedSq_le_six_action_div_of_ancient F hF alpha halpha hs
    (fun r hr ↦ hgeo r ⟨hr.1, hr.2.trans_le hsb⟩)
  have hscalar (r : ℝ) : 0 ≤ F.S.scalar (0 - r ^ 2) (alpha r) := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    exact (hC (0 - r ^ 2) (by
      simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using
        neg_nonpos.mpr (sq_nonneg r)) (alpha r)).1
  have hlag (r : ℝ) : 0 ≤ lRegularizedLagrangian F.S 0 alpha r := by
    change 0 ≤ (1 / 2 : ℝ) * lRegularizedSpeedSq F.S 0 alpha r +
      2 * r ^ 2 * F.S.scalar (0 - r ^ 2) (alpha r)
    exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha r))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r)) (hscalar r))
  have hcont : ContinuousOn (lRegularizedLagrangian F.S 0 alpha) (Icc 0 b) := by
    apply (lRegularizedLagrangian_continuousOn_carrier F.S F.isSolution alpha halpha).comp
      (continuous_const.prodMk continuous_id).continuousOn
    intro r _hr
    change (0 : ℝ) - r ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg r)
  have hint : IntervalIntegrable (lRegularizedLagrangian F.S 0 alpha) volume 0 b :=
    hcont.intervalIntegrable_of_Icc (hs.le.trans hsb)
  have haction : lRegularizedAction F.S 0 alpha 0 s ≤
      lRegularizedAction F.S 0 alpha 0 b :=
    intervalIntegral.integral_mono_interval le_rfl hs.le hsb
      (Filter.Eventually.of_forall hlag) hint
  have hkin := (le_div_iff₀ hs).mp hspeed
  have hnonneg := lRegularizedSpeedSq_nonneg F.S 0 alpha s
  apply (le_div_iff₀ hc).mpr
  calc
    lRegularizedSpeedSq F.S 0 alpha s * c ≤
        lRegularizedSpeedSq F.S 0 alpha s * s := mul_le_mul_of_nonneg_left hcs hnonneg
    _ ≤ 6 * lRegularizedAction F.S 0 alpha 0 s := hkin
    _ ≤ 6 * lRegularizedAction F.S 0 alpha 0 b :=
      mul_le_mul_of_nonneg_left haction (by norm_num)

private theorem lRegularizedSpeedSq_le_twenty_four_mul_redLength_on_half_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau s : ℝ} (htau : 0 < tau)
    (hs : s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau))
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau) :
    lRegularizedSpeedSq F.S 0 alpha s ≤
      24 * redLength F.S 0 p (alpha (Real.sqrt tau)) tau := by
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have h := lRegularizedSpeedSq_le_six_action_div_on_tail_of_ancient F hF alpha halpha
    (half_pos hb) hs.1 hs.2 hgeo
  rw [hcost] at h
  convert h using 1
  unfold redLength
  field_simp
  ring

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientTailSpeed

section AncientReferenceSpeed

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance topology : TopologicalSpace F.M := F.topology
local instance charted : ChartedSpace H F.M := F.charted
local instance smooth : IsManifold I ∞ F.M := F.smooth
local instance t2 : T2Space F.M := F.t2
local instance sigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem lVelocity_norm_le_on_half_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (g : SmoothRiemannianMetric I F.M)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau s mu A : ℝ} (htau : 0 < tau)
    (hs : s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau))
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau)
    (hmu : 0 ≤ mu)
    (hmetric : ∀ v : TangentSpace I (alpha s),
      g.inner (alpha s) v v ≤ mu * (F.S.metric (-s ^ 2)).inner (alpha s) v v)
    (hA : redLength F.S 0 p (alpha (Real.sqrt tau)) tau ≤ A) :
    Real.sqrt (g.inner (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) ≤ Real.sqrt mu * Real.sqrt (24 * A) := by
  have hspeed := lRegularizedSpeedSq_le_twenty_four_mul_redLength_on_half_tail_of_ancient
    F hF alpha halpha p htau hs hgeo hcost
  have hspeedA : lRegularizedSpeedSq F.S 0 alpha s ≤ 24 * A :=
    hspeed.trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  have hm := hmetric (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
  have hbound : g.inner (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) ≤ mu * (24 * A) := by
    apply hm.trans
    apply mul_le_mul_of_nonneg_left _ hmu
    simpa only [lRegularizedSpeedSq, zero_sub] using hspeedA
  calc
    _ ≤ Real.sqrt (mu * (24 * A)) := Real.sqrt_le_sqrt hbound
    _ = _ := Real.sqrt_mul hmu _

theorem lVelocity_terminal_norm_le_on_half_tail_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (alpha : ℝ → F.M) (halpha : ContMDiff 𝓘(ℝ, ℝ) I 1 alpha)
    (p : F.M) {tau s A : ℝ} (htau : 0 < tau)
    (hs : s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau))
    (hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)))
    (hcost : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 p (alpha (Real.sqrt tau)) tau)
    (hA : redLength F.S 0 p (alpha (Real.sqrt tau)) tau ≤ A) :
    Real.sqrt ((F.S.metric 0).inner (alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s)) ≤ Real.sqrt (24 * A) := by
  have hmetric : ∀ v : TangentSpace I (alpha s),
      (F.S.metric 0).inner (alpha s) v v ≤
        1 * (F.S.metric (-s ^ 2)).inner (alpha s) v v := by
    intro v
    simpa only [one_mul] using ancientModel_metric_zero_le F hF
      (neg_nonpos.mpr (sq_nonneg s)) (alpha s) v
  simpa only [Real.sqrt_one, one_mul] using
    lVelocity_norm_le_on_half_tail_of_ancient F hF (F.S.metric 0)
      alpha halpha p htau hs hgeo hcost (by norm_num : (0 : ℝ) ≤ 1) hmetric hA
end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientReferenceSpeed

section AncientReferenceSupport

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance ancientReferenceSupportTopology : TopologicalSpace F.M := F.topology
local instance ancientReferenceSupportCharted : ChartedSpace H F.M := F.charted
local instance ancientReferenceSupportSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientReferenceSupportT2 : T2Space F.M := F.t2
local instance ancientReferenceSupportSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem exists_uniform_redLength_upper_support_norm_bounds_of_ancient :
    ∃ C : ℝ, 0 < C ∧
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
      {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (g : SmoothRiemannianMetric I F.M) (p : F.M)
      (tau c : ℝ), 0 < tau → 0 < c → c < Real.sqrt tau →
      ∀ (beta : ℝ → F.M), IsGeodesicAt (I := I) g beta 0 →
      ∃ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = p ∧ alpha (Real.sqrt tau) = beta 0 ∧
        IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)) ∧
        lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
          lCost F.S 0 p (alpha (Real.sqrt tau)) tau ∧
        ∃ f : ℝ → ℝ → F.M,
          IsSmoothVariation (I := I) f ∧
          EqOn (f 0) alpha (Icc c (Real.sqrt tau)) ∧
          IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 (f 0) (Icc c (Real.sqrt tau)) ∧
          (∀ r, f r =ᶠ[𝓝 c] alpha) ∧
          (fun r ↦ f r (Real.sqrt tau)) =ᶠ[𝓝 (0 : ℝ)] beta ∧
          DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) (Real.sqrt tau) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau) ∧
          let Y : ∀ s, TangentSpace I (f 0 s) :=
            fun s ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r ↦ f r s) 0
          (∀ s ∈ Icc c (Real.sqrt tau),
            Real.sqrt (g.inner (f 0 s) (Y s) (Y s)) ≤
              Real.sqrt (g.inner (beta 0)
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0))) ∧
          (∀ s ∈ Icc c (Real.sqrt tau),
            Real.sqrt (g.inner (f 0 s)
              (covDerivAlong g (f 0) Y s) (covDerivAlong g (f 0) Y s)) ≤
              C / (Real.sqrt tau - c) * Real.sqrt (g.inner (beta 0)
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0))) ∧
          let phi : ℝ → ℝ := fun r ↦
            (lRegularizedAction F.S 0 alpha 0 c +
              lRegularizedAction F.S 0 (f r) c (Real.sqrt tau)) / (2 * Real.sqrt tau)
          ContDiff ℝ 2 phi ∧
          phi 0 = redLength F.S 0 p (beta 0) tau ∧
          (fun r ↦ redLength F.S 0 p (beta r) tau) ≤ᶠ[𝓝 (0 : ℝ)] phi ∧
          HasDerivAt (fun r ↦ deriv phi r)
            (lRegularizedIndex F.S 0 (f 0) Y Y c (Real.sqrt tau) / Real.sqrt tau +
              (F.S.metric (-tau)).inner (beta 0)
                (covDerivAlong (F.S.metric (-tau)) beta
                  (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r) 0)
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) (Real.sqrt tau)) / (2 * Real.sqrt tau)) 0 := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uniform_lRegularizedGeodesic_interval_variation_norm_bounds
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ H _ I _ F kappa hF g p tau c htau hc hcb beta hbeta
  obtain ⟨alpha, halpha, hstart, hend, hgeo, hcost⟩ :=
    exists_lRegularized_minimizer_of_ancient F hF p (beta 0) htau
  obtain ⟨f, hf, hcenter, hcenterGeo, hfixed, hterminal, hvelocity,
      chi, _hchi, _hchiGerm, _hchiEnd, _hchiRange, V, _hVtotal, _hVpar,
      _hVterminal, _hVnorm, _hY, _hDY, hYbound, hDYbound⟩ :=
    hproducer F.S F.isSolution g 0 alpha beta c (Real.sqrt tau) hc hcb
      hgeo hbeta hend.symm
  have hback : ∀ s ∈ Icc (0 : ℝ) (Real.sqrt tau),
      0 - s ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    intro s _hs
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using
      neg_nonpos.mpr (sq_nonneg s)
  obtain ⟨B, hB⟩ := ancientKappa_rmNormSqBounded_finrank F hF
  have hRm : ∃ B : ℝ, ∀ t ∈ Icc (0 - (Real.sqrt tau) ^ 2) 0, ∀ y : F.M,
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (F.S.metric t) y 4 (F.S.rm04 t y) ≤ B := by
    refine ⟨B, fun t ht y ↦ hB t ?_ y⟩
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic] using ht.2
  have hmin : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lCost F.S 0 (alpha 0) (alpha (Real.sqrt tau)) ((Real.sqrt tau) ^ 2) := by
    simpa only [hstart, Real.sq_sqrt htau.le] using hcost
  obtain ⟨hC2, htouch, hupper, _hderiv⟩ :=
    redLength_upper_support_of_fixed_germ_variation F.S F.isSolution 0 (Real.sqrt tau)
      hc hcb alpha halpha hmin f hf hcenter hcenterGeo hfixed hback hRm
  have hsecond := hasDerivAt_deriv_lRegularizedAction_div_of_initial_germ
    F.S F.isSolution 0 f hf c (Real.sqrt tau)
    (by simpa only [uIcc_of_le hcb.le] using hcenterGeo)
    (Filter.Eventually.of_forall fun r ↦ (hfixed r).self_of_nhds) hterminal
    (lRegularizedAction F.S 0 alpha 0 c)
  refine ⟨alpha, halpha, hstart, hend, hgeo, hcost, f, hf, hcenter,
    hcenterGeo, hfixed, hterminal, hvelocity, hYbound, hDYbound, hC2, ?_, ?_, ?_⟩
  · simpa only [hstart, hend, Real.sq_sqrt htau.le] using htouch
  · filter_upwards [hterminal] with r hr
    simpa only [hstart, Real.sq_sqrt htau.le, hr] using hupper r
  · simpa only [Real.sq_sqrt htau.le, zero_sub, DifferentialGeometry.Geometry.Metric.Defs.lVelocity] using hsecond

theorem exists_redLength_upper_support_norm_bounds_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric I F.M) (p : F.M)
      (tau c : ℝ), 0 < tau → 0 < c → c < Real.sqrt tau →
      ∀ (beta : ℝ → F.M), IsGeodesicAt (I := I) g beta 0 →
      ∃ alpha : ℝ → F.M,
        ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
        alpha 0 = p ∧ alpha (Real.sqrt tau) = beta 0 ∧
        IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)) ∧
        lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
          lCost F.S 0 p (alpha (Real.sqrt tau)) tau ∧
        ∃ f : ℝ → ℝ → F.M,
          IsSmoothVariation (I := I) f ∧
          EqOn (f 0) alpha (Icc c (Real.sqrt tau)) ∧
          IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 (f 0) (Icc c (Real.sqrt tau)) ∧
          (∀ r, f r =ᶠ[𝓝 c] alpha) ∧
          (fun r ↦ f r (Real.sqrt tau)) =ᶠ[𝓝 (0 : ℝ)] beta ∧
          DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) (Real.sqrt tau) =
            DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha (Real.sqrt tau) ∧
          let Y : ∀ s, TangentSpace I (f 0 s) :=
            fun s ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r ↦ f r s) 0
          (∀ s ∈ Icc c (Real.sqrt tau),
            Real.sqrt (g.inner (f 0 s) (Y s) (Y s)) ≤
              Real.sqrt (g.inner (beta 0)
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0))) ∧
          (∀ s ∈ Icc c (Real.sqrt tau),
            Real.sqrt (g.inner (f 0 s)
              (covDerivAlong g (f 0) Y s) (covDerivAlong g (f 0) Y s)) ≤
              C / (Real.sqrt tau - c) * Real.sqrt (g.inner (beta 0)
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0))) ∧
          let phi : ℝ → ℝ := fun r ↦
            (lRegularizedAction F.S 0 alpha 0 c +
              lRegularizedAction F.S 0 (f r) c (Real.sqrt tau)) / (2 * Real.sqrt tau)
          ContDiff ℝ 2 phi ∧
          phi 0 = redLength F.S 0 p (beta 0) tau ∧
          (fun r ↦ redLength F.S 0 p (beta r) tau) ≤ᶠ[𝓝 (0 : ℝ)] phi ∧
          HasDerivAt (fun r ↦ deriv phi r)
            (lRegularizedIndex F.S 0 (f 0) Y Y c (Real.sqrt tau) / Real.sqrt tau +
              (F.S.metric (-tau)).inner (beta 0)
                (covDerivAlong (F.S.metric (-tau)) beta
                  (fun r ↦ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta r) 0)
                (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) (Real.sqrt tau)) / (2 * Real.sqrt tau)) 0 := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uniform_redLength_upper_support_norm_bounds_of_ancient
  exact ⟨C, hC, hproducer F hF⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientReferenceSupport

section AncientReferenceSupportBounds

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance supportBoundTopology : TopologicalSpace F.M := F.topology
local instance supportBoundCharted : ChartedSpace H F.M := F.charted
local instance supportBoundSmooth : IsManifold I ∞ F.M := F.smooth
local instance supportBoundT2 : T2Space F.M := F.t2
private local instance supportBoundSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem exists_uniform_redLength_upper_support_second_derivative_bound_on_tails
    {δ T a₀ μ Λ A B K₀ C N U : ℝ} (hδ : 0 < δ)
    (ha₀ : a₀ < Real.sqrt δ)
    (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ tau ∈ Icc δ T,
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
      {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (g : SmoothRiemannianMetric I F.M) (p : F.M) (K L : Set F.M),
    ( ∀ (y : F.M), y ∈ K → ∀ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
      IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)) → alpha 0 = p →
      alpha (Real.sqrt tau) = y →
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) = lCost F.S 0 p y tau →
      alpha '' Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau) ⊆ L) →
    ( ∀ y ∈ K, redLength F.S 0 p y tau ≤ U) →
    ( ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau),
      ∀ x ∈ L, ∀ z : TangentSpace I x,
      g.inner x z z ≤ μ * (F.S.metric (0 - s ^ 2)).inner x z z) →
    ( ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau),
      ∀ x ∈ L, ∀ z : TangentSpace I x,
      (F.S.metric (0 - s ^ 2)).inner x z z ≤
        Λ * g.inner x z z) →
    ( ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau),
      ∀ x ∈ L, ∀ u w : TangentSpace I x,
      Real.sqrt (g.inner x
        (CovariantDerivative.difference (metricCov (F.S.metric (0 - s ^ 2)))
          (metricCov g) x u w)
        (CovariantDerivative.difference (metricCov (F.S.metric (0 - s ^ 2)))
          (metricCov g) x u w)) ≤
        A * Real.sqrt (g.inner x u u) *
          Real.sqrt (g.inner x w w)) →
    ( ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 4
        (F.S.rm04 (0 - s ^ 2) x)) ≤ K₀) →
    ( ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 2
        (hessianSec (I := I) (F.S.connection (0 - s ^ 2))
          (metricCov_smooth (I := I) (F.S.metric (0 - s ^ 2)))
          (F.S.scalar (0 - s ^ 2)) (scalarSmoothOfSolution F.S (0 - s ^ 2)) x)) ≤ C) →
    ( ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 3
        (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (F.S.connection (0 - s ^ 2))
          (F.S.ricci (0 - s ^ 2)) x)) ≤ N) →
    ∀ beta : ℝ → F.M,
      IsGeodesicAt (I := I) g beta 0 → beta 0 ∈ K →
      Real.sqrt (g.inner (beta 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)) ≤ B →
      ∃ phi : ℝ → ℝ, ContDiff ℝ 2 phi ∧
        phi 0 = redLength F.S 0 p (beta 0) tau ∧
        (fun r ↦ redLength F.S 0 p (beta r) tau) ≤ᶠ[𝓝 (0 : ℝ)] phi ∧
        deriv (deriv phi) 0 ≤ D := by
  obtain ⟨C₀, hC₀, hproducer⟩ :=
    exists_uniform_redLength_upper_support_norm_bounds_of_ancient
  let V := Real.sqrt μ * Real.sqrt (24 * U)
  let W : ℝ → ℝ := fun tau ↦ C₀ / (Real.sqrt tau - max a₀ (Real.sqrt tau / 2)) * B
  let Vh := Real.sqrt Λ * V
  let Qh := Real.sqrt Λ * B
  let Wh : ℝ → ℝ := fun tau ↦ Real.sqrt Λ * (W tau + A * B * V)
  let D₀ : ℝ → ℝ := fun tau ↦ ((Real.sqrt tau - max a₀ (Real.sqrt tau / 2)) *
    ((1 / 2 : ℝ) * ((Wh tau) ^ 2 + K₀ * Qh ^ 2 * Vh ^ 2) +
      (Real.sqrt tau) ^ 2 * C * Qh ^ 2 + 3 * Real.sqrt tau * N * Vh * Qh ^ 2)) /
      Real.sqrt tau + (Real.sqrt Λ * (0 + A * B ^ 2) * Vh) / (2 * Real.sqrt tau)
  have hsqrt : ContinuousOn Real.sqrt (Icc δ T) := Real.continuous_sqrt.continuousOn
  have hsqrt_ne : ∀ tau ∈ Icc δ T, Real.sqrt tau ≠ 0 := by
    intro tau htau
    exact (Real.sqrt_pos.mpr (hδ.trans_le htau.1)).ne'
  have hcut : ContinuousOn (fun tau ↦ max a₀ (Real.sqrt tau / 2)) (Icc δ T) :=
    (continuous_const.max (Real.continuous_sqrt.div_const 2)).continuousOn
  have hgap_ne : ∀ tau ∈ Icc δ T, Real.sqrt tau - max a₀ (Real.sqrt tau / 2) ≠ 0 := by
    intro tau htau
    have hpos : 0 < Real.sqrt tau := Real.sqrt_pos.mpr (hδ.trans_le htau.1)
    have hleft : a₀ < Real.sqrt tau := ha₀.trans_le (Real.sqrt_le_sqrt htau.1)
    have hright : Real.sqrt tau / 2 < Real.sqrt tau := half_lt_self hpos
    have hgap : 0 < Real.sqrt tau - max a₀ (Real.sqrt tau / 2) :=
      sub_pos.mpr (max_lt hleft hright)
    exact hgap.ne'
  have hW : ContinuousOn W (Icc δ T) :=
    (continuousOn_const.div (hsqrt.sub hcut) hgap_ne).mul
      continuousOn_const
  have hWh : ContinuousOn Wh (Icc δ T) :=
    continuousOn_const.mul (hW.add continuousOn_const)
  have hcore : ContinuousOn
      (fun tau ↦ (1 / 2 : ℝ) * ((Wh tau) ^ 2 + K₀ * Qh ^ 2 * Vh ^ 2) +
        (Real.sqrt tau) ^ 2 * C * Qh ^ 2 + 3 * Real.sqrt tau * N * Vh * Qh ^ 2)
      (Icc δ T) :=
    ((continuousOn_const.mul ((hWh.pow 2).add continuousOn_const)).add
      (((hsqrt.pow 2).mul continuousOn_const).mul continuousOn_const)).add
        ((((continuousOn_const.mul hsqrt).mul continuousOn_const).mul
          continuousOn_const).mul continuousOn_const)
  have hD₀ : ContinuousOn D₀ (Icc δ T) :=
    (((hsqrt.sub hcut).mul hcore).div hsqrt hsqrt_ne).add
      (continuousOn_const.div (continuousOn_const.mul hsqrt) (by
        intro tau htau
        exact mul_ne_zero (by norm_num) (hsqrt_ne tau htau)))
  obtain ⟨D, hD⟩ := (isCompact_Icc : IsCompact (Icc δ T)).bddAbove_image hD₀
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro tau htauInterval E _ _ _ H _ I _ F kappa hF g p K L hcapture hcost
    hreference hmetric hconnection hRm hHess hRic beta hbeta hbetaK hB
  have htau : 0 < tau := hδ.trans_le htauInterval.1
  have hb : 0 < Real.sqrt tau := Real.sqrt_pos.mpr htau
  have hc : 0 < max a₀ (Real.sqrt tau / 2) :=
    (half_pos hb).trans_le (le_max_right _ _)
  have hcb : max a₀ (Real.sqrt tau / 2) < Real.sqrt tau :=
    max_lt (ha₀.trans_le (Real.sqrt_le_sqrt htauInterval.1)) (half_lt_self hb)
  obtain ⟨alpha, halpha, hstart, hend, hgeo, haction, f, hf, hcenter,
      hcenterGeo, hfixed, hterminal, _hvelocity, hY, hDY, hC2, htouch,
      hupper, _hsecond⟩ :=
    hproducer F hF g p tau (max a₀ (Real.sqrt tau / 2)) htau hc hcb beta hbeta
  have hL (s : ℝ) (hs : s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau)) :
      f 0 s ∈ L := by
    rw [hcenter hs]
    exact hcapture (beta 0) hbetaK alpha halpha hgeo hstart hend
      (by simpa only [hend] using haction) ⟨s, hs, rfl⟩
  have hAvel : ∀ s ∈ Icc (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau),
      Real.sqrt (g.inner (f 0 s)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) s)) ≤ V := by
    have hcentral : ContMDiff 𝓘(ℝ, ℝ) I 8 (f 0) :=
      hf.comp (contMDiff_const.prodMk contMDiff_id)
    intro s hs
    have hu := (uniqueDiffOn_Icc hcb s hs).uniqueMDiffWithinAt
    have hderiv := mfderivWithin_congr_of_mem
      (I := 𝓘(ℝ, ℝ)) (I' := I) hcenter hs
    rw [mfderivWithin_eq_mfderiv hu (hcentral.mdifferentiableAt (by norm_num)),
      mfderivWithin_eq_mfderiv hu (halpha.mdifferentiableAt (by norm_num))] at hderiv
    have hvel : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) s = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s :=
      congrArg (fun D ↦ D (1 : ℝ)) hderiv
    have hbound := lVelocity_norm_le_on_half_tail_of_ancient
      F hF g alpha halpha p htau
      ⟨(le_max_right _ _).trans hs.1, hs.2⟩
      (fun r hr ↦ hgeo r ⟨hr.1, hr.2.le⟩) haction hμ
      (fun z ↦ by
        have hαL : alpha s ∈ L := by rw [← hcenter hs]; exact hL s hs
        simpa only [zero_sub] using hreference s hs (alpha s) hαL z)
      (by simpa only [hend] using hcost (beta 0) hbetaK)
    rw [hcenter hs, hvel]
    exact hbound
  have hbetaC2 : ContMDiffAt 𝓘(ℝ, ℝ) I 2 beta 0 :=
    (DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hbeta).of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
  have hacc := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two
    g beta 0 hbetaC2
      (IsGeodesicAt.hasGeodesicEquationAt (I := I) g hbeta)
  have haccBound : Real.sqrt (g.inner (beta 0)
      (covDerivAlong g beta
        (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) 0)
      (covDerivAlong g beta
        (fun s ↦ mfderiv 𝓘(ℝ, ℝ) I beta s (1 : ℝ)) 0)) ≤ 0 := by
    rw [hacc]
    simp
  have hcoeff : 0 ≤ C₀ / (Real.sqrt tau - max a₀ (Real.sqrt tau / 2)) :=
    div_nonneg hC₀.le (sub_nonneg.mpr hcb.le)
  have hbound := deriv_deriv_lRegularizedAction_div_le_of_reference_field_norm_bounds
    F.S F.isSolution 0 f hf (max a₀ (Real.sqrt tau / 2)) (Real.sqrt tau) hcb.le
    (by simpa only [uIcc_of_le hcb.le] using hcenterGeo)
    (Filter.Eventually.of_forall fun r ↦ (hfixed r).self_of_nhds)
    hterminal (lRegularizedAction F.S 0 alpha 0 (max a₀ (Real.sqrt tau / 2)))
    g hb hΛ hA
    (fun s hs z ↦ hmetric s hs (f 0 s) (hL s hs) z)
    (fun s hs u w ↦ hconnection s hs (f 0 s) (hL s hs) u w)
    hB haccBound
    (fun s hs ↦ hRm s hs (f 0 s) (hL s hs))
    (fun s hs ↦ hHess s hs (f 0 s) (hL s hs))
    (fun s hs ↦ hRic s hs (f 0 s) (hL s hs)) hAvel
    (fun s hs ↦ (hY s hs).trans hB)
    (fun s hs ↦ (hDY s hs).trans (mul_le_mul_of_nonneg_left hB hcoeff))
    (fun s hs ↦ by rw [abs_of_nonneg (hc.le.trans hs.1)]; exact hs.2)
  refine ⟨_, hC2, htouch, hupper, ?_⟩
  exact hbound.trans ((hD ⟨tau, htauInterval, rfl⟩).trans (le_max_left D 0))

private theorem exists_uniform_redLength_upper_support_second_derivative_bound_on_time_interval
    {δ T μ Λ A B K₀ C N U : ℝ} (hδ : 0 < δ)
    (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ tau ∈ Icc δ T,
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
      {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (g : SmoothRiemannianMetric I F.M) (p : F.M) (K L : Set F.M),
    ( ∀ (y : F.M), y ∈ K → ∀ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
      IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)) → alpha 0 = p →
      alpha (Real.sqrt tau) = y →
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) = lCost F.S 0 p y tau →
      alpha '' Icc (Real.sqrt tau / 2) (Real.sqrt tau) ⊆ L) →
    ( ∀ y ∈ K, redLength F.S 0 p y tau ≤ U) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau),
      ∀ x ∈ L, ∀ z : TangentSpace I x,
      g.inner x z z ≤ μ * (F.S.metric (0 - s ^ 2)).inner x z z) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau),
      ∀ x ∈ L, ∀ z : TangentSpace I x,
      (F.S.metric (0 - s ^ 2)).inner x z z ≤
        Λ * g.inner x z z) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau),
      ∀ x ∈ L, ∀ u w : TangentSpace I x,
      Real.sqrt (g.inner x
        (CovariantDerivative.difference (metricCov (F.S.metric (0 - s ^ 2)))
          (metricCov g) x u w)
        (CovariantDerivative.difference (metricCov (F.S.metric (0 - s ^ 2)))
          (metricCov g) x u w)) ≤
        A * Real.sqrt (g.inner x u u) *
          Real.sqrt (g.inner x w w)) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 4
        (F.S.rm04 (0 - s ^ 2) x)) ≤ K₀) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 2
        (hessianSec (I := I) (F.S.connection (0 - s ^ 2))
          (metricCov_smooth (I := I) (F.S.metric (0 - s ^ 2)))
          (F.S.scalar (0 - s ^ 2)) (scalarSmoothOfSolution F.S (0 - s ^ 2)) x)) ≤ C) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 3
        (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (F.S.connection (0 - s ^ 2))
          (F.S.ricci (0 - s ^ 2)) x)) ≤ N) →
    ∀ beta : ℝ → F.M,
      IsGeodesicAt (I := I) g beta 0 → beta 0 ∈ K →
      Real.sqrt (g.inner (beta 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)) ≤ B →
      ∃ phi : ℝ → ℝ, ContDiff ℝ 2 phi ∧
        phi 0 = redLength F.S 0 p (beta 0) tau ∧
        (fun r ↦ redLength F.S 0 p (beta r) tau) ≤ᶠ[𝓝 (0 : ℝ)] phi ∧
        deriv (deriv phi) 0 ≤ D := by
  obtain ⟨D, hD, hsupport⟩ :=
    exists_uniform_redLength_upper_support_second_derivative_bound_on_tails
      (δ := δ) (T := T) (a₀ := 0) (B := B) (K₀ := K₀) (C := C) (N := N) (U := U)
      hδ (Real.sqrt_pos.mpr hδ) hμ hΛ hA
  refine ⟨D, hD, ?_⟩
  intro tau htau E _ _ _ H _ I _ F kappa hF g p K L
  have hhalf : 0 ≤ Real.sqrt tau / 2 := by positivity
  simpa only [max_eq_right hhalf] using
    hsupport tau htau F hF g p K L

theorem exists_uniform_redLength_upper_support_second_derivative_bound_of_reference_norm_bounds
    {tau μ Λ A B K₀ C N U : ℝ} (htau : 0 < tau)
    (hμ : 0 ≤ μ) (hΛ : 0 ≤ Λ) (hA : 0 ≤ A) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
      {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (g : SmoothRiemannianMetric I F.M) (p : F.M) (K L : Set F.M),
    ( ∀ (y : F.M), y ∈ K → ∀ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
      IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioc 0 (Real.sqrt tau)) → alpha 0 = p →
      alpha (Real.sqrt tau) = y →
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) = lCost F.S 0 p y tau →
      alpha '' Icc (Real.sqrt tau / 2) (Real.sqrt tau) ⊆ L) →
    ( ∀ y ∈ K, redLength F.S 0 p y tau ≤ U) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau),
      ∀ x ∈ L, ∀ z : TangentSpace I x,
      g.inner x z z ≤ μ * (F.S.metric (0 - s ^ 2)).inner x z z) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau),
      ∀ x ∈ L, ∀ z : TangentSpace I x,
      (F.S.metric (0 - s ^ 2)).inner x z z ≤
        Λ * g.inner x z z) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau),
      ∀ x ∈ L, ∀ u w : TangentSpace I x,
      Real.sqrt (g.inner x
        (CovariantDerivative.difference (metricCov (F.S.metric (0 - s ^ 2)))
          (metricCov g) x u w)
        (CovariantDerivative.difference (metricCov (F.S.metric (0 - s ^ 2)))
          (metricCov g) x u w)) ≤
        A * Real.sqrt (g.inner x u u) *
          Real.sqrt (g.inner x w w)) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 4
        (F.S.rm04 (0 - s ^ 2) x)) ≤ K₀) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 2
        (hessianSec (I := I) (F.S.connection (0 - s ^ 2))
          (metricCov_smooth (I := I) (F.S.metric (0 - s ^ 2)))
          (F.S.scalar (0 - s ^ 2)) (scalarSmoothOfSolution F.S (0 - s ^ 2)) x)) ≤ C) →
    ( ∀ s ∈ Icc (Real.sqrt tau / 2) (Real.sqrt tau), ∀ x ∈ L,
      Real.sqrt (normSq0S (F.S.metric (0 - s ^ 2)) x 3
        (DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (F.S.connection (0 - s ^ 2))
          (F.S.ricci (0 - s ^ 2)) x)) ≤ N) →
    ∀ beta : ℝ → F.M,
      IsGeodesicAt (I := I) g beta 0 → beta 0 ∈ K →
      Real.sqrt (g.inner (beta 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)) ≤ B →
      ∃ phi : ℝ → ℝ, ContDiff ℝ 2 phi ∧
        phi 0 = redLength F.S 0 p (beta 0) tau ∧
        (fun r ↦ redLength F.S 0 p (beta r) tau) ≤ᶠ[𝓝 (0 : ℝ)] phi ∧
        deriv (deriv phi) 0 ≤ D := by
  obtain ⟨D, hD, hsupport⟩ :=
    exists_uniform_redLength_upper_support_second_derivative_bound_on_time_interval
      (δ := tau) (T := tau) (B := B) (K₀ := K₀) (C := C) (N := N) (U := U)
      htau hμ hΛ hA
  exact ⟨D, hD, hsupport tau ⟨le_rfl, le_rfl⟩⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end AncientReferenceSupportBounds

section PoleEndpointUpperSupport

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

open Filter Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : Analysis.TimeInterval.RealTimeInterval} (F : Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (times : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < times i + b)
  {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

attribute [local instance] Compactness.Foundations.PointedFlowData.topology Compactness.Foundations.PointedFlowData.charted
private local instance : IsManifold I ∞ F.M := F.smooth
private local instance : T2Space F.M := F.t2
private local instance : SigmaCompactSpace F.M := F.sigmaCompact

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem times q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem times q hsigma

omit [I.Boundaryless] in
private theorem source_index_bounds_of_metric_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (S₁ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (S₂ : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (s t : ℝ)
    (heq : S₁.metric s = S₂.metric t) (x : M) {K C N : ℝ}
    (h :
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S₁.metric s) x 4
        (S₁.rm04 s x)) ≤ K ∧
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S₁.metric s) x 2
        (DifferentialGeometry.Geometry.Operator.hessianSec (I := I) (S₁.connection s)
          (metricCov_smooth (I := I) (S₁.metric s))
          (S₁.scalar s) (scalarSmoothOfSolution S₁ s) x)) ≤ C ∧
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S₁.metric s) x 3
        (TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S₁.connection s)
          (S₁.ricci s) x)) ≤ N) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S₂.metric t) x 4
      (S₂.rm04 t x)) ≤ K ∧
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S₂.metric t) x 2
      (DifferentialGeometry.Geometry.Operator.hessianSec (I := I) (S₂.connection t)
        (metricCov_smooth (I := I) (S₂.metric t))
        (S₂.scalar t) (scalarSmoothOfSolution S₂ t) x)) ≤ C ∧
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (S₂.metric t) x 3
      (TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (I := I) 2 (S₂.connection t)
        (S₂.ricci t) x)) ≤ N := by
  dsimp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.connection, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci] at h ⊢
  have hscalar : S₁.scalar s = S₂.scalar t := by
    funext y
    exact congrArg (fun g : SmoothRiemannianMetric I M => metricScalarAt g y) heq
  rw [heq] at h
  simpa only [hscalar] using h

namespace FlowMetricConvergenceData

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowMetricConvergenceData.exists_eventually_poleEndpoint_redLength_upper_support_on_time_interval_of_geodesic_capture
    (Φ : Compactness.Foundations.PointedCGHMaps (I := I) Y P phi)
    (R : SmoothRiemannianMetric I P.M)
    (bf : Compactness.Fields.BumpFamily (I := I) Φ) (hsrc : Compactness.Fields.SourceIsSigmaCompact Φ)
    {δ T : ℝ} (hδ : 1 < δ)
    (co : Compactness.Fields.FlowMetricConvergenceData (I := I) Φ R bf hsrc (1 - T) (-(δ - 1) / 2))
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (Y).D co.gInf)
    (hboundary : BoundarylessManifold I P.M)
    (kappa : ℕ → ℝ) (hF : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {J K : Set P.M} (hK : IsCompact K) (hJK : J ⊆ K)
    {B W : ℝ}
    (hcost : ∀ᶠ k in atTop, ∀ tau ∈ Icc δ T, ∀ y ∈ J,
      @redLength E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p
        (Φ.map (co.φ k) y) tau ≤ W)
    (hcapture : ∀ᶠ k in atTop, ∀ tau ∈ Icc δ T, ∀ y ∈ J, ∀ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
      @IsLRegularizedGeodesicOn E _ _ _ H _ I _ F.M F.topology F.charted F.smooth F.t2
        ((U).term (phi (co.φ k))).S (U).D 0 alpha (Ioc 0 (Real.sqrt tau)) →
      alpha 0 = p → alpha (Real.sqrt tau) = Φ.map (co.φ k) y →
      @lRegularizedAction E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 alpha 0 (Real.sqrt tau) =
        @lCost E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p (Φ.map (co.φ k) y) tau →
      alpha '' Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
        (Real.sqrt tau) ⊆ Φ.map (co.φ k) '' K) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ n : ℕ, ∀ k ≥ n, ∀ tau ∈ Icc δ T, ∀ beta : ℝ → P.M,
      IsGeodesicAt R beta 0 → beta 0 ∈ J →
      Real.sqrt (R.inner (beta 0)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0)) ≤ B →
      ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧
        ψ 0 = @redLength E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p
          (Φ.map (co.φ k) (beta 0)) tau ∧
        (fun r ↦ @redLength E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p
          (Φ.map (co.φ k) (beta r)) tau) ≤ᶠ[𝓝 (0 : ℝ)] ψ ∧
        deriv (deriv ψ) 0 ≤ D := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hwindowRegular : Icc (1 - T) (-(δ - 1) / 2) ⊆ Neck.ancientTimeInterval.regular := by
    intro t ht
    change t < 0
    linarith [ht.2]
  obtain ⟨Λ, A, hΛ, hA, n₁, href⟩ :=
    Compactness.Fields.FlowMetricConvergenceData.exists_eventually_source_reference_metric_bounds
      Φ R bf hsrc co hG hwindowRegular hK
  obtain ⟨K₀, C, N, _hK₀, _hC, _hN, n₂, hcoeff⟩ :=
    Compactness.Fields.FlowMetricConvergenceData.exists_eventually_source_index_norm_bounds_on_time_interval
      Φ R bf hsrc co hG hwindowRegular hboundary hK
  obtain ⟨n₃, hcost⟩ := eventually_atTop.mp hcost
  obtain ⟨n₄, hcapture⟩ := eventually_atTop.mp hcapture
  obtain ⟨D, hD, hsupport⟩ :=
    exists_uniform_redLength_upper_support_second_derivative_bound_on_tails
      (δ := δ) (T := T) (a₀ := Real.sqrt ((1 + δ) / 2))
      (μ := Λ) (Λ := Λ) (A := A) (B := B) (K₀ := K₀)
      (C := C) (N := N) («U» := W) (zero_lt_one.trans hδ)
      (Real.sqrt_midpoint_one_lt hδ) (zero_le_one.trans hΛ)
      (zero_le_one.trans hΛ) hA.le
  refine ⟨D, hD, max (max n₁ n₂) (max n₃ n₄), ?_⟩
  intro k hk tau htau beta hbeta hbetaJ hspeed
  have hk₁ : n₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk₂ : n₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk₃ : n₃ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk₄ : n₄ ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨h, V, hKV, hVs, hisometry, hmetric, hconnection⟩ := href k hk₁
  have hbetaV : beta 0 ∈ V := hKV (hJK hbetaJ)
  have hlocal : IsLocalDiffeomorphOn I I ∞ (Φ.map (co.φ k)) V := by
    intro x
    exact (Φ.partialDiffeomorph (co.φ k)).isLocalDiffeomorphAt I I ∞ (hVs x.2)
  have hmapGeo := Geodesic.Naturality.LocalIsometry.isGeodesicAt_map_of_local_isometry_on R h V.isOpen hlocal
    hisometry hbetaV hbeta
  have hvelocity : DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r ↦ Φ.map (co.φ k) (beta r)) 0 =
      mfderiv I I (Φ.map (co.φ k)) (beta 0) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta 0) := by
    exact mfderiv_comp_apply 0 ((hlocal ⟨beta 0, hbetaV⟩).mdifferentiableAt (by simp))
      ((DifferentialGeometry.Geometry.contMDiffAt_of_isGeodesicAt hbeta).mdifferentiableAt
        (by simp)) 1
  have hmapSpeed : Real.sqrt (h.inner (Φ.map (co.φ k) (beta 0))
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r ↦ Φ.map (co.φ k) (beta r)) 0)
      (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun r ↦ Φ.map (co.φ k) (beta r)) 0)) ≤ B := by
    rw [hvelocity, ← hisometry (beta 0) hbetaV]
    exact hspeed
  have hclock (s : ℝ)
      (hs : s ∈ Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
        (Real.sqrt tau)) :
      1 - s ^ 2 ∈ Icc (1 - T) (-(δ - 1) / 2) :=
    Real.one_sub_sq_mem_Icc_of_mem_tail hδ htau hs
  have hshift (s : ℝ) :
      ((Y).term (phi (co.φ k))).S.metric (1 - s ^ 2) =
        ((U).term (phi (co.φ k))).S.metric (0 - s ^ 2) := by
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift]
    congr 1
    ring
  have hcaptureMap : ∀ z ∈ Φ.map (co.φ k) '' J,
      ∀ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha →
      @IsLRegularizedGeodesicOn E _ _ _ H _ I _ F.M F.topology F.charted F.smooth F.t2
        ((U).term (phi (co.φ k))).S (U).D 0 alpha (Ioc 0 (Real.sqrt tau)) →
      alpha 0 = p → alpha (Real.sqrt tau) = z →
      @lRegularizedAction E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 alpha 0 (Real.sqrt tau) =
        @lCost E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p z tau →
      alpha '' Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
        (Real.sqrt tau) ⊆ Φ.map (co.φ k) '' K := by
    rintro z ⟨y, hy, rfl⟩ alpha halpha hgeo hstart hend hact
    exact hcapture k hk₄ tau htau y hy alpha halpha hgeo hstart hend hact
  have hcostMap : ∀ z ∈ Φ.map (co.φ k) '' J,
      @redLength E _ _ _ H _ I F.M F.topology F.charted F.smooth
        ((U).term (phi (co.φ k))).S 0 p z tau ≤ W := by
    rintro z ⟨y, hy, rfl⟩
    exact hcost k hk₃ tau htau y hy
  have hreference : ∀ s ∈ Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
      (Real.sqrt tau), ∀ x ∈ Φ.map (co.φ k) '' K,
      ∀ z : TangentSpace I x,
      h.inner x z z ≤ Λ * (((U).term (phi (co.φ k))).S.metric (0 - s ^ 2)).inner x z z := by
    intro s hs x hx z
    have hlower := ((hmetric (1 - s ^ 2) (hclock s hs)).2 x hx z).1
    rw [hshift s] at hlower
    have hscaled := mul_le_mul_of_nonneg_left hlower (zero_le_one.trans hΛ)
    simp only [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le hΛ)),
      one_mul] at hscaled
    exact hscaled
  have hupper : ∀ s ∈ Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
      (Real.sqrt tau), ∀ x ∈ Φ.map (co.φ k) '' K,
      ∀ z : TangentSpace I x,
      (((U).term (phi (co.φ k))).S.metric (0 - s ^ 2)).inner x z z ≤ Λ * h.inner x z z := by
    intro s hs x hx z
    have hh := ((hmetric (1 - s ^ 2) (hclock s hs)).2 x hx z).2
    rw [hshift s] at hh
    exact hh
  have hconnectionMap : ∀ s ∈ Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
      (Real.sqrt tau), ∀ x ∈ Φ.map (co.φ k) '' K,
      ∀ u w : TangentSpace I x,
      Real.sqrt (h.inner x
        (CovariantDerivative.difference
          (metricCov (((U).term (phi (co.φ k))).S.metric (0 - s ^ 2))) (metricCov h) x u w)
        (CovariantDerivative.difference
          (metricCov (((U).term (phi (co.φ k))).S.metric (0 - s ^ 2))) (metricCov h) x u w)) ≤
        A * Real.sqrt (h.inner x u u) * Real.sqrt (h.inner x w w) := by
    rintro s hs x ⟨y, hy, rfl⟩ u w
    have hh := hconnection (1 - s ^ 2) (hclock s hs) y hy u w
    rw [hshift s] at hh
    exact hh
  have hindex (s : ℝ)
      (hs : s ∈ Icc (max (Real.sqrt ((1 + δ) / 2)) (Real.sqrt tau / 2))
        (Real.sqrt tau)) (x : F.M) (hx : x ∈ Φ.map (co.φ k) '' K) :=
    source_index_bounds_of_metric_eq
      (((Y).term (phi (co.φ k))).S) (((U).term (phi (co.φ k))).S)
      (1 - s ^ 2) (0 - s ^ 2) (hshift s) x
      (hcoeff k hk₂ (1 - s ^ 2) (hclock s hs) x hx)
  exact hsupport tau htau ((U).term (phi (co.φ k))) (hF (phi (co.φ k)))
    h p (Φ.map (co.φ k) '' J) (Φ.map (co.φ k) '' K)
    hcaptureMap hcostMap
    hreference
    hupper
    hconnectionMap
    (fun s hs x hx ↦ (hindex s hs x hx).1)
    (fun s hs x hx ↦ (hindex s hs x hx).2.1)
    (fun s hs x hx ↦ (hindex s hs x hx).2.2)
    (fun r ↦ Φ.map (co.φ k) (beta r)) hmapGeo ⟨beta 0, hbetaJ, rfl⟩ hmapSpeed

end FlowMetricConvergenceData

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions

end PoleEndpointUpperSupport


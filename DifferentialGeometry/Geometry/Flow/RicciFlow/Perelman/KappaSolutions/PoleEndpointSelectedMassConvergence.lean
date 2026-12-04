module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.GaussianTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MeasureConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedDensityMeasurability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthTimeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostTwoPoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Filter.Prod
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure

@[expose] public section

section

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointDensityConvergence.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointDensityConvergence.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointDensityConvergence.instIsManifoldM : IsManifold I ∞ F.M := F.smooth

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem HalfLineMetricConvergenceData.tendstoLocallyUniformly_poleEndpoint_redDensity
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (p : F.M) (t : ℝ) (ell : P.M → ℝ) (hell : Continuous ell)
    (hconv : TendstoLocallyUniformly
      (fun k y => redLength ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) y) (1 - t)) ell atTop) :
    TendstoLocallyUniformly
      (fun k y => redDensity ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) y) (1 - t))
      (fun y => Real.exp (-ell y -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) atTop := by
  let f : ℝ → ℝ := fun r => Real.exp (-r -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
    ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have hf : Continuous f := by dsimp only [f]; fun_prop
  rw [tendstoLocallyUniformly_iff_forall_tendsto] at hconv ⊢
  intro x
  have hleft : Tendsto (fun z : ℕ × P.M => ell z.2) (atTop ×ˢ 𝓝 x) (𝓝 (ell x)) :=
    hell.continuousAt.tendsto.comp tendsto_snd
  have hright : Tendsto
      (fun z : ℕ × P.M => redLength ((U).term (phi (co.φ z.1))).S 0 p
        (Phi.map (co.φ z.1) z.2) (1 - t)) (atTop ×ˢ 𝓝 x) (𝓝 (ell x)) :=
    hleft.congr_uniformity (hconv x)
  have hpair := (hf.continuousAt.tendsto.comp hleft).prodMk_nhds
    (hf.continuousAt.tendsto.comp hright)
  simpa only [f, redDensity, Function.comp_def] using
    hpair.mono_right (nhds_le_uniformity (f (ell x)))

end DifferentialGeometry.CheegerGromovCompactness

end

end

section

noncomputable section

open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Integral.Measure
open scoped ContDiff _root_.Manifold ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance AncientReducedDensityTails.tailTopology : TopologicalSpace F.M := F.topology
local instance AncientReducedDensityTails.tailCharted : ChartedSpace H F.M := F.charted
local instance AncientReducedDensityTails.tailSmooth : IsManifold I ∞ F.M := F.smooth
local instance AncientReducedDensityTails.tailT2 : T2Space F.M := F.t2
local instance AncientReducedDensityTails.tailSigma : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem ancient_redDensity_tail_le_of_redLength_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau B : ℝ} (htau : 0 < tau)
    (hq : redLength F.S 0 p q tau ≤ B) (N : ℕ) :
    (∫⁻ x in {x : F.M | (N : ℝ) ≤
        (riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x).toReal},
      ENNReal.ofReal (redDensity F.S 0 p x tau)
        ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-tau))) ≤
    ENNReal.ofReal (Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) *
      (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
        ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
        gaussianTail (Module.finrank ℝ E)
          ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) N) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
    exact ⟨Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.base.metric t) x (by norm_num : 0 < 4) (F.S.base.rm04 t x) hx⟩
  let _ : ConnectedSpace F.M := hF.connected
  let g := F.S.base.metric (-tau)
  have htime : -tau ∈ ancientTimeInterval.carrier := by
    change -tau ≤ 0
    exact neg_nonpos.mpr htau.le
  have hcomplete : RiemannianMetricComplete (I := I) g := ⟨hF.complete (-tau) htime⟩
  have hRic : RicciBoundedBelow (I := I) g 0 := by
    intro x v
    rw [zero_mul, ← metricRicciAt_apply_eq_ricciTensor]
    apply metricRicciAt_nonnegative_of_curvatureOperator_nonnegative
    apply (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
      (F.S.base.metric (-tau)) x).mpr
    intro n c a b
    simpa only [SolutionFamily.rm04, metricRm04StandardAt_apply, metricRm04_apply] using
      hF.nonnegativeCurvatureOperator (-tau) htime x n c a b
  have hdecay : 0 < (1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau := by
    positivity
  have hlower (x : F.M) :
      ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) *
        (riemannianEDistOf (I := I) g q x).toReal ^ 2 - (1 + B) ≤
      redLength F.S 0 p x tau := by
    have h := ancient_reducedCost_two_point_between F hF p q x htau
    change _ - 1 - redLength F.S 0 p q tau ≤ redLength F.S 0 p x tau at h
    dsimp only [g]
    rw [div_mul_eq_mul_div, sub_add_eq_sub_sub]
    exact (sub_le_sub_left hq _).trans h
  have hdensity (x : F.M) : redDensity F.S 0 p x tau =
      Real.exp (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) *
      Real.exp (-redLength F.S 0 p x tau) := by
    rw [redDensity, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hdensity]
  exact lintegral_exp_neg_le_gaussianTail_of_quadratic_lower_bound
    g hcomplete hRic q hdecay (Real.exp_nonneg _) hlower N

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

noncomputable section

open Filter Set MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Integral.Measure
open scoped ContDiff _root_.Manifold ENNReal Topology

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance uniformTailTopology
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    TopologicalSpace F.M := F.topology
local instance uniformTailCharted
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    ChartedSpace H F.M := F.charted
local instance uniformTailSmooth
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    IsManifold I ∞ F.M := F.smooth
local instance uniformTailT2
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) : T2Space F.M := F.t2
local instance uniformTailSigma
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    SigmaCompactSpace F.M := F.sigmaCompact
private local instance uniformTailMeasurable
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    MeasurableSpace F.M := borel F.M
private local instance uniformTailBorel
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    BorelSpace F.M := ⟨rfl⟩

theorem exists_uniform_ancient_redDensity_tail_bound
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval),
      ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (p q : F.M) {tau : ℝ}, tau ∈ Icc a b → redLength F.S 0 p q tau ≤ B →
      (∫⁻ x in {x : F.M | (N : ℝ) ≤
          (riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x).toReal},
        ENNReal.ofReal (redDensity F.S 0 p x tau)
          ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-tau))) < ε := by
  let c : ℝ := 1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb : 0 < b := lt_of_lt_of_le ha hab
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) *
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹))
  have hC : C ≠ (⊤ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (measure_ne_top volume.toSphere univ) ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun N => C * gaussianTail (Module.finrank ℝ E) (c / b) N)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (tendsto_gaussianTail (Module.finrank ℝ E) (div_pos hc hb)) (Or.inr hC)
  obtain ⟨N, hN⟩ := (hlim.eventually (Iio_mem_nhds hε)).exists
  refine ⟨N, ?_⟩
  intro F kappa hF p q tau htau hq
  have htau0 : 0 < tau := lt_of_lt_of_le ha htau.1
  have hpref :
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) ≤
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_right
    exact mul_le_mul_of_nonpos_left (Real.log_le_log ha htau.1)
      (neg_nonpos.mpr (by positivity))
  have htail : gaussianTail (Module.finrank ℝ E) (c / tau) N ≤
      gaussianTail (Module.finrank ℝ E) (c / b) N :=
    antitone_gaussianTail_decay _ _ (div_le_div_of_nonneg_left hc.le htau0 htau.2)
  apply lt_of_le_of_lt (ancient_redDensity_tail_le_of_redLength_le F hF p q htau0 hq N)
  apply lt_of_le_of_lt _ hN
  dsimp only [C, c] at *
  simpa only [mul_assoc] using mul_le_mul' hpref (mul_le_mul_right htail
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section


noncomputable section

open Set MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped ContDiff _root_.Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open CanonicalNeighborhood

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance AncientReducedDensityTails.closedBallTailTopology
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    TopologicalSpace F.M := F.topology
local instance AncientReducedDensityTails.closedBallTailCharted
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    ChartedSpace H F.M := F.charted
local instance AncientReducedDensityTails.closedBallTailSmooth
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    IsManifold I ∞ F.M := F.smooth
local instance AncientReducedDensityTails.closedBallTailT2
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    T2Space F.M := F.t2
local instance AncientReducedDensityTails.closedBallTailSigma
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    SigmaCompactSpace F.M := F.sigmaCompact
private local instance closedBallTailMeasurable
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    MeasurableSpace F.M := borel F.M
private local instance closedBallTailBorel
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) :
    BorelSpace F.M := ⟨rfl⟩

theorem exists_uniform_ancient_redDensity_closedBall_compl_bound
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval),
      ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
      ∀ (p q : F.M) {tau : ℝ}, tau ∈ Icc a b → redLength F.S 0 p q tau ≤ B →
      (∫⁻ x in (riemannianClosedBallOf (I := I) (F.S.base.metric (-tau)) q (N : ℝ))ᶜ,
        ENNReal.ofReal (redDensity F.S 0 p x tau)
          ∂riemannianVolumeMeasure (I := I) (M := F.M) (F.S.base.metric (-tau))) < ε := by
  obtain ⟨N, hN⟩ := exists_uniform_ancient_redDensity_tail_bound
    (I := I) (B := B) ha hab hε
  refine ⟨N, ?_⟩
  intro F kappa hF p q tau htau hq
  let _ : ConnectedSpace F.M := hF.connected
  have hsubset :
      (riemannianClosedBallOf (I := I) (F.S.base.metric (-tau)) q (N : ℝ))ᶜ ⊆
        {x : F.M | (N : ℝ) ≤
          (riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x).toReal} := by
    intro x hx
    change ¬ riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x ≤
      ENNReal.ofReal (N : ℝ) at hx
    change (N : ℝ) ≤
      (riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x).toReal
    by_contra hsmall
    have hsmall' :
        (riemannianEDistOf (I := I) (F.S.base.metric (-tau)) q x).toReal < (N : ℝ) :=
      lt_of_not_ge hsmall
    have hfinite := riemannianEDistOf_ne_top (I := I) (F.S.base.metric (-tau)) q x
    exact hx ((ENNReal.ofReal_toReal hfinite).symm.trans_le
      (ENNReal.ofReal_le_ofReal hsmall'.le))
  exact (lintegral_mono_set hsubset).trans_lt (hN F hF p q htau hq)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section


noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory Set
open CanonicalNeighborhood
open DifferentialGeometry.Analysis.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

theorem ancient_redVolume_le_of_redLength_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p q : F.M) {tau B : ℝ} (htau : 0 < tau)
    (hq : redLength F.S 0 p q tau ≤ B) :
    redVolume F.S 0 p tau ≤
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) *
        (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
          ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
          gaussianTail (Module.finrank ℝ E)
            ((1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)) / tau) 0) := by
  have h := ancient_redDensity_tail_le_of_redLength_le F hF p q htau hq 0
  simpa only [redVolume, zero_sub, Nat.cast_zero, ENNReal.toReal_nonneg,
    Set.ofPred_true, Measure.restrict_univ] using h

omit F in
theorem exists_uniform_ancient_redVolume_bound
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval),
        ∀ {kappa : ℝ}, IsAncientKappaSolution kappa F →
        ∀ (p q : F.M) {tau : ℝ}, tau ∈ Icc a b →
          redLength F.S 0 p q tau ≤ B → redVolume F.S 0 p tau ≤ C := by
  let c : ℝ := 1 / (576 * ((Module.finrank ℝ E : ℝ) + 1) ^ 2)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hb : 0 < b := ha.trans_le hab
  let C : ℝ≥0∞ := ENNReal.ofReal (Real.exp
      (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
        ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) *
    (((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)) *
      gaussianTail (Module.finrank ℝ E) (c / b) 0)
  have hseries : gaussianTail (Module.finrank ℝ E) (c / b) 0 < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    simpa only [gaussianTail, Nat.add_zero] using
      (summable_gaussianShell (Module.finrank ℝ E) (div_pos hc hb)).tsum_ofReal_ne_top
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (measure_lt_top volume.toSphere univ) ENNReal.ofReal_lt_top)
        hseries)
  refine ⟨C, hC, ?_⟩
  intro F kappa hF p q tau htau hq
  have htau0 : 0 < tau := ha.trans_le htau.1
  have hpref :
      ENNReal.ofReal (Real.exp
        (-((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) ≤
        ENNReal.ofReal (Real.exp
          (-((Module.finrank ℝ E : ℝ) / 2) * Real.log a -
            ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)) * Real.exp (1 + B)) := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    apply sub_le_sub_right
    exact mul_le_mul_of_nonpos_left (Real.log_le_log ha htau.1)
      (neg_nonpos.mpr (by positivity))
  have htail : gaussianTail (Module.finrank ℝ E) (c / tau) 0 ≤
      gaussianTail (Module.finrank ℝ E) (c / b) 0 :=
    antitone_gaussianTail_decay _ _ (div_le_div_of_nonneg_left hc.le htau0 htau.2)
  apply (ancient_redVolume_le_of_redLength_le F hF p q htau0 hq).trans
  dsimp only [C, c] at *
  exact mul_le_mul' hpref (mul_le_mul_right htail
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ *
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ)⁻¹)))

theorem ancient_redDensityMeasure_isFiniteMeasure
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    IsFiniteMeasure (redDensityMeasure F.S 0 p tau) := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_ancient_redVolume_bound (I := I)
    (B := redLength F.S 0 p p tau) htau le_rfl
  constructor
  rw [redDensityMeasure_univ]
  exact (hbound F hF p p ⟨le_rfl, le_rfl⟩ le_rfl).trans_lt hC

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)

local instance endpointTailTopology : TopologicalSpace F.M := F.topology
local instance endpointTailCharted : ChartedSpace H F.M := F.charted
local instance endpointTailSmooth : IsManifold I ∞ F.M := F.smooth
local instance endpointTailSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance endpointTailT2 : T2Space F.M := F.t2
private local instance endpointTailMeasurable : MeasurableSpace F.M := borel F.M
private local instance endpointTailBorel : BorelSpace F.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem exists_uniform_poleEndpoint_redDensity_ball_tail
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    {t : ℝ} (ht : t ≤ 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ i,
      (∫⁻ y in (riemannianClosedBallOf (I := I) (M := F.M)
          (((Y).term i).S.base.metric t) (q i) r)ᶜ,
        ENNReal.ofReal (redDensity ((U).term i).S 0 p y (1 - t))
          ∂riemannianVolumeMeasure (I := I) (M := F.M)
            (((Y).term i).S.base.metric t)) < ε := by
  have hlag : 0 < 1 - t := sub_pos.mpr (ht.trans_lt zero_lt_one)
  let C : ℝ := max ((1 - t) ^ 2) ((1 / (1 - t)) ^ 2)
  have hC : 0 ≤ C := (sq_nonneg (1 - t)).trans (le_max_left _ _)
  have hcost (i : ℕ) : redLength ((U).term i).S 0 p (q i) (1 - t) ≤ C * A := by
    have hratio := ancient_redLength_le_mul_time_ratio ((U).term i) (hancient i)
      p (q i) zero_lt_one hlag
    simp only [div_one] at hratio
    exact hratio.trans (mul_le_mul_of_nonneg_left (hbase i) hC)
  obtain ⟨N, hN⟩ := exists_uniform_ancient_redDensity_closedBall_compl_bound
    (I := I) (a := 1 - t) (b := 1 - t) (B := C * A) hlag le_rfl hε
  refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
  intro i
  have htail := hN ((U).term i) (hancient i) p (q i) ⟨le_rfl, le_rfl⟩ (hcost i)
  have htime : t - 1 = -(1 - t) := by ring
  have hmetric : (((Y).term i).S.base.metric t) =
      (((U).term i).S.base.metric (-(1 - t))) :=
    (poleEndpointRescaledFlowSeq_metric_eq_shift
      F hcar hreg b hbmem tau q hsigma i t).trans
      (congrArg (((U).term i).S.base.metric) htime)
  let tail (g : SmoothRiemannianMetric I F.M) : ℝ≥0∞ :=
    ∫⁻ y in (riemannianClosedBallOf (I := I) (M := F.M) g (q i) (N : ℝ))ᶜ,
      ENNReal.ofReal (redDensity ((U).term i).S 0 p y (1 - t))
        ∂riemannianVolumeMeasure (I := I) (M := F.M) g
  exact (congrArg tail hmetric).trans_lt htail

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance endpointSourceTailTopology : TopologicalSpace F.M := F.topology
local instance endpointSourceTailCharted : ChartedSpace H F.M := F.charted
local instance endpointSourceTailSmooth : IsManifold I ∞ F.M := F.smooth
local instance endpointSourceTailSigma : SigmaCompactSpace F.M := F.sigmaCompact
local instance endpointSourceTailT2 : T2Space F.M := F.t2
private local instance endpointSourceTailMeasurable : MeasurableSpace F.M := borel F.M
private local instance endpointSourceTailBorel : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem HalfLineMetricConvergenceData.exists_poleEndpoint_redDensity_ball_tail
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    {t : ℝ} (ht : t ≤ 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ k in atTop,
      (∫⁻ y in (riemannianClosedBallOf (I := I) (M := F.M)
          (((Y).term (phi (co.φ k))).S.base.metric t)
          (Phi.map (co.φ k) P.basepoint) r)ᶜ,
        ENNReal.ofReal (redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t))
          ∂riemannianVolumeMeasure (I := I) (M := ((Y).term (phi (co.φ k))).M)
            (((Y).term (phi (co.φ k))).S.base.metric t)) < ε := by
  obtain ⟨r, hr, htail⟩ := exists_uniform_poleEndpoint_redDensity_ball_tail
    F hcar hreg b hbmem tau q hsigma kappa hancient p hbase ht hε
  refine ⟨r, hr, Filter.Eventually.of_forall ?_⟩
  intro k
  have hcenter : Phi.map (co.φ k) P.basepoint = q (phi (co.φ k)) :=
    Phi.basepoint_map (co.φ k)
  rw [hcenter]
  exact htail (phi (co.φ k))

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointMassConvergence.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointMassConvergence.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointMassConvergence.instIsManifoldM : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointMassConvergence.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointMassConvergence.instT2SpaceM_2 : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem HalfLineMetricConvergenceData.tendsto_poleEndpoint_redVolume
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : MetricComplete (I := I)
      ({ P with metric := co.gInf t } : PointedRiemannianManifold (I := I)))
    (densityLim : P.M → ℝ)
    (hDensityLim : Continuous densityLim)
    (hconv : TendstoLocallyUniformly
      (fun k y => redDensity ((U).term (phi (co.φ k))).S 0 p
        (Phi.map (co.φ k) y) (1 - t)) densityLim atTop) :
    (∫⁻ y, ENNReal.ofReal (densityLim y)
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) < ⊤ ∧
      Tendsto (fun k => redVolume ((U).term (phi (co.φ k))).S 0 p (1 - t)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (densityLim y)
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    obtain ⟨s, _, x, hx⟩ := (hancient 0).notFlat
    exact Tensor0SBundle.finrank_ne_zero_of_normSq0S_ne_zero
      (((U).term 0).S.base.metric s) x (by norm_num : 0 < 4)
      (((U).term 0).S.base.rm04 s x) hx⟩
  have hlag : 0 < 1 - t := sub_pos.mpr (ht.trans_lt zero_lt_one)
  have hDensity (k : ℕ) : Measurable (fun y : F.M =>
      redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t)) :=
    ancient_measurable_redDensity ((U).term (phi (co.φ k)))
      (hancient (phi (co.φ k))) le_rfl hlag p
  let K : ℝ := max ((1 - t) ^ 2) ((1 / (1 - t)) ^ 2)
  have hK : 0 ≤ K := (sq_nonneg (1 - t)).trans (le_max_left _ _)
  have hcost (i : ℕ) : redLength ((U).term i).S 0 p (q i) (1 - t) ≤ K * A := by
    have hratio := ancient_redLength_le_mul_time_ratio ((U).term i) (hancient i)
      p (q i) zero_lt_one hlag
    simp only [div_one] at hratio
    exact hratio.trans (mul_le_mul_of_nonneg_left (hbase i) hK)
  obtain ⟨C, hC, hbound⟩ := exists_uniform_ancient_redVolume_bound
    (I := I) (a := 1 - t) (b := 1 - t) (B := K * A) hlag le_rfl
  have hmass (i : ℕ) :
      (∫⁻ y : ((Y).term i).M, ENNReal.ofReal (redDensity ((U).term i).S 0 p y (1 - t))
        ∂riemannianVolumeMeasure (I := I) (M := ((Y).term i).M)
          (((Y).term i).S.base.metric t)) =
      redVolume ((U).term i).S 0 p (1 - t) := by
    unfold redVolume
    have htime : (0 : ℝ) - (1 - t) = t - 1 := by
      simp only [zero_sub, neg_sub]
    rw [poleEndpointRescaledFlowSeq_metric_eq_shift, htime]
    rfl
  have hmain := HalfLineMetricConvergenceData.tendsto_lintegral_density_of_ball_tails
    Phi co ht hcomplete P.basepoint
    (fun k y => redDensity ((U).term (phi (co.φ k))).S 0 p y (1 - t))
    densityLim hDensity hDensityLim hconv hC
    (fun k => (hmass (phi (co.φ k))).le.trans
      (hbound ((U).term (phi (co.φ k))) (hancient (phi (co.φ k)))
        p (q (phi (co.φ k))) ⟨le_rfl, le_rfl⟩ (hcost (phi (co.φ k)))))
    (fun ε hε => HalfLineMetricConvergenceData.exists_poleEndpoint_redDensity_ball_tail
      F hcar hreg b hbmem tau q hsigma Phi co kappa hancient p hbase ht hε)
  refine ⟨hmain.1.trans_lt hC, ?_⟩
  exact hmain.2.congr' (Eventually.of_forall fun k => hmass (phi (co.φ k)))

end DifferentialGeometry.CheegerGromovCompactness

end

noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {D : RealTimeInterval} (F : PointedFlowData.{u, uE, uH} (I := I) D)
  (hcar : D.carrier = Iic 0) (hreg : D.regular = Iio 0)
  (b : ℝ) (hbmem : b ∈ D.carrier) (tau : ℕ → ℝ) (q : ℕ → F.M)
  (hsigma : ∀ i, 0 < tau i + b)
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

local instance PoleEndpointSelectedMassConvergence.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance PoleEndpointSelectedMassConvergence.instChartedSpaceM : ChartedSpace H F.M := F.charted
local instance PoleEndpointSelectedMassConvergence.instIsManifoldM : IsManifold I ∞ F.M := F.smooth
local instance PoleEndpointSelectedMassConvergence.instSigmaCompactSpaceM_2 : SigmaCompactSpace F.M := F.sigmaCompact
local instance PoleEndpointSelectedMassConvergence.instT2SpaceM_2 : T2Space F.M := F.t2
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩

local notation "U" => poleRescaledFlowSeq F hcar hreg b hbmem tau q hsigma
local notation "Y" => poleEndpointRescaledFlowSeq F hcar hreg b hbmem tau q hsigma

theorem HalfLineMetricConvergenceData.tendsto_poleEndpoint_redVolume_of_redLength
    (Phi : PointedCGHMaps Y P phi) {R : SmoothRiemannianMetric I P.M}
    {bf : BumpFamily Phi} {hsrc : SourceIsSigmaCompact Phi} {htgt : TargetIsSigmaCompact Phi}
    (co : HalfLineMetricConvergenceData Phi R bf hsrc htgt)
    (kappa : ℕ → ℝ) (hancient : ∀ i, IsAncientKappaSolution (kappa i) ((U).term i))
    (p : F.M) {A : ℝ}
    (hbase : ∀ i, redLength ((U).term i).S 0 p (q i) 1 ≤ A)
    (psi : ℕ → ℕ) (hpsi : StrictMono psi) (ell : C(P.M × Ici (1 : ℝ), ℝ))
    (hconv : TendstoLocallyUniformly
      (fun k (z : P.M × Ici (1 : ℝ)) =>
        redLength ((U).term (phi (co.φ (psi k)))).S 0 p
          (Phi.map (co.φ (psi k)) z.1) z.2) ell atTop)
    {t : ℝ} (ht : t ≤ 0)
    (hcomplete : MetricComplete (I := I)
      ({ P with metric := co.gInf t } : PointedRiemannianManifold (I := I))) :
    let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
    (∫⁻ y, ENNReal.ofReal (Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) < ⊤ ∧
      Tendsto (fun k => redVolume ((U).term (phi (co.φ (psi k)))).S 0 p (1 - t)) atTop
        (𝓝 (∫⁻ y, ENNReal.ofReal (Real.exp (-ell (y, lag) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
          ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  dsimp only
  let lag : Ici (1 : ℝ) := ⟨1 - t, by change 1 ≤ 1 - t; linarith⟩
  let co' := co.compSubseq Phi psi hpsi
  have hslice : Continuous (fun y : P.M => (y, lag)) :=
    continuous_id.prodMk continuous_const
  have hell : Continuous (fun y : P.M => ell (y, lag)) := ell.continuous.comp hslice
  have hcost : TendstoLocallyUniformly
      (fun k y => redLength ((U).term (phi (co'.φ k))).S 0 p
        (Phi.map (co'.φ k) y) (1 - t)) (fun y => ell (y, lag)) atTop := by
    simpa only [Function.comp_def, co', HalfLineMetricConvergenceData.compSubseq, lag]
      using hconv.comp (fun y : P.M => (y, lag)) hslice
  have hdensity := HalfLineMetricConvergenceData.tendstoLocallyUniformly_poleEndpoint_redDensity
    F hcar hreg b hbmem tau q hsigma Phi co' p t (fun y => ell (y, lag)) hell hcost
  have hcontinuous : Continuous (fun y : P.M => Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) :=
    Real.continuous_exp.comp ((hell.neg.sub continuous_const).sub continuous_const)
  have hmain := HalfLineMetricConvergenceData.tendsto_poleEndpoint_redVolume
    F hcar hreg b hbmem tau q hsigma Phi co' kappa hancient p hbase ht hcomplete
    (fun y => Real.exp (-ell (y, lag) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (1 - t) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) hcontinuous hdensity
  simpa only [co', HalfLineMetricConvergenceData.compSubseq, Function.comp_apply, lag] using hmain

end DifferentialGeometry.CheegerGromovCompactness

end

module
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TerminalJointSpatialJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CarrierRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalEnergy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Minimizer.Existence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open CanonicalNeighborhood

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem solution_chartGramOp_spatial_fderiv_continuousOn_closed
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (S.family D) p (z.1, y)) z.2)
      (Icc c b ×ˢ (extChartAt I p).target) := by
  exact DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp_spatial_fderiv_continuousOn (S.family D) p (fun _ hz => hz.2)
    (Evolution.Metric.solution_chartGram_jets_continuousOn_closed S hS hac hcb hslab hreg p 1)

end DifferentialGeometry.RicciFlow.Perelman

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set Filter
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem solution_chartGramOp_spatial_fderiv_continuousOn_carrier
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => DifferentialGeometry.Geometry.Operator.Family.Gram.chartGramOp (S.family D) p (z.1, y)) z.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  have ht1 : t - 1 < b := (sub_lt_self t (by norm_num : (0 : ℝ) < 1)).trans_le ht
  have hslab : Icc (t - 2) b ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ hz => hz.2
  have hreg : Ioo (t - 2) b ⊆ D.regular := by
    rw [hregular]
    exact fun _ hz => hz.2
  have hc := solution_chartGramOp_spatial_fderiv_continuousOn_closed S hS
    (a := t - 2) (c := t - 1) (b := b) (by linarith) ht1 hslab hreg p
  have hmem : (t, x) ∈ Icc (t - 1) b ×ˢ (extChartAt I p).target :=
    ⟨⟨by linarith, ht⟩, hx⟩
  refine (hc (t, x) hmem).mono_of_mem_nhdsWithin ?_
  have htend : Tendsto (fun z : ℝ × E => z.1)
      (𝓝[Iic b ×ˢ (extChartAt I p).target] (t, x)) (𝓝 t) :=
    continuous_fst.continuousAt.continuousWithinAt
  have hlow : ∀ᶠ z : ℝ × E in 𝓝[Iic b ×ˢ (extChartAt I p).target] (t, x),
      t - 1 < z.1 := htend.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hlow, self_mem_nhdsWithin] with z hz hzmem
  exact ⟨⟨hz.le, hzmem.1⟩, hzmem.2⟩

end DifferentialGeometry.RicciFlow.Perelman

end
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open Filter Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance minimizingSequenceTopology : TopologicalSpace F.M := F.topology
local instance minimizingSequenceCharted : ChartedSpace H F.M := F.charted
local instance minimizingSequenceSmooth : IsManifold I ∞ F.M := F.smooth
local instance minimizingSequenceT2 : T2Space F.M := F.t2
local instance minimizingSequenceSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_tendstoUniformly_minimizing_sequence_of_ancient
    [I.Boundaryless]
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    letI : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
    letI : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
    ∃ (beta : ℕ → ℝ → F.M) (gamma : ℝ → F.M) (K : Set F.M),
      (∀ n, ContMDiff 𝓘(ℝ, ℝ) I 1 (beta n)) ∧
      (∀ n, beta n 0 = x) ∧ (∀ n, beta n (Real.sqrt tau) = y) ∧
      Antitone (fun n => lRegularizedAction F.S 0 (beta n) 0 (Real.sqrt tau)) ∧
      Tendsto (fun n => lRegularizedAction F.S 0 (beta n) 0 (Real.sqrt tau)) atTop
        (𝓝 (lCost F.S 0 x y tau)) ∧
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      IsCompact K ∧ (∀ n, beta n '' Icc 0 (Real.sqrt tau) ⊆ K) ∧
      gamma '' Icc 0 (Real.sqrt tau) ⊆ K ∧
      TendstoUniformly (fun n (s : Icc 0 (Real.sqrt tau)) => beta n s.1)
        (fun s => gamma s.1) atTop := by
  classical
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  let : ConnectedSpace F.M := hF.connected
  let costs : Set ℝ := {r | ∃ alpha : ℝ → F.M,
    ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧ alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      lLength F.S 0 (squareRootReparametrization alpha) 0 tau = r}
  obtain ⟨alpha0, halpha0, h0a, h0b, _⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected F.S 0 x y tau htau
      (lCost F.S 0 x y tau + 1) (by linarith)
  have hcosts : costs.Nonempty :=
    ⟨_, alpha0, halpha0, h0a, h0b, rfl⟩
  have hscalar : ∀ s ∈ Icc 0 tau, ∀ z : F.M, 0 ≤ F.S.scalar (0 - s) z := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    intro s hs z
    apply (hC (0 - s) _ z).1
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr hs.1
  have hcosts_bdd : BddBelow costs := by
    refine ⟨0, ?_⟩
    rintro r ⟨alpha, _, _, _, rfl⟩
    exact lLength_nonneg_of_scalar_nonneg F.S 0 htau.le hscalar _
  obtain ⟨v, hvanti, hvlim, hv⟩ := exists_seq_tendsto_sInf hcosts hcosts_bdd
  choose alpha halpha hstart hend hval using fun n => hv n
  have haction (n : ℕ) : lRegularizedAction F.S 0 (alpha n) 0 (Real.sqrt tau) = v n := by
    rw [← lLength_squareRootReparametrization_eq_lRegularizedAction F.S 0 (alpha n) tau htau.le]
    exact hval n
  have hbound (n : ℕ) : lRegularizedAction F.S 0 (alpha n) 0 (Real.sqrt tau) ≤ v 0 := by
    rw [haction]
    exact hvanti (Nat.zero_le n)
  obtain ⟨K, phi, g, hK, hphi, hKalpha, hconv, hKg, hga, hgb⟩ :=
    exists_uniform_subseq_of_ancient_action_le F hF alpha halpha x y (Real.sqrt_nonneg tau)
      hstart hend hbound
  let gamma : ℝ → F.M := IccExtend (Real.sqrt_nonneg tau) g
  have hgamma : Continuous gamma := g.continuous.comp continuous_projIcc
  have heq (s : Icc 0 (Real.sqrt tau)) : gamma s.1 = g s :=
    IccExtend_of_mem (Real.sqrt_nonneg tau) g s.2
  have hga' : gamma 0 = x := (heq ⟨0, le_rfl, Real.sqrt_nonneg tau⟩).trans hga
  have hgb' : gamma (Real.sqrt tau) = y :=
    (heq ⟨Real.sqrt tau, Real.sqrt_nonneg tau, le_rfl⟩).trans hgb
  refine ⟨fun n => alpha (phi n), gamma, K, (fun n => halpha (phi n)),
    (fun n => hstart (phi n)), (fun n => hend (phi n)), ?_, ?_, hgamma,
    hga', hgb', hK, hKalpha, ?_, ?_⟩
  · intro n m hnm
    simpa only [haction] using hvanti (hphi.monotone hnm)
  · have h := hvlim.comp hphi.tendsto_atTop
    change Tendsto (fun n => lRegularizedAction F.S 0 (alpha (phi n)) 0 (Real.sqrt tau))
      atTop (𝓝 (sInf costs))
    rw [show (fun n => lRegularizedAction F.S 0 (alpha (phi n)) 0 (Real.sqrt tau)) =
      (fun n => v (phi n)) by
        funext n
        exact haction (phi n)]
    exact h
  · rintro z ⟨s, hs, rfl⟩
    rw [heq ⟨s, hs⟩]
    exact hKg ⟨s, hs⟩
  · convert hconv using 1
    funext s
    exact heq s

end

section

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance terminalAttainmentTopology : TopologicalSpace F.M := F.topology
local instance terminalAttainmentCharted : ChartedSpace H F.M := F.charted
local instance terminalAttainmentSmooth : IsManifold I ∞ F.M := F.smooth
local instance terminalAttainmentT2 : T2Space F.M := F.t2
local instance terminalAttainmentSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ (gamma : ℝ → F.M) (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → F.M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt tau ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : ℝ) (partitionIntervalLength t i))) ∧
      IntervalIntegrable (lRegularizedLagrangian F.S 0 gamma) volume 0 (Real.sqrt tau) ∧
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  obtain ⟨beta, gamma, K, hbeta, hstart, hend, hanti, hlim, hgamma, hga, hgb,
    hK, hKbeta, _hKgamma, hconv⟩ :=
    exists_tendstoUniformly_minimizing_sequence_of_ancient F hF x y htau
  have hcarrier : ∀ s ∈ Icc 0 (Real.sqrt tau), 0 - s ^ 2 ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier := by
    intro s hs
    simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier, mem_Iic, zero_sub] using neg_nonpos.mpr (sq_nonneg s)
  have hscalar : ∀ s ∈ Icc 0 (Real.sqrt tau), ∀ z : F.M, 0 ≤ F.S.scalar (0 - s ^ 2) z := by
    obtain ⟨C, hC⟩ := hF.globalScalarBound
    exact fun s hs z => (hC _ (hcarrier s hs) z).1
  have hbound (n : ℕ) : lRegularizedAction F.S 0 (beta n) 0 (Real.sqrt tau) ≤
      lRegularizedAction F.S 0 (beta 0) 0 (Real.sqrt tau) := hanti (Nat.zero_le n)
  obtain ⟨m, t, p, u, htmono, ht0, htlast, hsrc, hrep, hint, chi, hchi, hlsc⟩ :=
    exists_chartH1_representation_of_tendstoUniformly_of_lRegularizedAction_le_on_carrier
      F.S F.isSolution.smoothMetric ⟨F.isSolution.scalarCont⟩
      0 0 (Real.sqrt tau) (lRegularizedAction F.S 0 (beta 0) 0 (Real.sqrt tau))
      (Real.sqrt_nonneg tau) beta (fun n => (hbeta n).contMDiffOn)
      K hK (fun n s hs => hKbeta n ⟨s, hs, rfl⟩) hbound gamma hconv hcarrier
  have hupper : lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤ lCost F.S 0 x y tau := by
    have hsub := hlim.comp hchi.tendsto_atTop
    exact hlsc.trans_eq hsub.liminf_eq
  have hlower : lCost F.S 0 x y tau ≤ lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) := by
    rw [lCost_eq_regularity F.S 0 x y tau htau.le, ← hga, ← hgb]
    exact lRegularizedCostC1_le_action_of_chartH1_of_carrier F.S
      F.isSolution.smoothMetric ⟨F.isSolution.scalarCont⟩ 0 0 (Real.sqrt tau)
      t htmono ht0 htlast p gamma u hsrc hrep hcarrier hscalar
  have heq := le_antisymm hupper hlower
  refine ⟨gamma, m, t, p, u, hgamma, hga, hgb, htmono, ht0, htlast,
    hsrc, hrep, hint, heq, ?_⟩
  intro delta hdelta hda hdb
  rw [heq, lCost_eq_regularity F.S 0 x y tau htau.le]
  apply lRegularizedCostC1_le_bdd F.S 0 0 (Real.sqrt tau) x y _ delta hdelta hda hdb
  refine ⟨0, ?_⟩
  rintro r ⟨alpha, _, _, _, rfl⟩
  apply intervalIntegral.integral_nonneg (Real.sqrt_nonneg tau)
  intro s hs
  change 0 ≤ (1 / 2 : ℝ) * (F.S.metric (0 - s ^ 2)).inner (alpha s)
    (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha s) +
    2 * s ^ 2 * F.S.scalar (0 - s ^ 2) (alpha s)
  exact add_nonneg (mul_nonneg (by norm_num) (lRegularizedSpeedSq_nonneg F.S 0 alpha s))
    (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) (hscalar s hs (alpha s)))

end

section

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance ancientMinimizerC1Topology : TopologicalSpace F.M := F.topology
local instance ancientMinimizerC1Charted : ChartedSpace H F.M := F.charted
local instance ancientMinimizerC1Smooth : IsManifold I ∞ F.M := F.smooth
local instance ancientMinimizerT2 : T2Space F.M := F.t2
local instance ancientMinimizerC1Sigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_contMDiffOn_one_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ (gamma : ℝ → F.M) (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → F.M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) ∧
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt tau ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : ℝ) (partitionIntervalLength t i))) ∧
      IntervalIntegrable (lRegularizedLagrangian F.S 0 gamma) volume 0 (Real.sqrt tau) ∧
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  obtain ⟨gamma, m, t, p, u, hgamma, hga, hgb, ht, ht0, htl, hsrc, hrep,
    hint, heq, hmin⟩ := exists_lRegularizedMin_of_ancient F hF x y htau
  have hmin' : ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = gamma 0 → delta (Real.sqrt tau) = gamma (Real.sqrt tau) →
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
        lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
    intro delta hd hda hdb
    exact hmin delta hd (hda.trans hga) (hdb.trans hgb)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) := by
    apply lMinCurve_c1_of_spatial_derivatives F.S F.isSolution 0 0 (Real.sqrt tau)
      (Real.sqrt_pos.mpr htau) t ht ht0 htl p gamma hgamma u hsrc hrep
      (Iic 0) (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier] using (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0))
      ?_ ?_ ?_ ?_ hmin'
    · intro r hr
      simpa only [zero_sub, mem_Iic] using neg_nonpos.mpr (sq_nonneg r)
    · intro r hr
      rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, mem_Iio, zero_sub]
      exact neg_neg_of_pos (sq_pos_of_pos hr.1)
    · intro q
      exact (solution_chartGramOp_spatial_fderiv_continuousOn_carrier F.S F.isSolution
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
    · intro q
      exact (solution_chartScalar_fderiv_continuousOn_carrier F.S F.isSolution
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
  exact ⟨gamma, m, t, p, u, hc1, hgamma, hga, hgb, ht, ht0, htl,
    hsrc, hrep, hint, heq, hmin⟩

end

section

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance ancientMinimizerInteriorTopology : TopologicalSpace F.M := F.topology
local instance ancientMinimizerInteriorCharted : ChartedSpace H F.M := F.charted
local instance ancientMinimizerInteriorSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientMinimizerInteriorT2 : T2Space F.M := F.t2
local instance ancientMinimizerInteriorSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_contMDiffOn_one_regularizedGeodesicOn_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ (gamma : ℝ → F.M) (m : ℕ) (t : Fin (m + 1) → ℝ) (p : Fin m → F.M)
      (u : (i : Fin m) → timeH1 E (partitionIntervalLength t i)),
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc 0 (Real.sqrt tau)) ∧
      IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 gamma (Ioo 0 (Real.sqrt tau)) ∧
      Continuous gamma ∧ gamma 0 = x ∧ gamma (Real.sqrt tau) = y ∧
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = Real.sqrt tau ∧
      (∀ i, MapsTo gamma (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source) ∧
      (∀ i, EqOn (u i).toFun
        (fun r => extChartAt I (p i) (gamma (t i.castSucc + r)))
        (Icc (0 : ℝ) (partitionIntervalLength t i))) ∧
      IntervalIntegrable (lRegularizedLagrangian F.S 0 gamma) volume 0 (Real.sqrt tau) ∧
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  let _ : NeZero (Module.finrank ℝ E) := by
    obtain ⟨t, ht, z, hz⟩ := hF.notFlat
    exact ⟨DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.finrank_ne_zero_of_normSq0S_ne_zero
      (F.S.metric t) z (by norm_num : 0 < 4) _ hz⟩
  let : TopologicalSpace.MetrizableSpace F.M := Manifold.metrizableSpace I F.M
  let : PseudoMetricSpace F.M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric F.M
  obtain ⟨gamma, m, t, p, u, hc1, hgamma, hga, hgb, ht, ht0, htl, hsrc, hrep,
    hint, heq, hmin⟩ := exists_lRegularizedMin_contMDiffOn_one_of_ancient F hF x y htau
  have hmin' : ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
      delta 0 = gamma 0 → delta (Real.sqrt tau) = gamma (Real.sqrt tau) →
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) ≤
        lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
    intro delta hd hda hdb
    exact hmin delta hd (hda.trans hga) (hdb.trans hgb)
  have hgeo : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 gamma (Ioo 0 (Real.sqrt tau)) := by
    apply lMinCurve_regularizedGeodesicOn_of_spatial_derivatives F.S F.isSolution 0 0 (Real.sqrt tau)
      t ht ht0 htl p gamma hgamma u hsrc hrep
      (Iic 0) (by simpa only [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier] using (Subset.rfl : Iic (0 : ℝ) ⊆ Iic 0))
      ?_ ?_ ?_ ?_ hmin'
    · intro r hr
      simpa only [zero_sub, mem_Iic] using neg_nonpos.mpr (sq_nonneg r)
    · intro r hr
      rw [DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular, mem_Iio, zero_sub]
      exact neg_neg_of_pos (sq_pos_of_pos hr.1)
    · intro q
      exact (solution_chartGramOp_spatial_fderiv_continuousOn_carrier F.S F.isSolution
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
    · intro q
      exact (solution_chartScalar_fderiv_continuousOn_carrier F.S F.isSolution
        DifferentialGeometry.Geometry.Neck.ancientTimeInterval_carrier DifferentialGeometry.Geometry.Neck.ancientTimeInterval_regular q).mono
        (fun _ hz => ⟨hz.1, interior_subset hz.2⟩)
  exact ⟨gamma, m, t, p, u, hc1, hgeo, hgamma, hga, hgb, ht, ht0, htl,
    hsrc, hrep, hint, heq, hmin⟩

end

section

open Filter MeasureTheory Set
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations CanonicalNeighborhood
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance ancientGlobalMinimizerInteriorTopology : TopologicalSpace F.M := F.topology
local instance ancientGlobalMinimizerInteriorCharted : ChartedSpace H F.M := F.charted
local instance ancientGlobalMinimizerInteriorSmooth : IsManifold I ∞ F.M := F.smooth
local instance ancientGlobalMinimizerInteriorT2 : T2Space F.M := F.t2
local instance ancientGlobalMinimizerInteriorSigma : SigmaCompactSpace F.M := F.sigmaCompact

theorem exists_lRegularizedMin_contMDiff_one_regularizedGeodesicOn_of_ancient
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (x y : F.M) {tau : ℝ} (htau : 0 < tau) :
    ∃ alpha : ℝ → F.M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 alpha ∧
      IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)) ∧ alpha 0 = x ∧ alpha (Real.sqrt tau) = y ∧
      lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) = lCost F.S 0 x y tau ∧
      ∀ delta : ℝ → F.M, ContMDiff 𝓘(ℝ, ℝ) I 1 delta →
        delta 0 = x → delta (Real.sqrt tau) = y →
        lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) ≤
          lRegularizedAction F.S 0 delta 0 (Real.sqrt tau) := by
  obtain ⟨gamma, m, t, p, u, hc1, hgeo, hgamma, hga, hgb, ht, ht0, htl,
    hsrc, hrep, hint, heq, hmin⟩ := exists_lRegularizedMin_contMDiffOn_one_regularizedGeodesicOn_of_ancient F hF x y htau
  obtain ⟨alpha, halpha, heqOn⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_extension_Icc (k := 1) hc1
  have hact : lRegularizedAction F.S 0 alpha 0 (Real.sqrt tau) =
      lRegularizedAction F.S 0 gamma 0 (Real.sqrt tau) := by
    apply lRegularizedAction_congr F.S 0
    intro s hs
    rw [uIoo_of_le (Real.sqrt_nonneg tau)] at hs
    exact heqOn ⟨hs.1.le, hs.2.le⟩
  have hgeoAlpha : IsLRegularizedGeodesicOn F.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval 0 alpha (Ioo 0 (Real.sqrt tau)) := by
    apply hgeo.congr_of_eventuallyEq
    intro r hr
    exact heqOn.eventuallyEq_of_mem (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self)
  refine ⟨alpha, halpha, hgeoAlpha,
    (heqOn ⟨le_rfl, Real.sqrt_nonneg tau⟩).trans hga,
    (heqOn ⟨Real.sqrt_nonneg tau, le_rfl⟩).trans hgb,
    hact.trans heq, ?_⟩
  intro delta hd hda hdb
  rw [hact]
  exact hmin delta hd hda hdb

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

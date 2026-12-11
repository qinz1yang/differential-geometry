module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Semicontinuity.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.FamilyContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Approximation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PreconnectedSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem upperSemicontinuous_lCost_of_scalar_nonneg
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {T tau : ℝ} (htau : 0 < tau) (x : M)
    {K : Set ℝ} (hK : IsOpen K) (hslab : [[0, Real.sqrt tau]] ⊆ K)
    (hcarrier : ∀ s ∈ K, T - s ^ 2 ∈ D.carrier)
    (hscalar : ∀ s ∈ Icc 0 tau, ∀ z : M, 0 ≤ S.scalar (T - s) z) :
    UpperSemicontinuous (fun y => lCost S T x y tau) := by
  intro y A hA
  obtain ⟨gamma, hgamma, hstart, hend, hact⟩ :=
    exists_lRegularizedAction_lt_of_lCost_lt_of_preconnected S T x y tau htau A hA
  obtain ⟨V, hV, hqV, alpha, halpha, hslices, hstartAlpha, hendAlpha, hcenter⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_contMDiff_endpoint_perturbation gamma hgamma
      (Real.sqrt_pos.mpr htau : 0 < Real.sqrt tau)
  let p := gamma (Real.sqrt tau)
  let q : E := extChartAt I p p
  have hq : q ∈ V := hqV
  have hfamily : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ K) :=
    halpha.mono (prod_mono subset_rfl (subset_univ K))
  have hcont := continuousOn_lRegularizedAction_family_of_contMDiffOn_one
    S hS T 0 (Real.sqrt tau) hV hK hfamily (fun s hs => hcarrier s (hslab hs)) hslab
  have hactcenter : lRegularizedAction S T (fun s => alpha (q, s)) 0 (Real.sqrt tau) < A := by
    have hcurve : (fun s => alpha (q, s)) = gamma := funext hcenter
    rwa [hcurve]
  have hcoord : ContinuousAt (fun z : M => extChartAt I p z) y := by
    have hp : p = y := hend
    rw [← hp]
    exact continuousAt_extChartAt (I := I) p
  have hqy : extChartAt I p y = q := by
    dsimp only [q]
    rw [show p = y from hend]
  have hparams : ∀ᶠ B in 𝓝 q,
      lRegularizedAction S T (fun s => alpha (B, s)) 0 (Real.sqrt tau) < A :=
    ((hcont q hq).continuousAt (hV.mem_nhds hq)).eventually (Iio_mem_nhds hactcenter)
  have hparamsY : ∀ᶠ z in 𝓝 y,
      lRegularizedAction S T (fun s => alpha (extChartAt I p z, s)) 0 (Real.sqrt tau) < A := by
    exact (hqy ▸ hcoord.tendsto).eventually hparams
  have hVY : ∀ᶠ z in 𝓝 y, extChartAt I p z ∈ V :=
    (hqy ▸ hcoord.tendsto).eventually (hV.mem_nhds hq)
  have hySource : y ∈ (extChartAt I p).source := by
    rw [show p = y from hend]
    exact mem_extChartAt_source y
  filter_upwards [hparamsY, hVY,
    (isOpen_extChartAt_source (I := I) p).mem_nhds hySource] with z hactz hzV hzSource
  have hcost := lCost_le_lRegularizedAction_of_scalar_nonneg S htau.le hscalar
    (fun s => alpha (extChartAt I p z, s)) (hslices _ hzV)
  have hzero : alpha (extChartAt I p z, 0) = x := (hstartAlpha _ hzV).trans hstart
  have hterminal : alpha (extChartAt I p z, Real.sqrt tau) = z :=
    (hendAlpha _ hzV).trans ((extChartAt I p).left_inv hzSource)
  rw [hzero, hterminal] at hcost
  exact hcost.trans_lt hactz

end DifferentialGeometry.RicciFlow.Perelman
end
end

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Set
open CanonicalNeighborhood
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped ContDiff _root_.Manifold

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)

local instance terminalMeasurableTopology : TopologicalSpace F.M := F.topology
local instance terminalMeasurableCharted : ChartedSpace H F.M := F.charted
local instance terminalMeasurableSmooth : IsManifold I ∞ F.M := F.smooth
private local instance terminalMeasurableT2 : T2Space F.M := F.t2
local instance terminalMeasurableSpace : MeasurableSpace F.M := borel F.M
private local instance terminalMeasurableBorel : BorelSpace F.M := ⟨rfl⟩

theorem ancient_measurable_redDensity
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T tau : ℝ} (hT : T ≤ 0) (htau : 0 < tau) (p : F.M) :
    Measurable (fun q : F.M => redDensity F.S T p q tau) := by
  let : ConnectedSpace F.M := hF.connected
  obtain ⟨B, hB⟩ := hF.globalScalarBound
  have hcost : UpperSemicontinuous (fun q : F.M => lCost F.S T p q tau) :=
    upperSemicontinuous_lCost_of_scalar_nonneg F.S F.isSolution htau p
      isOpen_univ (subset_univ _)
      (fun s _ => by change T - s ^ 2 ≤ 0; nlinarith [sq_nonneg s])
      (fun s hs z => (hB (T - s) ((sub_le_self _ hs.1).trans hT) z).1)
  let phi : ℝ → ℝ := fun r => Real.exp
    (-r / (2 * Real.sqrt tau) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have hphi : Continuous phi := by dsimp only [phi]; fun_prop
  have hphiAnti : Antitone phi := by
    intro a b hab
    apply Real.exp_le_exp.mpr
    gcongr
  have hdensity : LowerSemicontinuous (fun q : F.M => redDensity F.S T p q tau) := by
    simpa only [Function.comp_def, phi, redDensity, redLength, neg_div] using
      hphi.comp_upperSemicontinuous_antitone hcost hphiAnti
  exact hdensity.measurable

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

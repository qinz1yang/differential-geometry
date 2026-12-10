module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TraceCorollaries
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
public import DifferentialGeometry.Analysis.Calculus.IntervalIntegralMonotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackLimit.Defs
public import DifferentialGeometry.Analysis.Calculus.IntegratedHarnackCalculus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Matrix.Continuity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.ENat.Lattice
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import all Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.FlowLimit

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

universe u uE uH

section ShortCurveRicciEnergy

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Calculus
open scoped _root_.Manifold ContDiff _root_.Topology Interval

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
  {D : Analysis.TimeInterval.RealTimeInterval}

def smoothCurveRicciEnergy (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (gamma : ℝ → M) (q : ℝ × ℝ) : ℝ :=
  ricciTensor (I := I) (S.metric q.1) (gamma q.2)
    (mfderiv 𝓘(ℝ, ℝ) I gamma q.2 (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) I gamma q.2 (1 : ℝ))

theorem smoothCurveRicciEnergy_continuousOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma) :
    ContinuousOn (smoothCurveRicciEnergy S gamma) (D.carrier ×ˢ (univ : Set ℝ)) := by
  classical
  let K : Set (ℝ × ℝ) := D.carrier ×ˢ (univ : Set ℝ)
  let v : (u : ℝ) → TangentSpace I (gamma u) :=
    fun u => mfderiv 𝓘(ℝ, ℝ) I gamma u (1 : ℝ)
  have hv : Continuous (fun u : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (gamma u) (v u)) := by
    have h := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.continuous_tangentMap_unitLift
      (I := I) (M := M) (γ := gamma) (by norm_num) hgamma
    simpa only [v, tangentMap] using h
  rw [continuousOn_iff_continuous_domRestrict]
  have ht : Continuous (fun q : ↥K => (q : ℝ × ℝ).1) :=
    continuous_fst.comp continuous_subtype_val
  have hu : Continuous (fun q : ↥K => (q : ℝ × ℝ).2) :=
    continuous_snd.comp continuous_subtype_val
  have hx : Continuous (fun q : ↥K => gamma (q : ℝ × ℝ).2) :=
    hgamma.continuous.comp hu
  have heval := hS.ricciCont.eval_continuous
    (P := ↥K) (τ := fun q => (q : ℝ × ℝ).1)
    (b := fun q => gamma (q : ℝ × ℝ).2)
    ht (fun q => q.2.1) hx (v := fun _i q => v (q : ℝ × ℝ).2)
    (fun _i => hv.comp hu)
  have hRicAt : Continuous (fun q : ↥K =>
      S.ricciAt (q : ℝ × ℝ).1 (gamma (q : ℝ × ℝ).2)
        (vec2 (I := I) (v (q : ℝ × ℝ).2) (v (q : ℝ × ℝ).2))) := by
    refine heval.congr (fun q => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    change metricRicciAt (I := I) (S.metric (q : ℝ × ℝ).1)
        (gamma (q : ℝ × ℝ).2) (fun _i : Fin 2 => v (q : ℝ × ℝ).2) =
      metricRicciAt (I := I) (S.metric (q : ℝ × ℝ).1)
        (gamma (q : ℝ × ℝ).2)
        (vec2 (I := I) (v (q : ℝ × ℝ).2) (v (q : ℝ × ℝ).2))
    congr 1
    funext i
    fin_cases i <;> rfl
  refine hRicAt.congr (fun q => ?_)
  exact (metricRicciAt_apply_eq_ricciTensor (I := I)
    (S.metric (q : ℝ × ℝ).1) (gamma (q : ℝ × ℝ).2)
    (v (q : ℝ × ℝ).2) (v (q : ℝ × ℝ).2))

theorem smoothCurveRicciEnergy_short_intervalIntegrable
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {tau h : ℝ} (hh : 0 ≤ h) (hslab : Icc (tau - h) tau ⊆ D.carrier) :
    IntervalIntegrable (fun s => smoothCurveRicciEnergy S gamma (s, s - (tau - h)))
      volume (tau - h) tau := by
  have hmap : Continuous (fun s : ℝ => (s, s - (tau - h))) :=
    continuous_id.prodMk (continuous_id.sub continuous_const)
  have hc : ContinuousOn
      (fun s => smoothCurveRicciEnergy S gamma (s, s - (tau - h)))
      (Icc (tau - h) tau) :=
    (smoothCurveRicciEnergy_continuousOn S hS gamma hgamma).comp hmap.continuousOn
      (fun s hs => ⟨hslab hs, mem_univ _⟩)
  exact ContinuousOn.intervalIntegrable_of_Icc (sub_le_self _ hh) hc

theorem smoothCurveRicciEnergy_short_average_tendsto
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {tau : ℝ} (hcarrier : Iic tau ⊆ D.carrier) :
    Tendsto (fun h => (∫ s in tau - h..tau,
      smoothCurveRicciEnergy S gamma (s, s - (tau - h))) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (smoothCurveRicciEnergy S gamma (tau, 0))) := by
  apply short_diagonal_average_tendsto
  · have hc := smoothCurveRicciEnergy_continuousOn S hS gamma hgamma
      (tau, 0) ⟨hcarrier (le_rfl : tau ≤ tau), mem_univ _⟩
    exact hc.mono (fun q hq => ⟨hcarrier hq.1, mem_univ _⟩)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    exact smoothCurveRicciEnergy_short_intervalIntegrable S hS gamma hgamma hh.le
      (fun s hs => hcarrier hs.2)

end ShortCurveRicciEnergy

section LocalCurveHarnack

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology Interval

section LocalEnergy

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem locallySmoothCurveRicciEnergy_continuousOn
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (gamma : ℝ → M) {U : Set ℝ} (hU : IsOpen U)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma U) :
    ContinuousOn (smoothCurveRicciEnergy S gamma) (D.carrier ×ˢ U) := by
  classical
  let K : Set (ℝ × ℝ) := D.carrier ×ˢ U
  let v : (t : ℝ) → TangentSpace I (gamma t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)
  have hlift : Continuous (fun t : ℝ =>
      (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hvWithin : ContinuousOn (fun t : ℝ =>
      tangentMapWithin 𝓘(ℝ, ℝ) I gamma U
        (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) U :=
    (hgamma.continuousOn_tangentMapWithin (by norm_num) hU.uniqueMDiffOn).comp
      hlift.continuousOn (fun _ ht => ht)
  have hv : ContinuousOn (fun t : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (gamma t) (v t)) U := by
    refine hvWithin.congr (fun t ht => ?_)
    have hdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t :=
      (hgamma.contMDiffAt (hU.mem_nhds ht)).mdifferentiableAt (by norm_num)
    exact (tangentMapWithin_eq_tangentMap
      (p := (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))
      (hU.uniqueMDiffOn t ht) hdiff).symm
  rw [continuousOn_iff_continuous_domRestrict]
  have ht : Continuous (fun q : ↥K => (q : ℝ × ℝ).1) :=
    continuous_fst.comp continuous_subtype_val
  have hu : Continuous (fun q : ↥K => (q : ℝ × ℝ).2) :=
    continuous_snd.comp continuous_subtype_val
  have hx : Continuous (fun q : ↥K => gamma (q : ℝ × ℝ).2) :=
    hgamma.continuousOn.comp_continuous hu (fun q => q.2.2)
  have heval := hS.ricciCont.eval_continuous
    (P := ↥K) (τ := fun q => (q : ℝ × ℝ).1)
    (b := fun q => gamma (q : ℝ × ℝ).2)
    ht (fun q => q.2.1) hx (v := fun _i q => v (q : ℝ × ℝ).2)
    (fun _i => hv.comp_continuous hu (fun q => q.2.2))
  have hRicAt : Continuous (fun q : ↥K =>
      S.ricciAt (q : ℝ × ℝ).1 (gamma (q : ℝ × ℝ).2)
        (vec2 (I := I) (v (q : ℝ × ℝ).2) (v (q : ℝ × ℝ).2))) := by
    refine heval.congr (fun q => ?_)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    change metricRicciAt (I := I) (S.metric (q : ℝ × ℝ).1)
        (gamma (q : ℝ × ℝ).2) (fun _i : Fin 2 => v (q : ℝ × ℝ).2) =
      metricRicciAt (I := I) (S.metric (q : ℝ × ℝ).1)
        (gamma (q : ℝ × ℝ).2)
        (vec2 (I := I) (v (q : ℝ × ℝ).2) (v (q : ℝ × ℝ).2))
    congr 1
    funext i
    fin_cases i <;> rfl
  refine hRicAt.congr (fun q => ?_)
  exact metricRicciAt_apply_eq_ricciTensor (I := I)
    (S.metric (q : ℝ × ℝ).1) (gamma (q : ℝ × ℝ).2)
    (v (q : ℝ × ℝ).2) (v (q : ℝ × ℝ).2)

end LocalEnergy

section PointedFlow

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {D : Analysis.TimeInterval.RealTimeInterval}

local instance localCurveTopology (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    TopologicalSpace F.M := F.topology
local instance localCurveCharted (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    ChartedSpace H F.M := F.charted
local instance localCurveSmooth (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    IsManifold I ∞ F.M := F.smooth
local instance localCurveC1 (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    IsManifold I 1 F.M := IsManifold.of_le (n := ∞) (by decide)
local instance localCurveT2 (F : PointedFlowData.{u, uE, uH} (I := I) D) :
    T2Space F.M := F.t2

private theorem klimit_curve_energy_continuousOn
    {F : PointedFlowData.{u, uE, uH} (I := I) D} (gamma : ℝ → F.M)
    {U J : Set ℝ} (hU : IsOpen U) (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma U)
    (hcar : J ⊆ D.carrier) (hcurve : J ⊆ U) :
    ContinuousOn (fun t => smoothCurveRicciEnergy F.S gamma (t, t)) J :=
  (locallySmoothCurveRicciEnergy_continuousOn F.S F.isSolution gamma hU hgamma).comp
    (continuous_id.prodMk continuous_id).continuousOn
    (fun _ ht => ⟨hcar ht, hcurve ht⟩)

omit [I.Boundaryless] in
private theorem klimit_curve_scalar_continuousOn
    {F : PointedFlowData.{u, uE, uH} (I := I) D} (gamma : ℝ → F.M)
    {U J : Set ℝ} (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma U)
    (hcar : J ⊆ D.carrier) (hcurve : J ⊆ U) :
    ContinuousOn (fun t => F.S.scalar t (gamma t)) J := by
  have hmap : ContinuousOn (fun t : ℝ => (t, gamma t)) J :=
    continuousOn_id.prodMk (hgamma.continuousOn.mono hcurve)
  have hmaps : MapsTo (fun t : ℝ => (t, gamma t)) J (D.carrier ×ˢ (univ : Set F.M)) :=
    fun _ ht => ⟨hcar ht, mem_univ _⟩
  simpa only [Function.comp_def] using F.isSolution.scalarCont.comp hmap hmaps

omit [I.Boundaryless] in
private theorem klimit_curve_scalar_hasDerivAt
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa t : ℝ}
    (hK : KLim kappa F) (gamma : ℝ → F.M) {U : Set ℝ}
    (hU : IsOpen U) (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma U)
    (ht : t < 0) (htU : t ∈ U) :
    HasDerivAt (fun s => F.S.scalar s (gamma s))
      (deriv (fun s => F.S.scalar s (gamma t)) t +
        (F.S.metric t).inner (gamma t)
          (gradientFun (I := I) (F.S.metric t) (F.S.scalar t) (gamma t))
          (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))) t := by
  have htreg : t ∈ D.regular := by simpa only [hK.regular_eq, mem_Iio] using ht
  have hscalar : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun p : ℝ × F.M => F.S.scalar p.1 p.2) (t, gamma t) :=
    ((scalar_joint F.S F.isSolution).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨htreg, mem_univ _⟩)).mdifferentiableAt
        (by norm_num)
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t :=
    (hgamma.contMDiffAt (hU.mem_nhds htU)).mdifferentiableAt (by norm_num)
  have htime : HasDerivAt (fun s => F.S.scalar s (gamma t))
      (deriv (fun s => F.S.scalar s (gamma t)) t) t :=
    ((F.isSolution.scalarTime (K := D.carrier) (D.regular_subset htreg)
      subset_rfl (gamma t)).differentiableAt (D.regular_mem_nhds htreg)).hasDerivAt
  exact hasDerivAt_along_curve (F.S.metric t) hscalar hg htime

private theorem klimit_curve_harnack_nonnegative
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa t : ℝ}
    (hK : KLim kappa F) (gamma : ℝ → F.M) (ht : t < 0) :
    0 ≤ deriv (fun s => F.S.scalar s (gamma t)) t +
      (F.S.metric t).inner (gamma t)
        (gradientFun (I := I) (F.S.metric t) (F.S.scalar t) (gamma t))
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) +
      (1 / 2 : ℝ) * smoothCurveRicciEnergy F.S gamma (t, t) := by
  have htreg : t ∈ D.regular := by simpa only [hK.regular_eq, mem_Iio] using ht
  let v : TangentSpace I (gamma t) := mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)
  have htrace := hK.traceHarnack t (D.regular_subset htreg) (gamma t) ((1 / 2 : ℝ) • v)
  rw [derivWithin_of_mem_nhds (D.regular_mem_nhds htreg)] at htrace
  change 0 ≤ deriv (fun s => F.S.scalar s (gamma t)) t +
    2 * (F.S.metric t).inner (gamma t)
      (gradientFun (I := I) (F.S.metric t) (F.S.scalar t) (gamma t))
      ((1 / 2 : ℝ) • v) +
    2 * metricRicciAt (I := I) (F.S.metric t) (gamma t)
      (vec2 ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v)) at htrace
  rw [metricRicciAt_apply_eq_ricciTensor] at htrace
  simp only [map_smul, smul_apply, smul_eq_mul] at htrace
  change 0 ≤ deriv (fun s => F.S.scalar s (gamma t)) t +
    (F.S.metric t).inner (gamma t)
      (gradientFun (I := I) (F.S.metric t) (F.S.scalar t) (gamma t)) v +
    (1 / 2 : ℝ) * ricciTensor (I := I) (F.S.metric t) (gamma t) v v
  linarith

theorem KLim.compensated_scalar_monotoneOn
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa a b : ℝ}
    (hK : KLim kappa F) (gamma : ℝ → F.M) {U : Set ℝ}
    (hU : IsOpen U) (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma U)
    (hab : a ≤ b) (hb : b ≤ 0) (hcurve : Icc a b ⊆ U) :
    MonotoneOn (fun t => F.S.scalar t (gamma t) +
      (1 / 2 : ℝ) * ∫ s in a..t, smoothCurveRicciEnergy F.S gamma (s, s))
      (Icc a b) := by
  classical
  let energy : ℝ → ℝ := fun s => smoothCurveRicciEnergy F.S gamma (s, s)
  have hcar : Icc a b ⊆ D.carrier := by
    intro t ht
    rw [hK.carrier_eq]
    exact ht.2.trans hb
  have he : ContinuousOn energy (Icc a b) :=
    klimit_curve_energy_continuousOn (F := F) gamma hU hgamma hcar hcurve
  have hs : ContinuousOn (fun t => F.S.scalar t (gamma t)) (Icc a b) :=
    klimit_curve_scalar_continuousOn (F := F) gamma hgamma hcar hcurve
  apply DifferentialGeometry.Analysis.monotoneOn_add_half_integral_of_deriv_add_half_energy_nonneg hab hs he
    (derivative := fun t => deriv (fun s => F.S.scalar s (gamma t)) t +
      (F.S.metric t).inner (gamma t)
        (gradientFun (I := I) (F.S.metric t) (F.S.scalar t) (gamma t))
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)))
  · intro t ht
    exact klimit_curve_scalar_hasDerivAt hK gamma hU hgamma
      (ht.2.trans_le hb) (hcurve ⟨ht.1.le, ht.2.le⟩)
  · intro t ht
    exact klimit_curve_harnack_nonnegative hK gamma (ht.2.trans_le hb)

theorem KLim.scalar_le_add_curve_ricci_integral
    {F : PointedFlowData.{u, uE, uH} (I := I) D} {kappa a b : ℝ}
    (hK : KLim kappa F) (gamma : ℝ → F.M) {U : Set ℝ}
    (hU : IsOpen U) (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma U)
    (hab : a ≤ b) (hb : b ≤ 0) (hcurve : Icc a b ⊆ U) :
    F.S.scalar a (gamma a) ≤ F.S.scalar b (gamma b) +
      (1 / 2 : ℝ) * ∫ s in a..b, smoothCurveRicciEnergy F.S gamma (s, s) := by
  have h := hK.compensated_scalar_monotoneOn gamma hU hgamma hab hb hcurve
    ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using h

end PointedFlow

end LocalCurveHarnack

section TerminalHarnack

open _root_.Bundle Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open scoped _root_.Manifold ContDiff _root_.Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [SigmaCompactSpace M] [T2Space M]

section CurveTools

variable {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem curve_scalar_hasDerivAt (hS : IsSolutionOn S D)
    (hregular : D.regular = Set.Iio 0) {t : ℝ} (ht : t < 0) (gamma : ℝ → M)
    (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t) :
    HasDerivAt (fun s : ℝ => S.scalar s (gamma s))
      (deriv (fun s : ℝ => S.scalar s (gamma t)) t +
        (S.metric t).inner (gamma t)
          (gradientFun (I := I) (S.metric t) (S.scalar t) (gamma t))
          (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))) t := by
  have htreg : t ∈ D.regular := by
    rw [hregular]
    exact ht
  have hscalar : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (fun p : ℝ × M => S.scalar p.1 p.2) (t, gamma t) :=
    ((scalar_joint (I := I) S hS).contMDiffAt
      ((D.regular_isOpen.prod isOpen_univ).mem_nhds ⟨htreg, mem_univ _⟩)).mdifferentiableAt
        (by norm_num)
  have htime : HasDerivAt (fun s : ℝ => S.scalar s (gamma t))
      (deriv (fun s : ℝ => S.scalar s (gamma t)) t) t :=
    ((hS.scalarTime (K := D.carrier) (D.regular_subset htreg) subset_rfl
      (gamma t)).differentiableAt (D.regular_mem_nhds htreg)).hasDerivAt
  exact hasDerivAt_along_curve (I := I) (S.metric t) hscalar hgamma htime

private theorem curve_harnack_nonneg (hS : IsSolutionOn S D)
    (hregular : D.regular = Set.Iio 0)
    (hcomplete : ∀ t ∈ D.carrier, RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Set.Icc a b ⊆ D.carrier →
      ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.carrier, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (gamma : ℝ → M) {t : ℝ} (ht : t < 0) :
    0 ≤ deriv (fun s : ℝ => S.scalar s (gamma t)) t +
      (S.metric t).inner (gamma t)
        (gradientFun (I := I) (S.metric t) (S.scalar t) (gamma t))
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) +
      (1 / 2 : ℝ) * smoothCurveRicciEnergy S gamma (t, t) := by
  have hpast : Set.Iic t ⊆ D.regular := by
    intro s hs
    rw [hregular]
    exact lt_of_le_of_lt hs ht
  have htrace := hamilton_ancient_trace_harnack (I := I) S hS
    (fun s hs => hcomplete s (D.regular_subset hs))
    (fun a b hab => hcurv a b (hab.trans D.regular_subset))
    (fun s hs y => hR s (D.regular_subset hs) y) hpast (gamma t)
    ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
  change 0 ≤ deriv (fun s : ℝ => S.scalar s (gamma t)) t +
    2 * (S.metric t).inner (gamma t)
      (gradientFun (I := I) (S.metric t) (S.scalar t) (gamma t))
      ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) +
    2 * metricRicciAt (I := I) (S.metric t) (gamma t)
      (vec2 ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
        ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))) at htrace
  rw [metricRicciAt_apply_eq_ricciTensor] at htrace
  simp only [map_smul, smul_apply, smul_eq_mul] at htrace
  change 0 ≤ deriv (fun s : ℝ => S.scalar s (gamma t)) t +
    (S.metric t).inner (gamma t)
      (gradientFun (I := I) (S.metric t) (S.scalar t) (gamma t))
      (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) +
    (1 / 2 : ℝ) * ricciTensor (I := I) (S.metric t) (gamma t)
      (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ))
  linarith

private theorem curve_scalar_le_add_ricci_integral (hS : IsSolutionOn S D)
    (hcarrier : D.carrier = Set.Iic 0) (hregular : D.regular = Set.Iio 0)
    (hcomplete : ∀ t ∈ D.carrier, RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Set.Icc a b ⊆ D.carrier →
      ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.carrier, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (gamma : ℝ → M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma) {a : ℝ} (ha : a ≤ 0) :
    S.scalar a (gamma a) ≤ S.scalar 0 (gamma 0) +
      (1 / 2 : ℝ) * ∫ s in a..0, smoothCurveRicciEnergy S gamma (s, s) := by
  have hcar : Set.Icc a 0 ⊆ D.carrier := by
    rw [hcarrier]
    intro t ht
    exact ht.2
  have he : ContinuousOn (fun t => smoothCurveRicciEnergy S gamma (t, t)) (Set.Icc a 0) :=
    (smoothCurveRicciEnergy_continuousOn S hS gamma hgamma).comp
      (continuous_id.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hcar ⟨ht.1, ht.2⟩, mem_univ _⟩)
  have hs : ContinuousOn (fun t => S.scalar t (gamma t)) (Set.Icc a 0) := by
    have hmap : ContinuousOn (fun t : ℝ => (t, gamma t)) (Set.Icc a 0) :=
      continuousOn_id.prodMk hgamma.continuous.continuousOn
    have hmaps : MapsTo (fun t : ℝ => (t, gamma t)) (Set.Icc a 0)
        (D.carrier ×ˢ (Set.univ : Set M)) :=
      fun t ht => ⟨hcar ⟨ht.1, ht.2⟩, mem_univ _⟩
    simpa only [Function.comp_def] using hS.scalarCont.comp hmap hmaps
  have hmono := DifferentialGeometry.Analysis.monotoneOn_add_half_integral_of_deriv_add_half_energy_nonneg (a := a) (b := 0) ha hs he
    (derivative := fun t => deriv (fun s : ℝ => S.scalar s (gamma t)) t +
      (S.metric t).inner (gamma t)
        (gradientFun (I := I) (S.metric t) (S.scalar t) (gamma t))
        (mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)))
    (fun t ht => curve_scalar_hasDerivAt (S := S) hS hregular ht.2 gamma
      (hgamma.mdifferentiableAt (x := t) (by norm_num)))
    (fun t ht => curve_harnack_nonneg (S := S) hS hregular hcomplete hcurv hR gamma ht.2)
  have h := hmono ⟨le_rfl, ha⟩ ⟨ha, le_rfl⟩ ha
  simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using h

end CurveTools

theorem hamilton_ancient_trace_harnack_at_terminal
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D)
    (hcarrier : D.carrier = Set.Iic 0) (hregular : D.regular = Set.Iio 0)
    (hcomplete : ∀ t ∈ D.carrier,
      RiemannianMetricComplete (I := I) (S.metric t))
    (hcurv : ∀ a b : ℝ, Set.Icc a b ⊆ D.carrier →
      ∃ C : ℝ, ∀ t ∈ Set.Icc a b, ∀ x : M,
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) (S.metric t) x 4 (S.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.carrier, ∀ x : M,
      metricAlgebraicCurvatureTensorAt (I := I) (S.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M) (V : TangentSpace I x) :
    0 ≤ derivWithin (fun s : ℝ => S.scalar s x) D.carrier 0 +
      2 * (S.metric 0).inner x
        (Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) S) 0 (S.scalar 0) x) V +
      2 * metricRicci (I := I) (M := M) (S.metric 0) x (vec2 V V) := by
  let g := S.metric 0
  have hzero : (0 : ℝ) ∈ D.carrier := by
    rw [hcarrier]
    simp only [Set.mem_Iic]
    exact le_rfl
  have hg : RiemannianMetricComplete (I := I) g := hcomplete 0 hzero
  let cg := g.toContinuousRiemannianMetric
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : CompleteSpace M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g := fun q v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g q v
  let gamma : ℝ → M := intrinsicGeodesic (I := I) g hEnorm x ((2 : ℝ) • V)
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma :=
    contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm x ((2 : ℝ) • V))
  have hgamma0 : gamma 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x ((2 : ℝ) • V)
  have hvelocity : (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E) = (2 : ℝ) • (V : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm x ((2 : ℝ) • V)
  have hspatial : HasDerivAt (fun h : ℝ => S.scalar 0 (gamma h))
      (g.inner (gamma 0) (gradientFun (I := I) g (S.scalar 0) (gamma 0))
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ))) 0 := by
    have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (S.scalar 0) (gamma 0) :=
      (metricScalar_smooth (I := I) g).mdifferentiableAt (by simp)
    have hgc := (hgamma.mdifferentiableAt (x := (0 : ℝ)) (by norm_num)).mdifferentiableWithinAt
      (s := (Set.univ : Set ℝ))
    have h := hasDerivWithinAt_comp_mfderivWithin I (S.scalar 0) gamma Set.univ 0 hf hgc
    simp only [hasDerivWithinAt_univ, mfderivWithin_univ] at h
    exact h.congr_deriv
      (inner_gradientFun (I := I) g (S.scalar 0) (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ))).symm
  have htime : HasDerivWithinAt (fun s : ℝ => S.scalar s (gamma 0))
      (derivWithin (fun s : ℝ => S.scalar s (gamma 0)) (Set.Iic 0) 0) (Set.Iic 0) 0 := by
    simpa only [hcarrier] using
      (hS.scalarTime (K := D.carrier) hzero (fun _ hs => hs) (gamma 0)).hasDerivWithinAt
  have henergy : Tendsto (fun h => (∫ s in 0 - h..0,
      smoothCurveRicciEnergy S gamma (s, s - (0 - h))) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (smoothCurveRicciEnergy S gamma (0, 0))) :=
    smoothCurveRicciEnergy_short_average_tendsto S hS gamma hgamma (by rw [hcarrier])
  have hmain := terminal_harnack_of_endpoint_differences
    (spatial := fun h => S.scalar 0 (gamma h))
    (temporal := fun s => S.scalar s (gamma 0))
    (energy := fun h => (∫ s in 0 - h..0,
      smoothCurveRicciEnergy S gamma (s, s - (0 - h))) / h)
    hspatial htime henergy ?_
  · change 0 ≤ derivWithin (fun s : ℝ => S.scalar s (gamma 0)) (Set.Iic 0) 0 +
      g.inner (gamma 0) (gradientFun (I := I) g (S.scalar 0) (gamma 0))
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E) +
      (1 / 2 : ℝ) * ricciTensor (I := I) g (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E)
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E) at hmain
    rw [hvelocity, hgamma0] at hmain
    simp only [map_smul, smul_apply, smul_eq_mul] at hmain
    rw [← hcarrier] at hmain
    change 0 ≤ derivWithin (fun s : ℝ => S.scalar s x) D.carrier 0 +
      2 * g.inner x (gradientFun (I := I) g (S.scalar 0) x) V +
      2 * metricRicciAt (I := I) g x (vec2 V V)
    rw [metricRicciAt_apply_eq_ricciTensor]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    let shift : ℝ → ℝ := fun s => s - (0 - h)
    have hshift : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 shift :=
      contMDiff_id.sub contMDiff_const
    have hgammaShift : ContMDiff 𝓘(ℝ, ℝ) I 1 (gamma ∘ shift) :=
      hgamma.comp hshift
    have hint := curve_scalar_le_add_ricci_integral (S := S) hS hcarrier hregular hcomplete
      hcurv hR (gamma ∘ shift) hgammaShift (a := 0 - h) (by linarith)
    have hvelocity' (s : ℝ) :
        mfderiv 𝓘(ℝ, ℝ) I (gamma ∘ shift) s (1 : ℝ) =
          mfderiv 𝓘(ℝ, ℝ) I gamma (s - (0 - h)) (1 : ℝ) := by
      rw [mfderiv_comp s (hgamma.mdifferentiableAt (x := shift s) (by norm_num))
        (hshift.mdifferentiableAt (x := s) (by norm_num))]
      change mfderiv 𝓘(ℝ, ℝ) I gamma (shift s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) shift s (1 : ℝ)) = _
      simp only [shift, mfderiv_eq_fderiv, fderiv_sub_const]
      change mfderiv 𝓘(ℝ, ℝ) I gamma (s - (0 - h))
        ((fderiv ℝ (id : ℝ → ℝ) s) (1 : ℝ)) = _
      simp only [fderiv_id, ContinuousLinearMap.id_apply]
    have henergy' : (fun s => smoothCurveRicciEnergy S (gamma ∘ shift) (s, s)) =
        (fun s => smoothCurveRicciEnergy S gamma (s, s - (0 - h))) := by
      funext s
      unfold smoothCurveRicciEnergy
      rw [hvelocity']
      rfl
    rw [henergy'] at hint
    simp only [Function.comp_apply, shift, sub_self, sub_sub_cancel] at hint
    have hmul : h * ((∫ s in 0 - h..0,
        smoothCurveRicciEnergy S gamma (s, s - (0 - h))) / h) =
        ∫ s in 0 - h..0, smoothCurveRicciEnergy S gamma (s, s - (0 - h)) := by
      field_simp [ne_of_gt hh]
    linarith

end TerminalHarnack

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

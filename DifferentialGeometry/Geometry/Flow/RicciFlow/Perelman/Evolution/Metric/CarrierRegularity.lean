module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalJointSpatialJets
public import DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open Geometry.Curvature CanonicalNeighborhood.FiniteHorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {D : RealTimeInterval}

theorem solution_chartGramOp_spatial_fderiv_continuousOn_closed
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => chartGramOp S.family p (z.1, y)) z.2)
      (Icc c b ×ˢ (extChartAt I p).target) := by
  exact chartGramOp_spatial_fderiv_continuousOn S.family p (fun _ hz => hz.2)
    (solution_chartGram_jets_continuousOn_closed S hS hac hcb hslab hreg p 1)

end DifferentialGeometry.RicciFlow.Perelman

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set Filter Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

theorem solution_chartGramOp_spatial_fderiv_continuousOn_carrier
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {b : ℝ} (hcarrier : D.carrier = Iic b) (hregular : D.regular = Iio b) (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (fun y : E => chartGramOp S.family p (z.1, y)) z.2)
      (Iic b ×ˢ (extChartAt I p).target) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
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

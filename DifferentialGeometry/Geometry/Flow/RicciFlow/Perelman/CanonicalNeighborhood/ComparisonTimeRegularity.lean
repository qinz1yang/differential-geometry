module

public import DifferentialGeometry.Analysis.Calculus.IteratedDerivative.WithinTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedWindowMetricFields
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.DedekindDomain.Basic
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Comparison

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem MetricComparisonOn.jet_contDiffOn_of_solutions
    {D₁ D₂ : RealTimeInterval}
    (S : SolutionOn (I := I) (M := N) D₁) (hS : IsSolutionOn S)
    (T : SolutionOn (I := ThreeSpaceModel) (M := M) D₂) (hT : IsSolutionOn T)
    {a₁ a₂ c b : ℝ} (ha₁ : a₁ < c) (ha₂ : a₂ < c) (hcb : c < b)
    (hSdomain : Icc a₁ b ⊆ D₁.carrier) (hSregular : Ioo a₁ b ⊆ D₁.regular)
    (hTdomain : Icc a₂ b ⊆ D₂.carrier) (hTregular : Ioo a₂ b ⊆ D₂.regular)
    {F : N → M} {U : Set N} {order : ℕ} {eps : ℝ}
    (C : MetricComparisonOn S.base.metric T.base.metric F U (Icc c b) order eps)
    (q : ℕ) (y : N) (hy : y ∈ U) (v : Fin 2 → TangentSpace I y) :
    ContDiffOn ℝ ∞ (fun s => C.jet q s y v) (Icc c b) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · let : Subsingleton E := hE
    let : Subsingleton (TangentSpace I y) := inferInstanceAs (Subsingleton E)
    have hz : (fun s => C.jet q s y v) = fun _ => 0 := by
      funext s
      exact (C.jet q s y).map_coord_zero 0 (Subsingleton.elim (v 0) 0)
    rw [hz]
    exact contDiffOn_const
  · let : Nontrivial E := hE
    let : NeZero (Module.finrank ℝ E) := ⟨ne_of_gt (Module.finrank_pos (R := ℝ) (M := E))⟩
    let w : Fin 2 → TangentSpace ThreeSpaceModel (F y) := fun j => mfderiv I ThreeSpaceModel F y (v j)
    have htarget : ContDiffOn ℝ ∞
        (fun s => metricTensorField (I := ThreeSpaceModel) (T.base.metric s) (F y) w) (Icc c b) :=
      (tensor0SEvalCLM (I := ThreeSpaceModel) (x := F y) w).contDiff.comp_contDiffOn
        (metricTensor_contDiffOn_time T hT ha₂ hcb hTdomain hTregular (F y))
    have hsource : ContDiffOn ℝ ∞
        (fun s => metricTensorField (I := I) (S.base.metric s) y v) (Icc c b) :=
      (tensor0SEvalCLM (I := I) (x := y) v).contDiff.comp_contDiffOn
        (metricTensor_contDiffOn_time S hS ha₁ hcb hSdomain hSregular y)
    have hzero : ContDiffOn ℝ ∞ (fun s => C.jet 0 s y v) (Icc c b) := by
      apply (htarget.sub hsource).congr
      intro s _hs
      exact (C.jet_zero s y v).trans
        (congrArg (fun z : ℝ => z - (S.base.metric s).inner y (v 0) (v 1))
          (C.pullback_eq s y hy v))
    intro s hs
    exact DifferentialGeometry.Analysis.contDiffWithinAt_derivWithin_tower
      (f := fun b r => C.jet b r y v) (uniqueDiffOn_Icc hcb) hs
      (hzero s hs) (fun b r hr => C.jet_succ b r hr y hy v) q

end DifferentialGeometry.Geometry.Metric.Comparison

end

module

public import DifferentialGeometry.Analysis.Calculus.TimeJet.JetPDE
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TerminalJointSpatialJets
public import DifferentialGeometry.Geometry.Metric.Family.Descent
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.UniformSpace.Pi
import all Mathlib.Topology.VectorBundle.Constructions

public section


set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Coordinates

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem solution_metricCLMSection_contMDiffOn_closed_of_innerProductSpace
    [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (Set.univ : Set M)) := by
  apply DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on (I := I) S.metric (Icc c b)
  intro x i j
  have hjets := Evolution.Metric.solution_chartGram_jets_continuousOn_closed S hS hac hcb hslab hreg x
  have hmetric : ∀ t ∈ Ioo c b, ∀ y : M, ∀ v w : TangentSpace I y,
      HasDerivAt (fun s => (S.metric s).inner y v w)
        (-2 * ricciTensor (I := I) (S.metric t) y v w) t := by
    intro t ht y v w
    have hd := metricDerivAt S hS ⟨t, hreg ⟨hac.trans ht.1, ht.2⟩⟩ y v w
    have hr := metricRicciAt_apply_eq_ricciTensor (I := I) (S.metric t) y v w
    dsimp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] at hd
    erw [hr] at hd
    exact hd
  have hG := DifferentialGeometry.Geometry.Curvature.chartGramPi_contDiffOn_of_spatialJets S.metric x hcb
    (isOpen_extChartAt_target x) Subset.rfl hjets hmetric
  have hentry := contDiffOn_pi.mp (contDiffOn_pi.mp hG i) j
  have hsource {y : M} (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
      y ∈ (extChartAt I x).source := by
    rwa [extChartAt_source_eq_chartAt_source, ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
  have harg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : ℝ × M => (p.1, extChartAt I x p.2))
      (Icc c b ×ˢ (trivializationAt E (TangentSpace I) x).baseSet) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((contMDiffOn_extChartAt (I := I) (x := x)).comp contMDiffOn_snd
      (fun p hp => by
        simpa only [Set.mem_preimage, trivializationAt_baseSet_eq_chartAt_source] using hp.2))
  have hh := hentry.contMDiffOn.comp harg (fun p hp => ⟨hp.1,
    (extChartAt I x).map_source (hsource hp.2)⟩)
  apply hh.congr
  intro p hp
  change chartGramMatrix (S.metric p.1) x p.2 i j =
    chartGramMatrix (S.metric p.1) x ((extChartAt I x).symm (extChartAt I x p.2)) i j
  rw [(extChartAt I x).left_inv (hsource hp.2)]

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem solution_metricCLMSection_contMDiffOn_closed
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc c b ×ˢ (Set.univ : Set M)) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · apply DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_chartGram_on
    intro x i
    have hi := i.isLt
    omega
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.trans
      (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm
  let J := I.transContinuousLinearEquiv e
  let Phi := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := J) (M := M) := S.pullback Phi.symm
  have hU : IsSolutionOn U D := hS.pullback S Phi.symm
  let _ : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :=
    ⟨by simpa using hdim⟩
  have hjoint := solution_metricCLMSection_contMDiffOn_closed_of_innerProductSpace
    U hU hac hcb hslab hreg
  apply DifferentialGeometry.Geometry.Metric.Family.metricCLMSection_jointContMDiffOn_of_surjective_localPullMetric
    U.metric (Icc c b) hjoint S.metric Phi.symm Phi.symm.isLocalDiffeomorph
    Phi.symm.surjective
  intro t ht
  exact (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_localPullMetric (S.metric t) Phi.symm).symm

theorem solution_chartGram_contDiffOn_closed
    {D : TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular) (p : M) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p p ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ i j : Fin (Module.finrank ℝ E), ContDiffOn ℝ ∞
        (fun q : ℝ × E => chartGramOnE (I := I) (S.metric q.1) p i j q.2)
        (Icc c b ×ˢ W) := by
  refine ⟨(extChartAt I p).target, isOpen_extChartAt_target p,
    (extChartAt I p).map_source (mem_extChartAt_source p), Subset.rfl, ?_⟩
  exact fun i j => DifferentialGeometry.Geometry.Metric.Family.chartGramOnE_joint_contDiffOn S.metric (Icc c b)
    (solution_metricCLMSection_contMDiffOn_closed S hS hac hcb hslab hreg) p i j

end DifferentialGeometry.RicciFlow

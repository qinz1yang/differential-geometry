module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.FlowLayerAncientLimit
public import DifferentialGeometry.Topology.Exhaustion.Constant
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps

open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

noncomputable def ofDiffeomorphFamily
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {subseq : Nat -> Nat}
    (phi : forall k : Nat,
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      Diffeomorph I I P.M (X.term (subseq k)).M (∞ : WithTop ℕ∞))
    (hbase : forall k : Nat,
      letI : TopologicalSpace P.M := P.topology
      letI : ChartedSpace H P.M := P.charted
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      phi k P.basepoint = (X.term (subseq k)).basepoint) :
    PointedCGHMaps (I := I) X P subseq := by
  classical
  letI : TopologicalSpace P.M := P.topology
  letI : ChartedSpace H P.M := P.charted
  let psi : forall k : Nat,
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      PartialDiffeomorph I I P.M (X.term (subseq k)).M (∞ : WithTop ℕ∞) :=
    fun k => by
      letI : TopologicalSpace (X.term (subseq k)).M := (X.term (subseq k)).topology
      letI : ChartedSpace H (X.term (subseq k)).M := (X.term (subseq k)).charted
      exact (phi k).toPartialDiffeomorph
  refine ⟨psi, ?_, ?_, ?_⟩
  · have hsrc : (fun k : Nat => (psi k).source) = fun _ : Nat => (Set.univ : Set P.M) := by
      funext k
      exact (by simp [psi, Diffeomorph.toPartialDiffeomorph])
    rw [hsrc]
    exact _root_.DifferentialGeometry.Topology.ExhaustsByOpen.univ P.M
  · intro k
    have h : (psi k).source = (Set.univ : Set P.M) := by
      exact (by simp [psi, Diffeomorph.toPartialDiffeomorph])
    rw [h]
    exact Set.mem_univ _
  · intro k
    exact (by
      change (phi k) P.basepoint = (X.term (subseq k)).basepoint
      exact hbase k)

end Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

noncomputable def SameManifoldFlowSeq.windowPointedManifold
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (p : M) (g : SmoothRiemannianMetric I M) :
    PointedRiemannianManifold.{u, uE, uH} (I := I) :=
  letI : T2Space (TangentBundle I M) := Y.t2TangentBundle
  { M := M, basepoint := p, metric := g }

structure SameManifoldLimitEquationData
    (gInf : Real -> SmoothRiemannianMetric I M)
    (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval) where
  solution : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)
  isSolution : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) solution D
  agrees : forall t : Real, t ∈ D.carrier -> solution.metric t = gInf t

namespace SameManifoldLimitEquationData

omit [SigmaCompactSpace M] in
noncomputable def ofSolution (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : DifferentialGeometry.RicciFlow.IsSolutionOn (I := I) S D) :
    SameManifoldLimitEquationData (I := I) (fun t => S.metric t) D where
  solution := S
  isSolution := hS
  agrees _ _ := rfl

end SameManifoldLimitEquationData

noncomputable def SameManifoldFlowSeq.sameManifoldLimitEquationDataTerm
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (n : Nat) :
    SameManifoldLimitEquationData (I := I) (Y.metricFamily n) (arcInterval (Y.horizon n)) :=
  SameManifoldLimitEquationData.ofSolution (I := I) (arcInterval (Y.horizon n))
    (Y.solution n) (Y.isSolution n)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

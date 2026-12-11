module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.FlowLayerAncientLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SameManifoldWindowCompactness.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.MaximalPointSlabLimit
public import DifferentialGeometry.Topology.Exhaustion.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.JetConvergence
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section

namespace DifferentialGeometry
namespace Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps

open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

@[simp] theorem ofDiffeomorphFamily_map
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
      phi k P.basepoint = (X.term (subseq k)).basepoint)
    (k : Nat) (x : P.M) :
    (PointedCGHMaps.ofDiffeomorphFamily (I := I) phi hbase).map k x = phi k x := by
  rfl

end Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps
end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [T2Space M] [SigmaCompactSpace M]

theorem SameManifoldFlowSeq.nonempty_pointedCGHMaps_windowSeq_of_diffeomorphFamily
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop) (m : Nat)
    (p : M) (g : SmoothRiemannianMetric I M) (subseq : Nat -> Nat)
    (phi : Nat -> Diffeomorph I I M M (∞ : WithTop ℕ∞))
    (hbase : forall k : Nat,
      phi k p = (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq k)) :
    Nonempty (PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
      (Y.windowPointedManifold p g) subseq) :=
  ⟨PointedCGHMaps.ofDiffeomorphFamily (I := I)
    (X := Y.toFiniteArcFlowSeq.windowSeq hT m) (fun k => phi k) hbase⟩

theorem SameManifoldFlowSeq.nonempty_pointedCGHMaps_windowSeq_of_basepoint_eq
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop) (m : Nat)
    (p : M) (g : SmoothRiemannianMetric I M) (subseq : Nat -> Nat)
    (hbase : forall k : Nat,
      (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq k) = p) :
    Nonempty (PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
      (Y.windowPointedManifold p g) subseq) := by
  refine SameManifoldFlowSeq.nonempty_pointedCGHMaps_windowSeq_of_diffeomorphFamily
    (I := I) Y hT m p g subseq
    (fun _ => Diffeomorph.refl I M (∞ : WithTop ℕ∞)) ?_
  intro k
  rw [Diffeomorph.coe_refl]
  exact (hbase k).symm

theorem SameManifoldFlowSeq.basepoint_eq_map_basepoint
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop) (m : Nat)
    (p : M) (g : SmoothRiemannianMetric I M) {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
      (Y.windowPointedManifold p g) subseq) (k : Nat) :
    (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq k) = Phi.map k p :=
  (Phi.basepoint_map k).symm

theorem SameManifoldFlowSeq.basepoint_eq_of_map_basepoint_fixing
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop) (m : Nat)
    (p : M) (g : SmoothRiemannianMetric I M) {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
      (Y.windowPointedManifold p g) subseq)
    (hfix : forall k : Nat, Phi.map k p = p) (k : Nat) :
    (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq k) = p :=
  (SameManifoldFlowSeq.basepoint_eq_map_basepoint (I := I) Y hT m p g Phi k).trans (hfix k)

theorem SameManifoldFlowSeq.basepoints_eq_of_map_basepoint_fixing
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop) (m : Nat)
    (p : M) (g : SmoothRiemannianMetric I M) {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
      (Y.windowPointedManifold p g) subseq)
    (hfix : forall k : Nat, Phi.map k p = p) (k l : Nat) :
    (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq k) =
      (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq l) :=
  (SameManifoldFlowSeq.basepoint_eq_of_map_basepoint_fixing (I := I) Y hT m p g Phi hfix k).trans
    (SameManifoldFlowSeq.basepoint_eq_of_map_basepoint_fixing (I := I) Y hT m p g Phi hfix l).symm

theorem SameManifoldFlowSeq.false_of_map_basepoint_fixing_of_basepoint_ne
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (hT : Tendsto Y.horizon atTop atTop) (m : Nat)
    (p : M) (g : SmoothRiemannianMetric I M) {subseq : Nat -> Nat}
    (Phi : PointedCGHMaps (I := I) (Y.toFiniteArcFlowSeq.windowSeq hT m)
      (Y.windowPointedManifold p g) subseq)
    (hfix : forall k : Nat, Phi.map k p = p) (k : Nat)
    (hne : (Y.toFiniteArcFlowSeq.windowSeq hT m).basepoint (subseq k) ≠ p) : False :=
  hne (SameManifoldFlowSeq.basepoint_eq_of_map_basepoint_fixing (I := I) Y hT m p g Phi hfix k)

theorem SameManifoldFlowSeq.tendsto_scalar_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (gRef : SmoothRiemannianMetric I M) (x : M)
    (gInf : SmoothRiemannianMetric I M) (subseq : Nat -> Nat) (t : Real)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (((Y.solution (subseq k)).metric t).inner x ξ ξ))
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a ((Y.solution (subseq k)).metric t) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 ->
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a ((Y.solution (subseq k)).metric t) gInf gRef x < ε) :
    Tendsto (fun k : Nat => (Y.solution (subseq k)).scalar t x) atTop
      (nhds (metricScalarAt (I := I) gInf x)) := by
  have h := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.tendsto_metricScalarAt_of_jetConvergence (I := I) gRef x
    (fun k => (Y.solution (subseq k)).metric t) gInf lam B hlam hB
    hlowSeq hlowInf hbddSeq hbddInf hconv
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar,
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using h

theorem SameManifoldFlowSeq.tendsto_ricciAt_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (gRef : SmoothRiemannianMetric I M) (x : M)
    (gInf : SmoothRiemannianMetric I M) (subseq : Nat -> Nat) (t : Real)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (((Y.solution (subseq k)).metric t).inner x ξ ξ))
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a ((Y.solution (subseq k)).metric t) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 ->
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a ((Y.solution (subseq k)).metric t) gInf gRef x < ε)
    (v w : TangentSpace I x) :
    Tendsto (fun k : Nat =>
        metricRicciAt (I := I) ((Y.solution (subseq k)).metric t) x (vec2 v w)) atTop
      (nhds (metricRicciAt (I := I) gInf x (vec2 v w))) :=
  DifferentialGeometry.Geometry.Metric.Convergence.Curvature.tendsto_metricRicciAt_of_jetConvergence (I := I) gRef x
    (fun k => (Y.solution (subseq k)).metric t) gInf lam B hlam hB
    hlowSeq hlowInf hbddSeq hbddInf hconv v w

theorem SameManifoldFlowSeq.tendsto_ricciNorm_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (Y : SameManifoldFlowSeq.{u, uE, uH} I M) (gRef : SmoothRiemannianMetric I M) (x : M)
    (gInf : SmoothRiemannianMetric I M) (subseq : Nat -> Nat) (t : Real)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (((Y.solution (subseq k)).metric t).inner x ξ ξ))
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a ((Y.solution (subseq k)).metric t) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 ->
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) a ((Y.solution (subseq k)).metric t) gInf gRef x < ε) :
    Tendsto (fun k : Nat => DifferentialGeometry.Geometry.Metric.Family.ricciNorm (I := I) (Y.solution (subseq k)) t x) atTop
      (nhds (normSq0S (I := I) gInf x 2 (metricRicci (I := I) (M := M) gInf x))) := by
  have h := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.tendsto_metricRicciNormSq_of_jetConvergence (I := I) gRef x
    (fun k => (Y.solution (subseq k)).metric t) gInf lam B hlam hB
    hlowSeq hlowInf hbddSeq hbddInf hconv
  simpa only [DifferentialGeometry.Geometry.Metric.Family.ricciNorm, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Covering.GoodCovering.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
public import DifferentialGeometry.Topology.MetricSpace.OrderedNet

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov
namespace Covering.GoodCovering
namespace OrderedNet

open _root_.Metric Set
open scoped _root_.Bundle _root_.Manifold ContDiff

variable {M : Type*} [MetricSpace M] [ProperSpace M]

end OrderedNet

section SeqInstantiation

universe u' uE' uH'

variable {E : Type uE'} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH'} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]
variable {X : CheegerGromov.Pointed.PointedRiemannianSeq.{u', uE', uH'} (I := I)}

noncomputable def orderedNet (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X) (D : Real)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (k α : Nat) :
    List ((X.obj k).M) :=
  letI : MetricSpace (X.obj k).M := (P k).ms
  haveI : ProperSpace (X.obj k).M := (P k).proper
  Metric.OrderedNet.netList (X.obj k).basepoint (hd.lambda D) (hd.lambda_continuous D) α

omit [CompleteSpace E] in
theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.ProperMetricOn.dist_eq (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X)
    (hre : hd.RealizesDistance) (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k))
    (k : Nat) (x y : (X.obj k).M) :
    (letI : MetricSpace (X.obj k).M := (P k).ms
     dist x y) = hd.dist k x y := by
  have h1 := (P k).realizes x y
  have h2 := hre.edist_eq k x y
  rw [h1] at h2
  exact (ENNReal.ofReal_eq_ofReal_iff
    (letI : MetricSpace (X.obj k).M := (P k).ms
     dist_nonneg) (hre.dist_nonneg k x y)).mp h2

omit [CompleteSpace E] in
theorem packingBound_pack (hd : BoundedGeometry.InjectivityRadiusDecay (I := I) X)
    (hre : hd.RealizesDistance) {D : Real} (pb : hd.PackingBound D)
    (P : ∀ k : Nat, CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) (X.obj k)) (k : Nat) :
    letI : MetricSpace (X.obj k).M := (P k).ms
    ∀ (r : Real) (J : Finset ((X.obj k).M)),
      (∀ x ∈ J, dist x (X.obj k).basepoint ≤ r) →
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → hd.lambda D r ≤ dist x y) → J.card ≤ pb.A r := by
  let : MetricSpace (X.obj k).M := (P k).ms
  intro r J hJr hJsep
  refine pb.card_le k r J (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · rw [← CheegerGromov.Pointed.Metric.ProperMetricOn.dist_eq hd hre P k]
    exact hJr x hx
  · rw [← CheegerGromov.Pointed.Metric.ProperMetricOn.dist_eq hd hre P k]
    exact hJsep x hx y hy hxy

end SeqInstantiation

end Covering.GoodCovering
end DifferentialGeometry.Geometry.Compactness.CheegerGromov

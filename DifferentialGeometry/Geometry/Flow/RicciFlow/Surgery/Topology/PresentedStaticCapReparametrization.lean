module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CappingReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapWitnessReparametrization
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {t₀ t₁ : ℝ}
  (E : EventData.MetricCutCapEvent P Q t₀ t₁)
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {η δ : ℝ} {order : ℕ}
  {neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck E.terminal.metric δ order}
  (b : E.RetainedBoundaryIndex)
  (S : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness neck fixed D m η)
  (K : DifferentialGeometry.Topology.ThreeManifold.Capping E.transition.trace.tubes E.capped.Carrier)
  (B : E.transition.trace.tubes.Boundary → Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (a : E.transition.trace.tubes.Boundary → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
  (hboundary : ∀ c y, B c (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a c y))
  (hK : E.transition.trace.capping =
    K.reparametrizeCaps B (fun c => (a c).toHomeomorph) hboundary)
  (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  (hB : ∀ x : Topology.Manifold.ThreeBall, (B b.1 x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A x)
  (inclusion : C(S.Output, Q.Carrier))
  (hinc : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ inclusion)
  (hmetric : ∀ x V W, S.metric.inner x V W =
    E.outputMetric.inner (inclusion x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel inclusion x V)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel inclusion x W))
  (hattach : (S.attaching : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) = K.attaching b.1)
  (hcap : ∀ x : Topology.Manifold.ThreeBall, E.transition.trace.presentation (K.cap b.1 x) =
    Sum.inl (inclusion (S.cap x)))
  (point : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ → E.transition.trace.tubes.core)
  (hpoint : ∀ x (hx : x.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), (point x).1 = (neck.chart ⟨x.1, hx⟩).1)
  (hretained : ∀ x, E.transition.trace.presentation (K.coreInclusion (point x)) =
    Sum.inl (inclusion (S.retained x)))

include hB hboundary in
theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.sphere_reparametrization_coe (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : (a b.1 y : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A y := by
  have h : (B b.1 (Topology.Manifold.sphereToThreeBall y) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A y :=
    hB (Topology.Manifold.sphereToThreeBall y)
  exact Eq.ndrec (motive := fun x : Topology.Manifold.ThreeBall => (x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A y)
    h (hboundary b.1 y)

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping : EventData.MetricCutCapEvent.PresentedStaticCap E fixed D m η b := by
  let ha := EventData.MetricCutCapEvent.sphere_reparametrization_coe E b B a hboundary A hB
  let S' := S.reparametrizeCapOfLinearIsometry A (a b.1) ha
  refine
    { delta := δ
      order := order
      neck := neck
      witness := S'
      inclusion := inclusion
      inclusion_smooth := hinc
      inclusion_metric := hmetric
      cap_eq := ?_
      attaching_eq := ?_
      retainedPoint := fun x => ⟨point x, ?_⟩
      retained_point_eq := hpoint
      retained_eq := ?_ }
  · intro x
    rw [hK]
    change E.transition.trace.presentation (K.cap b.1 (B b.1 x)) =
      Sum.inl (inclusion (S'.cap x))
    rw [S.reparametrizeCapOfLinearIsometry_cap_eq_of_coe_eq A (a b.1) ha (B b.1) hB]
    exact hcap (B b.1 x)
  · funext y
    rw [hK]
    change S.attaching (a b.1 y) = K.attaching b.1 (a b.1 y)
    exact congrFun hattach (a b.1 y)
  · change ∃ q, E.transition.trace.presentation
      (E.transition.trace.capping.coreInclusion (point x)) = Sum.inl q
    refine ⟨inclusion (S.retained x), ?_⟩
    rw [hK]
    exact hretained x
  · intro x
    change E.transition.trace.presentation
        (E.transition.trace.capping.coreInclusion (point x)) =
      Sum.inl (inclusion (S.retained x))
    rw [hK]
    exact hretained x

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping_cap (x : Topology.Manifold.ThreeBall) :
    (EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.cap x = S.cap (B b.1 x) := by
  exact S.reparametrizeCapOfLinearIsometry_cap_eq_of_coe_eq A (a b.1)
    (EventData.MetricCutCapEvent.sphere_reparametrization_coe E b B a hboundary A hB) (B b.1) hB x

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping_metric :
    (EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.metric = S.metric := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping_inclusion :
    (EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping E b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).inclusion = inclusion := rfl

end MetricCutCapEvent

variable (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D : ℝ} {m : ℕ} {η δ : ℝ} {order : ℕ}
  {neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ order}
  (b : (H.event i).RetainedBoundaryIndex)
  (S : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapWitness neck fixed D m η)
  (K : DifferentialGeometry.Topology.ThreeManifold.Capping (H.event i).transition.trace.tubes (H.event i).capped.Carrier)
  (B : (H.event i).transition.trace.tubes.Boundary → Topology.Manifold.ThreeBall ≃ₜ Topology.Manifold.ThreeBall)
  (a : (H.event i).transition.trace.tubes.Boundary → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2)
  (hboundary : ∀ c y, B c (Topology.Manifold.sphereToThreeBall y) = Topology.Manifold.sphereToThreeBall (a c y))
  (hK : (H.event i).transition.trace.capping =
    K.reparametrizeCaps B (fun c => (a c).toHomeomorph) hboundary)
  (A : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
  (hB : ∀ x : Topology.Manifold.ThreeBall, (B b.1 x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) = A x)
  (inclusion : C(S.Output, (H.stage i.succ).Carrier))
  (hinc : IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ inclusion)
  (hmetric : ∀ x V W, S.metric.inner x V W =
    (H.event i).outputMetric.inner (inclusion x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel inclusion x V)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel inclusion x W))
  (hattach : (S.attaching : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) = K.attaching b.1)
  (hcap : ∀ x : Topology.Manifold.ThreeBall, (H.event i).transition.trace.presentation (K.cap b.1 x) =
    Sum.inl (inclusion (S.cap x)))
  (point : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar δ → (H.event i).transition.trace.tubes.core)
  (hpoint : ∀ x (hx : x.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), (point x).1 = (neck.chart ⟨x.1, hx⟩).1)
  (hretained : ∀ x, (H.event i).transition.trace.presentation (K.coreInclusion (point x)) =
    Sum.inl (inclusion (S.retained x)))

def PresentedStaticCap.ofReparametrizedCapping : PresentedStaticCap H i fixed D m η b :=
  EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping (H.event i) b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_cap (x : Topology.Manifold.ThreeBall) :
    (PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.cap x = S.cap (B b.1 x) := by
  exact EventData.MetricCutCapEvent.PresentedStaticCap.ofReparametrizedCapping_cap (H.event i) b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained x

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_metric :
    (PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).witness.metric = S.metric := rfl

@[simp] theorem PresentedStaticCap.ofReparametrizedCapping_inclusion :
    (PresentedStaticCap.ofReparametrizedCapping H i b S K B a hboundary hK A hB inclusion hinc hmetric hattach hcap point hpoint hretained).inclusion = inclusion := rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurvivorDiffeomorphism
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Connected
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.ThreeManifold.CapCoreGeometry
public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem wholeComponent_survivor (E : MetricCutCapEvent P Q a s) {p : P.Carrier}
    {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (hcomp : connectedComponent p ⊆ interior (Subtype.val '' E.old)) :
    ∃ J : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier Q.Carrier ∞,
      J p = q ∧ connectedComponent p ⊆ J.source ∧
      (J : P.Carrier → Q.Carrier) '' connectedComponent p = connectedComponent q ∧
      (∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ J.source →
        ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          E.outputMetric.inner (J x) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w) ∧
      ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ t in 𝓝[<] s,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => E.incoming.flow.metric t)
          (fun _ => E.outputMetric) J (connectedComponent p) {0} k δ) := by
  have : LocallyConnectedSpace P.Carrier := ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  obtain ⟨J, hJsrc, hJ, -, hiso⟩ := E.exists_survivorJ hcross
  have hsub : connectedComponent p ⊆ J.source := hJsrc ▸ hcomp
  have hΩ : connectedComponent p ⊆ E.incoming.terminalRegularOpen :=
    hcomp.trans (interior_subset.trans E.image_old_subset_terminalRegularOpen)
  refine ⟨J, hJ, hsub, ?_, hiso, fun k δ hδ => ?_⟩
  · rw [DifferentialGeometry.Topology.ThreeManifold.PartialDiffeomorph.image_connectedComponent_of_subset_source J hsub, hJ]
  · let U : Opens P.Carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
    exact E.eventually_comparison_of_terminal J U
      isClosed_connectedComponent.isCompact subset_rfl hsub hΩ
      (fun x hx hxK => hiso x hx (hsub hxK)) k hδ

theorem positiveComponent_of_survivor (E : MetricCutCapEvent P Q a s) {p : P.Carrier}
    {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (hcomp : connectedComponent p ⊆ interior (Subtype.val '' E.old))
    (data : Geometry.Neck.PositiveComponent (M := P.Carrier) (connectedComponent p)) :
    Nonempty (Geometry.Neck.PositiveComponent (M := Q.Carrier) (connectedComponent q)) := by
  obtain ⟨J, -, hsub, himage, -, -⟩ := E.wholeComponent_survivor hcross hcomp
  rw [← himage]
  exact Geometry.Neck.positiveComponent_transport_of_partialDiffeomorph_lift data J hsub



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

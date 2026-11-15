module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurvivorDiffeomorphism
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Connected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem image_connectedComponent_of_subset_source {M N : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [CompactSpace M] [TopologicalSpace N] [ChartedSpace ThreeSpace N]
    [T2Space N] (e : PartialDiffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel M N ∞) {x : M}
    (h : connectedComponent x ⊆ e.source) :
    (e : M → N) '' connectedComponent x = connectedComponent (e x) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
  exact OpenPartialHomeomorph.image_connectedComponent e.toOpenPartialHomeomorph
    isClosed_connectedComponent.isCompact h

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ}

theorem wholeComponent_survivor (E : MetricCutCapEvent P Q a s) {p : P.Carrier}
    {q : Q.Carrier} (hcross : E.RegularCrossing p q)
    (hcomp : connectedComponent p ⊆ interior (Subtype.val '' E.old)) :
    ∃ J : PartialDiffeomorph ThreeModel ThreeModel P.Carrier Q.Carrier ∞,
      J p = q ∧ connectedComponent p ⊆ J.source ∧
      (J : P.Carrier → Q.Carrier) '' connectedComponent p = connectedComponent q ∧
      (∀ (x : P.Carrier) (hx : x ∈ E.incoming.terminalRegularOpen), x ∈ J.source →
        ∀ v w : TangentSpace ThreeModel x,
          E.outputMetric.inner (J x) (mfderiv ThreeModel ThreeModel J x v)
            (mfderiv ThreeModel ThreeModel J x w) = E.terminal.metric.inner ⟨x, hx⟩ v w) ∧
      ∀ (k : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ t in 𝓝[<] s,
        Nonempty (Geometry.Metric.Comparison.MetricComparisonOn (fun _ => E.incoming.flow.base.metric t)
          (fun _ => E.outputMetric) J (connectedComponent p) {0} k δ) := by
  have : LocallyConnectedSpace P.Carrier := ChartedSpace.locallyConnectedSpace ThreeSpace P.Carrier
  obtain ⟨J, hJsrc, hJ, -, hiso⟩ := E.exists_survivorJ hcross
  have hsub : connectedComponent p ⊆ J.source := hJsrc ▸ hcomp
  have hΩ : connectedComponent p ⊆ E.incoming.terminalRegularOpen :=
    hcomp.trans (interior_subset.trans E.image_old_subset_terminalRegularOpen)
  refine ⟨J, hJ, hsub, ?_, hiso, fun k δ hδ => ?_⟩
  · rw [image_connectedComponent_of_subset_source J hsub, hJ]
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
  exact Geometry.Neck.positiveComponent_transport_of_partialDiffeomorph data J hsub

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

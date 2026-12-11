module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import DifferentialGeometry.Geometry.Neck.ConformalCoordinate
public import DifferentialGeometry.Geometry.Neck.CapCoordinates
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import DifferentialGeometry.Topology.ThreeManifold.CutBandFrontier
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Analysis.Matrix.Continuity

public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem oldOutput_injective : Function.Injective E.oldOutput := by
  intro x y hxy
  have hpres : E.transition.trace.presentation (E.transition.trace.capping.coreInclusion x.1) =
      E.transition.trace.presentation (E.transition.trace.capping.coreInclusion y.1) := by
    rw [E.oldOutput_eq, E.oldOutput_eq, hxy]
  exact Subtype.ext (E.transition.trace.capping.coreEmbedding.injective
    (E.transition.trace.presentation.injective hpres))

theorem regularCrossing_right_unique {p : P.Carrier} {q r : Q.Carrier}
    (hq : E.RegularCrossing p q) (hr : E.RegularCrossing p r) : q = r := by
  obtain ⟨x, _, hxp, hxq⟩ := hq
  obtain ⟨y, _, hyp, hyr⟩ := hr
  have hxy : x = y := Subtype.ext (Subtype.ext (hxp.trans hyp.symm))
  subst y
  exact hxq.symm.trans hyr

theorem regularCrossing_left_unique {p r : P.Carrier} {q : Q.Carrier}
    (hp : E.RegularCrossing p q) (hr : E.RegularCrossing r q) : p = r := by
  obtain ⟨x, _, hxp, hxq⟩ := hp
  obtain ⟨y, _, hyr, hyq⟩ := hr
  have hxy := E.oldOutput_injective (hxq.trans hyq.symm)
  subst y
  exact hxp.symm.trans hyr



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end

section

open Set

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

theorem oldOutput_eq_iff_of_regularCrossing (z : E.old) {p : P.Carrier} {q : Q.Carrier}
    (hcross : E.RegularCrossing p q) : E.oldOutput z = q ↔ z.val.val = p := by
  obtain ⟨w, _, hwp, hwq⟩ := hcross
  constructor
  · intro hz
    have hzw := E.oldOutput_injective (hz.trans hwq.symm)
    exact (congrArg (fun z : E.old => z.val.val) hzw).trans hwp
  · intro hz
    have hzw : z = w := Subtype.ext (Subtype.ext (hz.trans hwp.symm))
    exact (congrArg E.oldOutput hzw).trans hwq

theorem mem_image_iff_of_admissible_node {X : Type v}
    (f : X → P.Carrier) (g : X → Q.Carrier) (K : Set X)
    (hcross : ∀ x ∈ K, E.RegularCrossing (f x) (g x))
    {p : P.Carrier} {q : Q.Carrier}
    (hnode : ∃ z : E.old, z.val.val = p ∧ E.oldOutput z = q) :
    q ∈ g '' K ↔ p ∈ f '' K := by
  obtain ⟨z, rfl, rfl⟩ := hnode
  constructor
  · rintro ⟨x, hx, hq⟩
    exact ⟨x, hx, ((E.oldOutput_eq_iff_of_regularCrossing z (hcross x hx)).mp hq.symm).symm⟩
  · rintro ⟨x, hx, hp⟩
    exact ⟨x, hx, ((E.oldOutput_eq_iff_of_regularCrossing z (hcross x hx)).mpr hp.symm).symm⟩



end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

end

open Set

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem disjoint_old_image_of_discarded_core
    (E : MetricCutCapEvent P Q a s) {X : Type v} (f : X → P.Carrier) (K : Set X)
    (hdiscard : ∀ x ∈ K, ∃ z : E.transition.trace.tubes.core, z.val = f x ∧
      ∃ d : E.discarded.Carrier,
        E.transition.trace.presentation (E.transition.trace.capping.coreInclusion z) = Sum.inr d) :
    Disjoint (f '' K) (range (fun z : E.old => z.val.val)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy⟩
  obtain ⟨z, hz, d, hd⟩ := hdiscard x hx
  have heq : z = y.val := Subtype.ext (hz.trans hy.symm)
  rw [heq] at hd
  exact Sum.inr_ne_inl (hd.symm.trans (E.oldOutput_eq y))

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent

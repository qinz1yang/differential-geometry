module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.AddCircle
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic

@[expose] public section

noncomputable section
open Set Topology
open DifferentialGeometry.Topology

theorem ContinuousOn.eventually_sub_eq_of_circleProjection_eq {X : Type*}
    [TopologicalSpace X] {Q : Set X} {g h : X → ℝ} (hg : ContinuousOn g Q)
    (hh : ContinuousOn h Q)
    (hcoe : ∀ y ∈ Q, (g y : loopCircle) = (h y : loopCircle)) {x : X} (hx : x ∈ Q) :
    ∀ᶠ y in 𝓝[Q] x, g y - g x = h y - h x := by
  have hcov : IsCoveringMap (fun t : ℝ => (t : loopCircle)) :=
    AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨U, hU, hxU, hinj⟩ := hcov.isLocalHomeomorph.isLocallyInjective (g x)
  have ht : ContinuousWithinAt (fun y => h y + g x - h x) Q x :=
    ((hh x hx).add continuousWithinAt_const).sub continuousWithinAt_const
  have htU : ∀ᶠ y in 𝓝[Q] x, h y + g x - h x ∈ U := by
    apply ht.preimage_mem_nhdsWithin
    exact hU.mem_nhds (by simpa only [add_sub_cancel_left] using hxU)
  filter_upwards [(hg x hx).preimage_mem_nhdsWithin (hU.mem_nhds hxU), htU,
    self_mem_nhdsWithin] with y hyU hyU' hyQ
  have hycoe : (g y : loopCircle) = ((h y + g x - h x : ℝ) : loopCircle) := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, hcoe y hyQ, hcoe x hx,
      add_sub_cancel_right]
  have hy := hinj hyU hyU' hycoe
  linarith

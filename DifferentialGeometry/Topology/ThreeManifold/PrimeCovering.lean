module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Covering.RegionDescent
public import DifferentialGeometry.Topology.Covering.SphereLifts
public import DifferentialGeometry.Topology.FiberBundle.Separation
public import DifferentialGeometry.Topology.LoopSpace.FamilySphere
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.SphereSeparation.Innermost
public import DifferentialGeometry.Topology.SphereSeparation.SmoothSchoenfliesBallFilling
public import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Irreducible
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenflies

public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem exists_innermost_lift {ι : Type*} [Nonempty ι]
    (f : ι → sphere (0 : E3) 1 → E3)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hdis : Pairwise fun i j => Disjoint (range (f i)) (range (f j)))
    (z₀ : sphere (0 : E3) 1)
    (hfin : ∀ K : Set E3, IsCompact K → {i | f i z₀ ∈ K}.Finite) :
    ∃ i, ∃ D : E3 ≃ₘ[ℝ] E3, D '' sphere 0 1 = range (f i) ∧
      Disjoint (D '' ball 0 1) (⋃ j, range (f j)) := by
  classical
  let _ : ConnectedSpace (sphere (0 : E3) 1) := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) (0 : E3) zero_le_one)
  have hconn (i : ι) : IsConnected (range (f i)) :=
    isConnected_range (hf i).contMDiff.continuous
  let d (i : ι) := (SphereSeparation.smoothSphereSidesOpenThreeSpace (f i) (hf i)
    (Diffeomorph.refl (𝓡 3) E3 ∞)).toSphereSides
  have hcl (i : ι) : range (f i) ⊆ closure (d i).compactSide := by
    intro x hx
    rw [(d i).closure_compactSide]
    exact Or.inr hx
  obtain ⟨a₀⟩ := (inferInstance : Nonempty ι)
  let K₀ := closure (d a₀).compactSide
  let κ := {i // f i z₀ ∈ K₀}
  have : Finite κ := (hfin K₀ (d a₀).isCompact_closure_compactSide).to_subtype
  let k₀ : κ := ⟨a₀, hcl a₀ (mem_range_self z₀)⟩
  have : Nonempty κ := ⟨k₀⟩
  obtain ⟨i, hi, hin⟩ := SphereSeparation.exists_sphereSides_compactSide_disjoint_iUnion
    (fun k : κ => d k.1) (fun k => hconn k.1)
    (fun k l hkl => hdis (fun h => hkl (Subtype.ext h)))
  have hside (j : ι) (hj : j ≠ a₀) (x : E3) (hxj : x ∈ range (f j))
      (hx : x ∈ (d a₀).compactSide) : range (f j) ⊆ (d a₀).compactSide := by
    rcases (d a₀).subset_compactSide_or_subset_endSide (hconn j).isPreconnected
      (fun y hy hy' => (hdis hj).le_bot ⟨hy, hy'⟩) with h | h
    · exact h
    · exact (Set.disjoint_left.mp (d a₀).disjoint hx (h hxj)).elim
  have hsub : (d i.1).compactSide ⊆ (d a₀).compactSide := by
    by_cases hia : i.1 = a₀
    · rw [hia]
    · have hfi : f i.1 z₀ ∈ (d a₀).compactSide := by
        have h := i.2
        change f i.1 z₀ ∈ closure (d a₀).compactSide at h
        rw [(d a₀).closure_compactSide] at h
        exact h.resolve_right (fun h' => (hdis hia).le_bot ⟨mem_range_self z₀, h'⟩)
      have hmeet : ((d i.1).compactSide ∩ (d a₀).compactSide).Nonempty := by
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp (hcl i.1 (mem_range_self z₀)) _
          (d a₀).isOpen_compactSide hfi
        exact ⟨y, hy2, hy1⟩
      rcases (d i.1).disjoint_sides_nested (d a₀) (hdis hia) (hconn a₀) hmeet with
        ⟨h, -⟩ | ⟨h, -⟩
      · exact subset_closure.trans h
      · exfalso
        have hk : k₀ ≠ i := fun h' => hia (congrArg Subtype.val h').symm
        exact (hin k₀ hk).le_bot
          ⟨subset_closure (h (hcl a₀ (mem_range_self z₀))), mem_range_self z₀⟩
  have havoid : Disjoint (d i.1).compactSide (⋃ j, range (f j)) := by
    rw [Set.disjoint_left]
    intro x hx hxU
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxU
    by_cases hjK : f j z₀ ∈ K₀
    · exact hi.le_bot ⟨hx, mem_iUnion.mpr ⟨⟨j, hjK⟩, hj⟩⟩
    · apply hjK
      have hja : j ≠ a₀ := fun h => hjK (h ▸ hcl a₀ (mem_range_self z₀))
      exact subset_closure (hside j hja x hj (hsub hx) (mem_range_self z₀))
  have hSch : SphereSeparation.smoothSchoenfliesThree := by
    intro e he
    obtain ⟨D, hD⟩ := ThreeManifold.smooth_schoenflies_three e he
    exact ⟨D.toPartialDiffeomorph, subset_univ _, hD⟩
  obtain ⟨D, hD⟩ :=
    (SphereSeparation.smoothSchoenfliesThree_iff_smoothSchoenfliesBallFilling.mp hSch)
      (f i.1) (hf i.1)
  refine ⟨i.1, D, ?_, ?_⟩
  · calc D '' sphere (0 : E3) 1 = D.toHomeomorph '' frontier (ball (0 : E3) 1) := by
          rw [frontier_ball (0 : E3) one_ne_zero]
          rfl
      _ = frontier (D '' ball (0 : E3) 1) := D.toHomeomorph.image_frontier _
      _ = range (f i.1) := by
          rw [hD]
          exact (d i.1).frontier_compactSide
  · rw [hD]
    exact havoid

theorem sphereBoundsBall_of_isCoveringMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace E3 M] [T2Space M]
    {p : E3 → M} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p)
    (e : sphere (0 : E3) 1 → M) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    SphereBoundsBall e := by
  let z₀ : sphere (0 : E3) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨lifts, hbase, hemb, hproj, hdis, hcover⟩ :=
    exists_disjoint_smooth_sphere_lifts hp hlocal e he z₀
  have : Nonempty (p ⁻¹' {e z₀}) := by
    obtain ⟨y, hy⟩ := hsurj (e z₀)
    exact ⟨⟨y, hy⟩⟩
  have hfin (K : Set E3) (hK : IsCompact K) : {a | lifts a z₀ ∈ K}.Finite := by
    have : DiscreteTopology (p ⁻¹' {e z₀}) := (hp (e z₀)).discreteTopology_fiber
    have hclosed : IsClosed (p ⁻¹' {e z₀}) := isClosed_singleton.preimage hp.continuous
    have hc : IsCompact (((↑) : p ⁻¹' {e z₀} → E3) ⁻¹' K) :=
      hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have hset : {a | lifts a z₀ ∈ K} = ((↑) : p ⁻¹' {e z₀} → E3) ⁻¹' K := by
      ext a
      change lifts a z₀ ∈ K ↔ (a : E3) ∈ K
      rw [hbase]
    rw [hset]
    exact hc.finite_of_discrete
  obtain ⟨a, D, hDsphere, hDavoid⟩ := exists_innermost_lift lifts hemb hdis z₀ hfin
  let B := D '' ball (0 : E3) 1
  have hBopen : IsOpen B := D.toHomeomorph.isOpenMap _ isOpen_ball
  have hBconn : IsPreconnected B :=
    (convex_ball (0 : E3) 1).isPreconnected.image D D.continuous.continuousOn
  have hBclosure : closure B = D '' closedBall (0 : E3) 1 := by
    rw [← closure_ball (0 : E3) one_ne_zero]
    exact (D.toHomeomorph.image_closure _).symm
  have hBfront : frontier B = range (lifts a) := by
    rw [← hDsphere, ← frontier_ball (0 : E3) one_ne_zero]
    exact (D.toHomeomorph.image_frontier _).symm
  have hBavoid : Disjoint B (p ⁻¹' range e) := by
    rw [hcover]
    exact hDavoid
  have hinj := Covering.IsCoveringMap.injOn_closure_of_lifted_frontier hp he.isEmbedding.injective
    (hproj a) hBopen hBconn hBfront hBavoid
  have hcompinj : InjOn (p ∘ D) (closedBall (0 : E3) 1) := by
    intro z hz w hw hzw
    apply D.injective
    apply hinj
    · rw [hBclosure]
      exact mem_image_of_mem _ hz
    · rw [hBclosure]
      exact mem_image_of_mem _ hw
    · exact hzw
  have hcompLocal :
      IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (p ∘ D) (closedBall (0 : E3) 1) := by
    intro z
    exact (D.isLocalDiffeomorph z.val).comp (𝓡 3) M (hlocal (D z.val))
  obtain ⟨G, hGsrc, hG⟩ := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hcompLocal (isCompact_closedBall (0 : E3) 1) ⟨0, mem_closedBall_self zero_le_one⟩ hcompinj
  refine ⟨G, hGsrc, ?_⟩
  rw [hG, image_comp, hDsphere, ← range_comp]
  exact congrArg range (funext (hproj a))

theorem isIrreducible_of_isCoveringMap (P : ConnectedClosedOrientedManifold.{u} 3)
    {p : E3 → P.Carrier} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) : ThreeManifold.IsIrreducible P :=
  fun e he => sphereBoundsBall_of_isCoveringMap hp hsurj hlocal e he

end DifferentialGeometry.Topology.ThreeManifold

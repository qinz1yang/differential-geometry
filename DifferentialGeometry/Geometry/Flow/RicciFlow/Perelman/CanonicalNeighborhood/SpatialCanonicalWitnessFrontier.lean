module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessUniverseTransport
public import DifferentialGeometry.Topology.Connected.Basic
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessUniverseTransport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps C1 C2 : ℝ} {x : M} {U : Set M}

omit [SigmaCompactSpace M] in
theorem SpatialLocalNeck.not_isPreconnected_frontier (n : SpatialLocalNeck g eps x U) :
    ¬ IsPreconnected (frontier U) := by
  have hi : (11 : ℝ) < eps⁻¹ :=
    (lt_inv_comm₀ (by norm_num) n.neck.eps_pos).mpr (by linarith [n.neck.eps_small])
  have hsrc : ∀ a : ℝ, |a| ≤ 10 → (univ ×ˢ {a} : Set Cylinder) ⊆ n.neck.map.source := by
    intro a ha z hz
    refine n.neck.domain ⟨trivial, ?_, ?_⟩
    · rw [hz.2]
      linarith [(abs_le.mp ha).1]
    · rw [hz.2]
      linarith [(abs_le.mp ha).2]
  have hcont := n.neck.map.contMDiffOn_toFun.continuousOn
  have hcpt : ∀ a : ℝ, |a| ≤ 10 → IsCompact (n.neck.map '' (univ ×ˢ {a})) := fun a ha =>
    (isCompact_univ.prod isCompact_singleton).image_of_continuousOn (hcont.mono (hsrc a ha))
  have hm : |(-10 : ℝ)| ≤ 10 := by norm_num
  have hp : |(10 : ℝ)| ≤ 10 := by norm_num
  set A := n.neck.map '' (univ ×ˢ {(-10 : ℝ)}) with hA
  set B := n.neck.map '' (univ ×ˢ {(10 : ℝ)}) with hB
  have hfr : frontier U = A ∪ B := by
    rw [n.boundary_eq, hA, hB, ← image_union, ← prod_union]
    rfl
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
    have heq := n.neck.map.injOn (hsrc 10 hp hw) (hsrc (-10) hm hz) hzw
    have h2 := congrArg Prod.snd heq
    rw [hw.2, hz.2] at h2
    norm_num at h2
  have hne : ∀ a : ℝ, (n.neck.map '' (univ ×ˢ {a})).Nonempty := fun a =>
    ⟨_, ⟨(n.neck.center, a), ⟨trivial, rfl⟩, rfl⟩⟩
  intro hconn
  rw [hfr] at hconn
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn A B (hcpt _ hm).isClosed
      (hcpt _ hp).isClosed subset_rfl (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · obtain ⟨b, hb⟩ := hne 10
    exact hdisj.le_bot ⟨h (Or.inr hb), hb⟩
  · obtain ⟨a, ha⟩ := hne (-10)
    exact hdisj.le_bot ⟨ha, h (Or.inl ha)⟩

omit [T2Space M] [SigmaCompactSpace M] in
theorem SpatialLocalCap.isPreconnected_frontier (c : SpatialLocalCap g eps x U) :
    IsPreconnected (frontier U) := by
  have hsphere : PreconnectedSpace (Sphere 2) :=
    Subtype.preconnectedSpace (isConnected_sphere (E := EuclideanSpace ℝ (Fin 3)) (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by norm_num : (1 : ℕ) < 2 + 1)) 0 zero_le_one).isPreconnected
  have := hsphere
  rw [← c.outer_boundary]
  refine (isPreconnected_univ.prod isPreconnected_singleton).image _ ?_
  exact c.tubeMap.contMDiffOn_toFun.continuousOn.mono fun z hz =>
    c.tube_domain ⟨hz.1, by rw [hz.2]; exact ⟨zero_le_one, le_rfl⟩⟩

theorem SpatialCanonicalWitness.alternative_ne_neck_of_isPreconnected_frontier
    (W : SpatialCanonicalWitness g eps C1 C2 x) (h : IsPreconnected (frontier W.domain.carrier))
    (n : SpatialLocalNeck g eps x W.domain.carrier) : W.alternative ≠ SpatialCanonicalAlternative.neck n :=
  fun _ => Perelman.CanonicalNeighborhood.SpatialLocalNeck.not_isPreconnected_frontier n h

theorem SpatialCanonicalWitness.isPreconnected_frontier_of_not_neck {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps C1 C2 : ℝ} {x : M}
    (W : SpatialCanonicalWitness g eps C1 C2 x) (h : ∀ n, W.alternative ≠ SpatialCanonicalAlternative.neck n) :
    IsPreconnected (frontier W.domain.carrier) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ThreeSpace M
  cases hW : W.alternative with
  | neck n => exact absurd hW (h n)
  | cap c d => exact Perelman.CanonicalNeighborhood.SpatialLocalCap.isPreconnected_frontier c
  | positive whole _ _ =>
    rw [whole, isClopen_connectedComponent.frontier_eq]
    exact isPreconnected_empty
  | round whole _ =>
    rw [whole, isClopen_connectedComponent.frontier_eq]
    exact isPreconnected_empty

theorem SpatialCanonicalWitness.domain_scaleMetric (W : SpatialCanonicalWitness g eps C1 C2 x)
    (c : ℝ) (hc : 0 < c) : (W.scaleMetric c hc).domain = W.domain :=
  rfl

theorem SpatialCanonicalWitness.domain_enlargeConstants (W : SpatialCanonicalWitness g eps C1 C2 x)
    {C1' C2' : ℝ} (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') : (W.enlargeConstants h1 h2).domain = W.domain :=
  rfl

section Pushforward

universe v

attribute [local instance] DifferentialGeometry.Topology.uliftChartedSpace

variable {P : Type (max u v)} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P] {gP : SmoothRiemannianMetric CapCore.ThreeSpaceModel P}
  {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

theorem SpatialCanonicalWitness.pushforwardOfInjectiveULift_domain_carrier {f : N → P}
    (hf : IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ f) (hinj : Function.Injective f) {z : N}
    (W : SpatialCanonicalWitness (localPullMetric gP f hf) eps C1 C2 z) {R : ℝ}
    (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric gP f hf) z R)) :
    (Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforwardOfInjectiveULift hf hinj W hR hcpt).domain.carrier = f '' W.domain.carrier := by
  have key : ∀ {a b : P} (h : a = b) (W' : SpatialCanonicalWitness gP eps C1 C2 a),
      (h ▸ W').domain.carrier = W'.domain.carrier := by
    intro a b h W'
    subst h
    rfl
  unfold SpatialCanonicalWitness.pushforwardOfInjectiveULift
  rw [key]
  exact congrArg (fun F : N → P => F '' W.domain.carrier)
    (Classical.choose_spec
      (p := fun e : PartialDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel N P ∞ =>
        e.source = univ ∧ e.target = f '' univ ∧ (e : N → P) = f) _).2.2

theorem SpatialCanonicalWitness.isPreconnected_frontier_pushforwardOfInjectiveULift
    {f : N → P} (hf : IsLocalDiffeomorph CapCore.ThreeSpaceModel CapCore.ThreeSpaceModel ∞ f) (hinj : Function.Injective f) {z : N}
    (W : SpatialCanonicalWitness (localPullMetric gP f hf) eps C1 C2 z) {R : ℝ}
    (hR : 2 * W.radius < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric gP f hf) z R))
    (h : IsPreconnected (frontier W.domain.carrier)) :
    IsPreconnected (frontier (Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforwardOfInjectiveULift hf hinj W hR hcpt).domain.carrier) := by
  rw [Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.pushforwardOfInjectiveULift_domain_carrier hf hinj W hR hcpt]
  exact DifferentialGeometry.Topology.isPreconnected_frontier_image_of_injective hf hinj W.domain.compact h

end Pushforward

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

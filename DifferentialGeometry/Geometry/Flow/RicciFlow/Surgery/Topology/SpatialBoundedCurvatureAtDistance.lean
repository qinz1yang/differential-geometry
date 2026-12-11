module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Curvature.ScalarDistance
public import DifferentialGeometry.Geometry.Curvature.SumRangeInvSqrtPow
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

set_option autoImplicit false

noncomputable section

open Set Bundle
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps C C1 C2 : ℝ} {x : M} {U : Set M}

def _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.isWholeComponent :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative g eps C x U → Prop
  | DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive _ _ _ => True
  | DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round _ _ => True
  | _ => False

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.eq_connectedComponent_of_isWholeComponent
    (A : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative g eps C x U) (h : (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.isWholeComponent A)) :
    U = connectedComponent x := by
  cases A with
  | neck data => exact h.elim
  | cap data deep => exact h.elim
  | positive whole data sec => exact whole
  | round whole data => exact whole

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scalar_bounds_of_mem_ball
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) {z : M}
    (hz : z ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x (Real.sqrt (metricScalarAt g x))⁻¹) :
    C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g z ∧
      metricScalarAt g z ≤ C2 * metricScalarAt g x :=
  W.scalar_bounds z (W.ball_inside (riemannianBallOf_mono g x W.radius_lower hz))

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scalar_bounds_of_isWholeComponent
    (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) (h : (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.isWholeComponent W.alternative)) {z : M}
    (hz : riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g x z < ⊤) :
    C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g z ∧
      metricScalarAt g z ≤ C2 * metricScalarAt g x := by
  apply W.scalar_bounds z
  rw [(DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.eq_connectedComponent_of_isWholeComponent W.alternative) h]
  exact mem_connectedComponent_of_riemannianEDistOf_lt_top g hz

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.scalar_bounds_of_riemannianEDistOf_lt_of_spatialCanonicalWitness {q : ℝ} (hq : 0 ≤ q)
    (hC2 : 1 ≤ C2)
    (hW : ∀ x : M, q < metricScalarAt g x → Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)) :
    ∀ (n : ℕ) {y z : M}, C2 ^ n * q < metricScalarAt g y →
      riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y z < ENNReal.ofReal
        ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) / Real.sqrt (metricScalarAt g y)) →
      (C2 ^ n)⁻¹ * metricScalarAt g y ≤ metricScalarAt g z ∧
        metricScalarAt g z ≤ C2 ^ n * metricScalarAt g y :=
  scalar_bounds_of_riemannianEDistOf_lt_of_local_scalar_pinching hq hC2
    (fun x hx => (hW x hx).elim fun W _ hz => (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scalar_bounds_of_mem_ball W) hz)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ofReal_le_riemannianEDistOf_of_scalar_lt_of_spatialCanonicalWitness {q : ℝ}
    (hq : 0 ≤ q) (hC2 : 1 ≤ C2)
    (hW : ∀ x : M, q < metricScalarAt g x → Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x))
    (n : ℕ) {y z : M} (hz : C2 ^ n * q < metricScalarAt g z)
    (hyz : C2 ^ n * metricScalarAt g y < metricScalarAt g z) :
    ENNReal.ofReal ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) /
      Real.sqrt (metricScalarAt g z)) ≤ riemannianEDistOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y z := by
  by_contra hlt
  rw [not_le] at hlt
  rw [riemannianEDistOf_comm] at hlt
  have hlow := (DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.scalar_bounds_of_riemannianEDistOf_lt_of_spatialCanonicalWitness hq hC2 hW
    n hz hlt).1
  have hpow : (0 : ℝ) < C2 ^ n := pow_pos (zero_lt_one.trans_le hC2) n
  have h1 : metricScalarAt g z ≤ C2 ^ n * metricScalarAt g y := by
    have h2 := mul_le_mul_of_nonneg_left hlow hpow.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] at h2
  exact absurd hyz (not_lt.mpr h1)

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.exists_scalar_bound_at_distance_of_spatialCanonicalWitness (hC2 : 1 ≤ C2) {A : ℝ}
    (hA : A * (Real.sqrt C2 - 1) < Real.sqrt C2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (eps C1 q : ℝ), 0 ≤ q →
      (∀ x : M, q < metricScalarAt g x → Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)) →
      ∀ y : M, Q * q < metricScalarAt g y →
      ∀ z ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) g y (A / Real.sqrt (metricScalarAt g y)),
        Q⁻¹ * metricScalarAt g y ≤ metricScalarAt g z ∧
          metricScalarAt g z ≤ Q * metricScalarAt g y := by
  obtain ⟨Q, hQ, hQb⟩ :=
    exists_scalar_bound_at_distance_of_local_scalar_pinching (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hC2 hA
  refine ⟨Q, hQ, ?_⟩
  intro M _ _ _ _ _ g eps C1 q hq hW y hy z hz
  exact hQb g q hq
    (fun x hx => (hW x hx).elim fun W _ hz => (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.scalar_bounds_of_mem_ball W) hz) y hy z hz

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_bounds_of_riemannianEDistOf_lt_of_spatiallyCanonicalBefore
    {ε C1 C2 q t₀ t : ℝ} (ht : t ∈ Ioo a t₀) (hq : 0 ≤ q) (hC2 : 1 ≤ C2)
    (hG : G.SpatiallyCanonicalBefore ε C1 C2 q t₀) (n : ℕ) {y z : P.Carrier}
    (hy : C2 ^ n * q < G.flow.scalar t y)
    (hz : riemannianEDistOf (I := CapCore.ThreeSpaceModel) (G.flow.metric t) y z < ENNReal.ofReal
      ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) / Real.sqrt (G.flow.scalar t y))) :
    (C2 ^ n)⁻¹ * G.flow.scalar t y ≤ G.flow.scalar t z ∧
      G.flow.scalar t z ≤ C2 ^ n * G.flow.scalar t y :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.scalar_bounds_of_riemannianEDistOf_lt_of_spatialCanonicalWitness hq hC2
    (fun x hx => (hG x t ht hx).elim fun W _ => ⟨W⟩) n hy hz

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

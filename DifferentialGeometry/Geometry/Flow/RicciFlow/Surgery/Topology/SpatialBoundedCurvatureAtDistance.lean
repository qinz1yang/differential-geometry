module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Curvature.ScalarDistance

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

omit [FiniteDimensional ℝ E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mem_connectedComponent_of_riemannianEDistOf_lt_top (g : SmoothRiemannianMetric I M)
    {x z : M} (h : riemannianEDistOf (I := I) g x z < ⊤) : z ∈ connectedComponent x := by
  obtain ⟨γ, hγ0, hγ1, hγ, _⟩ := exists_lt_of_edistOf_lt g h
  have hpre : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have hx : x ∈ γ '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, hγ0⟩
  have hz : z ∈ γ '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, hγ1⟩
  exact hpre.subset_connectedComponent hx hz

end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps C C1 C2 : ℝ} {x : M} {U : Set M}

def _root_.DifferentialGeometry.Geometry.Neck.SpatialCanonicalAlternative.isWholeComponent :
    SpatialCanonicalAlternative g eps C x U → Prop
  | SpatialCanonicalAlternative.positive _ _ _ => True
  | SpatialCanonicalAlternative.round _ _ => True
  | _ => False

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialCanonicalAlternative.eq_connectedComponent_of_isWholeComponent
    (A : SpatialCanonicalAlternative g eps C x U) (h : (DifferentialGeometry.Geometry.Neck.SpatialCanonicalAlternative.isWholeComponent A)) :
    U = connectedComponent x := by
  cases A with
  | neck data => exact h.elim
  | cap data deep => exact h.elim
  | positive whole data sec => exact whole
  | round whole data => exact whole

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness.scalar_bounds_of_mem_ball
    (W : SpatialCanonicalWitness g eps C1 C2 x) {z : M}
    (hz : z ∈ riemannianBallOf (I := ThreeSpaceModel) g x (Real.sqrt (metricScalarAt g x))⁻¹) :
    C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g z ∧
      metricScalarAt g z ≤ C2 * metricScalarAt g x :=
  W.scalar_bounds z (W.ball_inside (riemannianBallOf_mono g x W.radius_lower hz))

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness.scalar_bounds_of_isWholeComponent
    (W : SpatialCanonicalWitness g eps C1 C2 x) (h : (DifferentialGeometry.Geometry.Neck.SpatialCanonicalAlternative.isWholeComponent W.alternative)) {z : M}
    (hz : riemannianEDistOf (I := ThreeSpaceModel) g x z < ⊤) :
    C2⁻¹ * metricScalarAt g x ≤ metricScalarAt g z ∧
      metricScalarAt g z ≤ C2 * metricScalarAt g x := by
  apply W.scalar_bounds z
  rw [(DifferentialGeometry.Geometry.Neck.SpatialCanonicalAlternative.eq_connectedComponent_of_isWholeComponent W.alternative) h]
  exact mem_connectedComponent_of_riemannianEDistOf_lt_top g hz

private theorem _root_.DifferentialGeometry.Geometry.Neck.sum_range_succ_inv_sqrt_pow (C2 : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (Real.sqrt C2 ^ k)⁻¹ =
      (Real.sqrt C2)⁻¹ * ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ + 1 := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_succ, mul_inv, pow_zero, inv_one]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem _root_.DifferentialGeometry.Geometry.Neck.one_le_sum_range_inv_sqrt_pow (C2 : ℝ) {n : ℕ} (hn : 0 < n) :
    1 ≤ ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, sum_range_succ_inv_sqrt_pow]
  have : 0 ≤ (Real.sqrt C2)⁻¹ * ∑ k ∈ Finset.range m, (Real.sqrt C2 ^ k)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) k))
  linarith

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_le_sum_range_inv_sqrt_pow {C2 A : ℝ} (hC2 : 1 ≤ C2)
    (hA : A * (Real.sqrt C2 - 1) < Real.sqrt C2) :
    ∃ n : ℕ, A ≤ ∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹ := by
  have hs : 1 ≤ Real.sqrt C2 := Real.one_le_sqrt.mpr hC2
  rcases hs.eq_or_lt with heq | hlt
  · obtain ⟨n, hn⟩ := exists_nat_ge A
    refine ⟨n, ?_⟩
    rw [← heq]
    simpa using hn
  · set s := Real.sqrt C2 with hsdef
    have hs0 : 0 < s := zero_lt_one.trans hlt
    set r := s⁻¹ with hr
    have hr0 : 0 ≤ r := inv_nonneg.mpr hs0.le
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hlt
    have hAr : A * (1 - r) < 1 := by
      have h1 : A * (1 - r) = (A * (s - 1)) / s := by
        rw [hr]
        field_simp
      rw [h1, div_lt_one hs0]
      exact hA
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hAr) hr1
    refine ⟨n, ?_⟩
    have hsum : ∑ k ∈ Finset.range n, (s ^ k)⁻¹ = (1 - r ^ n) / (1 - r) := by
      have hgeom := geom_sum_eq hr1.ne n
      have hrew : ∑ k ∈ Finset.range n, (s ^ k)⁻¹ = ∑ k ∈ Finset.range n, r ^ k :=
        Finset.sum_congr rfl fun k _ => by rw [hr, inv_pow]
      rw [hrew, hgeom]
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
      field_simp
      ring
    rw [hsum, le_div_iff₀ (sub_pos.mpr hr1)]
    linarith

theorem _root_.DifferentialGeometry.Geometry.Neck.scalar_bounds_of_riemannianEDistOf_lt_of_spatialCanonicalWitness {q : ℝ} (hq : 0 ≤ q)
    (hC2 : 1 ≤ C2)
    (hW : ∀ x : M, q < metricScalarAt g x → Nonempty (SpatialCanonicalWitness g eps C1 C2 x)) :
    ∀ (n : ℕ) {y z : M}, C2 ^ n * q < metricScalarAt g y →
      riemannianEDistOf (I := ThreeSpaceModel) g y z < ENNReal.ofReal
        ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) / Real.sqrt (metricScalarAt g y)) →
      (C2 ^ n)⁻¹ * metricScalarAt g y ≤ metricScalarAt g z ∧
        metricScalarAt g z ≤ C2 ^ n * metricScalarAt g y :=
  scalar_bounds_of_riemannianEDistOf_lt_of_local_scalar_pinching hq hC2
    (fun x hx => (hW x hx).elim fun W _ hz => (DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness.scalar_bounds_of_mem_ball W) hz)

theorem _root_.DifferentialGeometry.Geometry.Neck.ofReal_le_riemannianEDistOf_of_scalar_lt_of_spatialCanonicalWitness {q : ℝ}
    (hq : 0 ≤ q) (hC2 : 1 ≤ C2)
    (hW : ∀ x : M, q < metricScalarAt g x → Nonempty (SpatialCanonicalWitness g eps C1 C2 x))
    (n : ℕ) {y z : M} (hz : C2 ^ n * q < metricScalarAt g z)
    (hyz : C2 ^ n * metricScalarAt g y < metricScalarAt g z) :
    ENNReal.ofReal ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) /
      Real.sqrt (metricScalarAt g z)) ≤ riemannianEDistOf (I := ThreeSpaceModel) g y z := by
  by_contra hlt
  rw [not_le] at hlt
  rw [riemannianEDistOf_comm] at hlt
  have hlow := (scalar_bounds_of_riemannianEDistOf_lt_of_spatialCanonicalWitness hq hC2 hW
    n hz hlt).1
  have hpow : (0 : ℝ) < C2 ^ n := pow_pos (zero_lt_one.trans_le hC2) n
  have h1 : metricScalarAt g z ≤ C2 ^ n * metricScalarAt g y := by
    have h2 := mul_le_mul_of_nonneg_left hlow hpow.le
    rwa [← mul_assoc, mul_inv_cancel₀ hpow.ne', one_mul] at h2
  exact absurd hyz (not_lt.mpr h1)

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_scalar_bound_at_distance_of_spatialCanonicalWitness (hC2 : 1 ≤ C2) {A : ℝ}
    (hA : A * (Real.sqrt C2 - 1) < Real.sqrt C2) :
    ∃ Q : ℝ, 1 ≤ Q ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric ThreeSpaceModel M) (eps C1 q : ℝ), 0 ≤ q →
      (∀ x : M, q < metricScalarAt g x → Nonempty (SpatialCanonicalWitness g eps C1 C2 x)) →
      ∀ y : M, Q * q < metricScalarAt g y →
      ∀ z ∈ riemannianBallOf (I := ThreeSpaceModel) g y (A / Real.sqrt (metricScalarAt g y)),
        Q⁻¹ * metricScalarAt g y ≤ metricScalarAt g z ∧
          metricScalarAt g z ≤ Q * metricScalarAt g y := by
  obtain ⟨Q, hQ, hQb⟩ :=
    exists_scalar_bound_at_distance_of_local_scalar_pinching (I := ThreeSpaceModel) hC2 hA
  refine ⟨Q, hQ, ?_⟩
  intro M _ _ _ _ _ g eps C1 q hq hW y hy z hz
  exact hQb g q hq
    (fun x hx => (hW x hx).elim fun W _ hz => (DifferentialGeometry.Geometry.Neck.SpatialCanonicalWitness.scalar_bounds_of_mem_ball W) hz) y hy z hz

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem scalar_bounds_of_riemannianEDistOf_lt_of_spatiallyCanonicalBefore
    {ε C1 C2 q t₀ t : ℝ} (ht : t ∈ Ioo a t₀) (hq : 0 ≤ q) (hC2 : 1 ≤ C2)
    (hG : G.SpatiallyCanonicalBefore ε C1 C2 q t₀) (n : ℕ) {y z : P.Carrier}
    (hy : C2 ^ n * q < G.flow.scalar t y)
    (hz : riemannianEDistOf (I := ThreeSpaceModel) (G.flow.base.metric t) y z < ENNReal.ofReal
      ((∑ k ∈ Finset.range n, (Real.sqrt C2 ^ k)⁻¹) / Real.sqrt (G.flow.scalar t y))) :
    (C2 ^ n)⁻¹ * G.flow.scalar t y ≤ G.flow.scalar t z ∧
      G.flow.scalar t z ≤ C2 ^ n * G.flow.scalar t y :=
  scalar_bounds_of_riemannianEDistOf_lt_of_spatialCanonicalWitness hq hC2
    (fun x hx => (hG x t ht hx).elim fun W _ => ⟨W⟩) n hy hz

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

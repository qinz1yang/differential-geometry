module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart

@[expose] public section

set_option autoImplicit false

open Set
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M}

theorem SpatialNeck.scalar_le_on_union_region
    {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    {W V A : Set M} (hV : V ⊆ W ∪ A) (hp : p ∈ W)
    (hA : A ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    {B : ℝ} (hB : ∀ x ∈ W, metricScalarAt g x ≤ B) :
    ∀ x ∈ V, metricScalarAt g x ≤ (1 + 4323 * eps) * B := by
  have hBpos : 0 < B := nk.Q_pos.trans_le (hB p hp)
  have hBmul : B ≤ (1 + 4323 * eps) * B := by
    rw [add_mul, one_mul]
    exact le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 4323 by norm_num) nk.eps_pos.le) hBpos.le)
  intro x hx
  rcases hV hx with hxW | hxA
  · exact (hB x hxW).trans hBmul
  · exact (nk.scalar_bounds_on_image_window (hA hxA)).2.trans
      (mul_le_mul_of_nonneg_left (hB p hp)
        (add_nonneg zero_le_one (mul_nonneg (show (0 : ℝ) ≤ 4323 by norm_num) nk.eps_pos.le)))

theorem SpatialNeck.scalar_le_on_union_slab
    {eps : ℝ} {p : M} (nk : SpatialNeck g eps p)
    (P : PartialDiffeomorph Geometry.Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞) {W V : Set M}
    (hV : V = W ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1)) (hp : p ∈ W)
    (hP : P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    {B : ℝ} (hB : ∀ x ∈ W, metricScalarAt g x ≤ B) :
    ∀ x ∈ V, metricScalarAt g x ≤ (1 + 4323 * eps) * B :=
  DifferentialGeometry.Geometry.Neck.SpatialNeck.scalar_le_on_union_region nk hV.subset hp hP hB

theorem scalar_le_mul_prod_of_neck_region_growth
    (W A : ℕ → Set M) (eps : ℕ → ℝ) (p : ℕ → M)
    (nk : ∀ n, SpatialNeck g (eps n) (p n))
    (hnext : ∀ n, W (n + 1) ⊆ W n ∪ A n)
    (hcenter : ∀ n, p n ∈ W n)
    (hcontrolled : ∀ n, A n ⊆ (nk n).map '' (univ ×ˢ Ioo (-(eps n)⁻¹) (eps n)⁻¹))
    {B : ℝ} (hinitial : ∀ x ∈ W 0, metricScalarAt g x ≤ B) :
    ∀ n, ∀ x ∈ W n,
      metricScalarAt g x ≤ (∏ j ∈ Finset.range n, (1 + 4323 * eps j)) * B := by
  intro n
  induction n with
  | zero => simpa only [Finset.range_zero, Finset.prod_empty, one_mul] using hinitial
  | succ n ih =>
    have hstep := DifferentialGeometry.Geometry.Neck.SpatialNeck.scalar_le_on_union_region (nk n) (hnext n) (hcenter n) (hcontrolled n) ih
    intro x hx
    rw [Finset.prod_range_succ]
    exact (hstep x hx).trans (le_of_eq (by ring))

theorem scalar_le_mul_pow_of_neck_region_growth
    (W A : ℕ → Set M) {eps : ℝ} (p : ℕ → M)
    (nk : ∀ n, SpatialNeck g eps (p n))
    (hnext : ∀ n, W (n + 1) ⊆ W n ∪ A n)
    (hcenter : ∀ n, p n ∈ W n)
    (hcontrolled : ∀ n, A n ⊆ (nk n).map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹))
    {B : ℝ} (hinitial : ∀ x ∈ W 0, metricScalarAt g x ≤ B) :
    ∀ n, ∀ x ∈ W n,
      metricScalarAt g x ≤ (1 + 4323 * eps) ^ n * B := by
  simpa only [Finset.prod_const, Finset.card_range] using
    scalar_le_mul_prod_of_neck_region_growth W A (fun _ => eps) p nk
      hnext hcenter hcontrolled hinitial

end DifferentialGeometry.Geometry.Neck

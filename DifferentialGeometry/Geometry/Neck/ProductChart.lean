module

public import Mathlib.Topology.MetricSpace.Completion
public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Topology.Manifold.ProductChartGluing
public import DifferentialGeometry.Topology.MetricSpace.CompletionTendsto

public section

set_option autoImplicit false
noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem _root_.DifferentialGeometry.Geometry.Neck.exists_global_product_chart_of_neck_slabs
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} (p : ℕ → M)
    (neck : ∀ n, Geometry.Neck.SpatialNeck g eps (p n)) (D : ℕ → Set M)
    (P : ℕ → PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞)
    (hsource : ∀ n, (univ ×ˢ Icc (0 : ℝ) 1 : Set Geometry.Neck.Cylinder) ⊆ (P n).source)
    (himage : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) = D n)
    (hbottom : ∀ n, P n '' (univ ×ˢ ({0} : Set ℝ)) = (neck n).map '' (univ ×ˢ ({0} : Set ℝ)))
    (htop : ∀ n, P n '' (univ ×ˢ ({1} : Set ℝ)) = (neck (n + 1)).map '' (univ ×ˢ ({0} : Set ℝ)))
    (hseam : ∀ n, ∃ V : Set Geometry.Neck.Cylinder, IsOpen V ∧ univ ×ˢ ({0} : Set ℝ) ⊆ V ∧
      ∀ z ∈ V, P (n + 1) z = P n (z.1, z.2 + 1))
    (hadjacent : ∀ n, D n ∩ D (n + 1) = (neck (n + 1)).map '' (univ ×ˢ ({0} : Set ℝ)))
    (hseparated : ∀ m n : ℕ, m + 1 < n → Disjoint (D m) (D n)) :
    ∃ Q : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞,
      Q.source = univ ×ˢ Ioi (0 : ℝ) ∧
      Q.target = (⋃ n, D n) \ ((neck 0).map '' (univ ×ˢ ({0} : Set ℝ))) ∧
      IsOpen ((⋃ n, D n) \ ((neck 0).map '' (univ ×ˢ ({0} : Set ℝ)))) ∧
      (∀ p : Sphere 2, ∀ s : ℝ, 0 < s →
        Q (p, s) = P ⌊s⌋₊ (p, s - (⌊s⌋₊ : ℝ))) ∧
      ∀ n : ℕ, ∀ p : Sphere 2, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (n : ℝ) + t →
        Q (p, (n : ℝ) + t) = P n (p, t) := by
  let : Nonempty (Sphere 2) := ⟨(neck 0).center⟩
  obtain ⟨Q, hQs, hQt, heq, hstrip⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_global_product_chart_of_compatible_slabs
      P hsource hseam
      (by intro n; rw [himage, himage, htop]; exact hadjacent n)
      (by intro m n hmn; rw [himage, himage]; exact hseparated m n hmn)
  have ht : Q.target = (⋃ n, D n) \ ((neck 0).map '' (univ ×ˢ ({0} : Set ℝ))) := by
    simpa only [himage, hbottom] using hQt
  refine ⟨Q, hQs, ht, ht ▸ Q.open_target, ?_, hstrip⟩
  intro p s hs
  exact heq (show (p, s) ∈ univ ×ˢ Ioi (0 : ℝ) from ⟨mem_univ _, hs⟩)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

set_option autoImplicit false
noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Homotopy.LoopModel

theorem _root_.DifferentialGeometry.Geometry.Neck.global_product_chart_tendsto_endpoint
    {M : Type*} [MetricSpace M] [ChartedSpace ThreeSpace M]
    (endpoint : UniformSpace.Completion M) (t : ℕ → ℝ) (D : ℕ → Set M)
    (P : ℕ → PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞)
    (Q : PartialDiffeomorph Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Geometry.Neck.Cylinder M ∞)
    (B : ℝ) (ht : Tendsto t atTop (𝓝 0))
    (himage : ∀ n, P n '' (univ ×ˢ Icc (0 : ℝ) 1) = D n)
    (hbound : ∀ n, ∀ x ∈ D n, dist (x : UniformSpace.Completion M) endpoint < B * t (n + 1))
    (hformula : ∀ p : Sphere 2, ∀ s : ℝ, 0 < s →
      Q (p, s) = P ⌊s⌋₊ (p, s - (⌊s⌋₊ : ℝ))) :
    ∀ delta : ℝ, 0 < delta → ∃ N : ℕ, ∀ p : Sphere 2, ∀ s : ℝ, (N : ℝ) + 1 ≤ s →
      dist (Q (p, s) : UniformSpace.Completion M) endpoint < delta := by
  intro delta hdelta
  have hconv := DifferentialGeometry.Topology.tendsto_completion_of_floor_layered_map
    endpoint (fun n (z : Sphere 2 × ℝ) => P n z) (fun z : Sphere 2 × ℝ => Q z)
    D t B ht himage hbound (fun a s hs => hformula a s hs)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hconv delta hdelta)
  refine ⟨⌊R⌋₊, ?_⟩
  intro p s hs
  exact hR s (by linarith [Nat.lt_floor_add_one R]) p

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

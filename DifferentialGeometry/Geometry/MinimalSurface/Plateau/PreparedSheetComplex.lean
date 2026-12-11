module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldWithBoundary.Defs
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

universe u

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def IsCollisionNodal (F : ℂ → M) (z w : ℂ) : Prop :=
  ∃ (ρ : ℝ) (k : ℕ) (Γ : Fin (2 * k) → ℝ → ℂ) (v : Fin (2 * k) → ℂ), 0 < ρ ∧ 1 ≤ k ∧
    Disjoint (Metric.ball z ρ) (Metric.ball w ρ) ∧
    Metric.ball z ρ ⊆ Metric.ball 0 1 ∧ Metric.ball w ρ ⊆ Metric.ball 0 1 ∧
    InjOn F (Metric.ball z ρ) ∧ InjOn F (Metric.ball w ρ) ∧
    (∀ m, Γ m 0 = z ∧ ContDiffOn ℝ 1 (Γ m) (Icc 0 ρ) ∧ InjOn (Γ m) (Icc 0 ρ) ∧ v m ≠ 0 ∧
      HasDerivWithinAt (Γ m) (v m) (Icc 0 ρ) 0 ∧ MapsTo (Γ m) (Icc 0 ρ) (Metric.ball z ρ)) ∧
    (∀ m m', m ≠ m' → ¬ SameRay ℝ (v m) (v m') ∧
      ∀ r ∈ Icc 0 ρ, ∀ r' ∈ Icc 0 ρ, Γ m r = Γ m' r' → r = 0 ∧ r' = 0) ∧
    (∀ z' ∈ Metric.ball z ρ,
      (∃ w' ∈ Metric.ball w ρ, F z' = F w') ↔ ∃ m, ∃ r ∈ Icc 0 ρ, z' = Γ m r) ∧
    ∀ m, ∀ r ∈ Ioc 0 ρ, ∀ w' ∈ Metric.ball w ρ, F (Γ m r) = F w' →
      Function.Surjective
        ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F (Γ m r)).coprod
          (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w')))

structure IsPreparedSheetComplex (f : C(closedDisk, M)) (F : ℂ → M)
    (T : _root_.Geometry.SimplicialComplex ℝ ℂ) (α : ℂ → ℂ) (N : ℕ)
    (A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N)))
    (φ : ℂ → EuclideanSpace ℝ (Fin N)) (h : EuclideanSpace ℝ (Fin N) → M) : Prop where
  faces_finite : T.faces.Finite
  dim_le : ∀ s ∈ T.faces, s.card ≤ 3
  alpha_bij : BijOn α T.space (Metric.closedBall 0 1)
  alpha_cont : ContinuousOn α T.space
  alpha_bdry : ∀ {z : ℂ}, z ∈ T.space → (‖α z‖ = 1 ↔ z ∈ frontier T.space)
  alpha_lip : ∃ L : ℝ≥0, LipschitzOnWith L α T.space
  alpha_smooth : ∀ s ∈ T.faces, s.card = 3 →
    ContDiffOn ℝ ∞ α (convexHull ℝ (s : Set ℂ) \ (s : Set ℂ))
  alpha_rank : ∀ s ∈ T.faces, s.card = 3 → ∀ z ∈ convexHull ℝ (s : Set ℂ) \ (s : Set ℂ),
    Function.Injective (fderivWithin ℝ α (convexHull ℝ (s : Set ℂ)) z)
  ext : SmoothDiskExtension (E := E) f F
  rank : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z)
  collar : ∃ μ : ℝ, μ < 1 ∧ ∀ z w : closedDisk, μ < ‖(z : ℂ)‖ → f z = f w → z = w
  A_finite : A.faces.Finite
  A_manifold : IsCombinatorialManifoldWithBoundary 3 A
  h_cont : ContinuousOn h A.space
  h_inj : InjOn h A.space
  face_map : ∀ s ∈ T.faces, s.image φ ∈ A.faces ∧ (s.image φ).card = s.card
  factor : ∀ z ∈ T.space, h (simplicialMap T φ z) = diskExtension f (α z)
  bdry_frontier : ∀ θ, f (diskBoundary θ) ∈ frontier (h '' A.space)
  int_interior : ∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → f z ∈ interior (h '' A.space)
  collision_subcomplex : ∃ S ⊆ T.faces, α '' (⋃ s ∈ S, convexHull ℝ (s : Set ℂ)) =
    {z | z ∈ Metric.closedBall (0 : ℂ) 1 ∧ ∃ w ∈ Metric.closedBall (0 : ℂ) 1, w ≠ z ∧ F w = F z}
  tangency_vertices : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w → F z = F w →
    ¬ Function.Surjective
      ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F z).coprod
        (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) F w))) →
    ∃ v ∈ T.vertices, α v = z
  nodal : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1, z ≠ w → F z = F w →
    IsCollisionNodal (E := E) F z w

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsPreparedSheetComplex.nbhd_data {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h) :
    (∃ (N' : ℕ) (Ab : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → M), Ab.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 Ab ∧ ContinuousOn hb Ab.space ∧ InjOn hb Ab.space ∧
      hb '' Ab.space = h '' A.space) ∧
    (∀ θ, f (diskBoundary θ) ∈ frontier (h '' A.space)) ∧
    (∀ z : closedDisk, ‖(z : ℂ)‖ < 1 → f z ∈ interior (h '' A.space)) :=
  ⟨⟨N, A, h, hprep.A_finite, hprep.A_manifold, hprep.h_cont, hprep.h_inj, rfl⟩,
    hprep.bdry_frontier, hprep.int_interior⟩

end Generic

end DifferentialGeometry.Geometry

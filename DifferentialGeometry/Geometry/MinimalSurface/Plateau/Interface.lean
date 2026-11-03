module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionEdgeSides
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.VertexCollisionPairsDescent

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

theorem exists_double_cover_of_prepared [T2Space M] {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hlp : HasLocalProductCollapse (E := E) f F T α (h '' A.space))
    (hcol : HasAmbientCollar (h '' A.space))
    (hε : ∀ (N' : ℕ) (Ab : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N')))
      (hb : EuclideanSpace ℝ (Fin N') → M), Ab.faces.Finite → ContinuousOn hb Ab.space →
      InjOn hb Ab.space → hb '' Ab.space = h '' A.space →
      ∃ ε : SimplicialBoolCocycle Ab, ¬ ε.IsCoboundary) :
    ∃ O : Set M, IsOpen O ∧ h '' A.space ⊆ O ∧
      ∃ (X' : Type u) (_ : TopologicalSpace X') (p : X' → M) (τ : X' → X')
        (f' : C(closedDisk, X')),
        T2Space X' ∧ Continuous p ∧ range p = O ∧ IsCoveringMapOn p O ∧ ConnectedSpace X' ∧
        IsConnected O ∧ Continuous τ ∧ (∀ x, p (τ x) = p x) ∧ (∀ x, τ (τ x) = x) ∧
        (∀ x, τ x ≠ x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
        IsConnected (p ⁻¹' range f) ∧ (∀ z, p (f' z) = f z) := by
  obtain ⟨Nb, R, hN, -, ⟨O, G, hO, hNO, hGc, hG0, hG1, hGfix, hGm⟩, rfl⟩ :=
    relative_regular_nbhd_sector_collar hprep hlp hcol
  exact ⟨O, hO, hNO,
    exists_double_cover_of_isRelRegularNbhd hN hε hO hNO hGc hG0 hG1 hGfix hGm⟩

end DifferentialGeometry.Geometry

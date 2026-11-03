module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Fibration

variable {EE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  {HE : Type*} [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF}
  {E : Type*} [TopologicalSpace E] [ChartedSpace HE E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {π : C(E, B)} {V : TopologicalSpace.Opens B}
  [BoundarylessManifold IF F]

theorem isInteriorPoint_iff_isInteriorPoint_projection
    (Φ : TopologicalSpace.Opens.comap π V ≃ₘ⟮IE, IB.prod IF⟯ (V × F))
    (hΦ : ∀ y : TopologicalSpace.Opens.comap π V, (Φ y).1.val = π y.1)
    {x : E} (hx : π x ∈ V) :
    IE.IsInteriorPoint x ↔ IB.IsInteriorPoint (π x) := by
  let y : TopologicalSpace.Opens.comap π V := ⟨x, hx⟩
  have ht := (Φ.isLocalDiffeomorph y).isInteriorPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hy : IE.IsInteriorPoint y ↔ IE.IsInteriorPoint x :=
    IE.isInteriorPoint_iff_isInteriorPoint_val
  rw [hy.symm.trans ht]
  change Φ y ∈ (IB.prod IF).interior (V × F) ↔ IB.IsInteriorPoint (π x)
  rw [ModelWithCorners.interior_prod]
  change IB.IsInteriorPoint (Φ y).1 ∧ IF.IsInteriorPoint (Φ y).2 ↔ IB.IsInteriorPoint (π x)
  rw [and_iff_left (BoundarylessManifold.isInteriorPoint (I := IF) (x := (Φ y).2)),
    IB.isInteriorPoint_iff_isInteriorPoint_val, hΦ y]

theorem isBoundaryPoint_iff_isBoundaryPoint_projection
    (Φ : TopologicalSpace.Opens.comap π V ≃ₘ⟮IE, IB.prod IF⟯ (V × F))
    (hΦ : ∀ y : TopologicalSpace.Opens.comap π V, (Φ y).1.val = π y.1)
    {x : E} (hx : π x ∈ V) :
    IE.IsBoundaryPoint x ↔ IB.IsBoundaryPoint (π x) := by
  rw [IE.isBoundaryPoint_iff_not_isInteriorPoint,
    IB.isBoundaryPoint_iff_not_isInteriorPoint,
    isInteriorPoint_iff_isInteriorPoint_projection Φ hΦ hx]

theorem boundary_eq_preimage_projection
    (h : ∀ b : B, ∃ W : TopologicalSpace.Opens B, b ∈ W ∧
      ∃ Φ : TopologicalSpace.Opens.comap π W ≃ₘ⟮IE, IB.prod IF⟯ (W × F),
        ∀ y : TopologicalSpace.Opens.comap π W, (Φ y).1.val = π y.1) :
    IE.boundary E = π ⁻¹' IB.boundary B := by
  ext x
  obtain ⟨W, hxW, Φ, hΦ⟩ := h (π x)
  exact isBoundaryPoint_iff_isBoundaryPoint_projection Φ hΦ hxW

end DifferentialGeometry.Topology.Fibration

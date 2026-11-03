module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.Attachment.Defs
public import DifferentialGeometry.Topology.ClosedBall.UnitDisk

@[expose] public section

set_option autoImplicit false

open Set Function Topology Metric

noncomputable section

namespace DifferentialGeometry.Topology.Surface

open DifferentialGeometry.Topology

def diskClosedCellHomeomorph : Disk 2 ≃ₜ ClosedCell 2 where
  toFun x := ⟨x.1, mem_closedBall_zero_iff.mp x.2⟩
  invFun x := ⟨x.1, mem_closedBall_zero_iff.mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val).subtype_mk _

variable {Wt : Type*} [TopologicalSpace Wt] {F R : Set Wt}

theorem exists_diskParam_of_fibre (ed : F ≃ₜ ClosedCell 2)
    (hR : Subtype.val '' (ed ⁻¹' {x : ClosedCell 2 | ‖x.1‖ = 1}) = R) :
    ∃ h : Disk 2 → Wt, Continuous h ∧ Injective h ∧ range h = F ∧ h '' diskSphere 2 = R := by
  let d := diskClosedCellHomeomorph
  refine ⟨fun x => ((ed.symm (d x) : F) : Wt), continuous_subtype_val.comp
    (ed.symm.continuous.comp d.continuous), ?_, ?_, ?_⟩
  · intro x x' hxx'
    exact d.injective (ed.symm.injective (Subtype.ext hxx'))
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact (ed.symm (d x)).2
    · intro hq
      exact ⟨d.symm (ed ⟨q, hq⟩), by simp⟩
  · rw [← hR]
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨ed.symm (d x), ?_, rfl⟩
      change ‖((ed (ed.symm (d x)) : ClosedCell 2) : EuclideanSpace ℝ (Fin 2))‖ = 1
      rw [ed.apply_symm_apply]
      exact mem_diskSphere.mp hx
    · rintro ⟨w, hw, rfl⟩
      refine ⟨d.symm (ed w), ?_, by simp⟩
      rw [mem_diskSphere]
      exact hw

theorem isCompact_of_homeomorph_closedCell (ed : F ≃ₜ ClosedCell 2) : IsCompact F := by
  obtain ⟨h, hc, -, hr, -⟩ := exists_diskParam_of_fibre ed rfl
  have : CompactSpace (Disk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  rw [← hr]
  exact isCompact_range hc

end DifferentialGeometry.Topology.Surface

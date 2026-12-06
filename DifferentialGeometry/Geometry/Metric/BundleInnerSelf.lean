module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import DifferentialGeometry.Geometry.Bundle.ContinuousLinearMapSection.PointwiseSmoothness
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

public section

set_option autoImplicit false

noncomputable section

open Bundle ContinuousLinearMap Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)] [∀ b, NormedAddCommGroup (V b)]
  [∀ b, InnerProductSpace ℝ (V b)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [FiniteDimensional ℝ F] in
theorem contMDiffAt_trivializationAt_symmL_section (b₀ : B) (u : F) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n
      (fun b => TotalSpace.mk' F b ((trivializationAt F V b₀).symmL ℝ b u)) b₀ := by
  let e := trivializationAt F V b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V b₀
  rw [contMDiffAt_section_iff]
  apply (contMDiffAt_const (c := u)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hb₀] with b hb
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hb]
  exact e.continuousLinearMapAt_symmL hb u

theorem isContMDiffRiemannianBundle_of_contMDiff_norm_sq
    (h : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) n (fun z : TotalSpace F V => ‖z.2‖ ^ 2)) :
    IsContMDiffRiemannianBundle IB n F V := by
  refine ⟨fun _ => innerSL ℝ, ?_, fun _ _ _ => rfl⟩
  intro b₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  apply contMDiffAt_clm_of_pointwise
  intro v
  apply contMDiffAt_clm_of_pointwise
  intro w
  let e := trivializationAt F V b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F V b₀
  have hQ (u : F) : ContMDiffAt IB 𝓘(ℝ, ℝ) n
      (fun b => ‖e.symmL ℝ b u‖ ^ 2) b₀ :=
    (h _).comp b₀ (contMDiffAt_trivializationAt_symmL_section (n := n) b₀ u)
  have hpol := (ContMDiffAt.sub (ContMDiffAt.sub (hQ (v + w)) (hQ v)) (hQ w)).div_const 2
  apply hpol.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hb₀] with b hb
  rw [inCoordinates_apply_eq₂ hb hb (by simp)]
  simp only [map_add]
  change (Trivialization.linearMapAt ℝ (Bundle.Trivial.trivialization B ℝ) b) _ = _
  rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply, innerSL_apply_apply]
  have hsymm (u : F) : e.symmL ℝ b u = (trivializationAt F V b₀).symm b u :=
    e.symmL_apply (R := ℝ) hb u
  rw [hsymm v, hsymm w]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

theorem isContMDiffRiemannianBundle_of_contMDiff_inner_self
    (h : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) n
      (fun z : TotalSpace F V => inner ℝ z.2 z.2)) :
    IsContMDiffRiemannianBundle IB n F V :=
  isContMDiffRiemannianBundle_of_contMDiff_norm_sq
    (h.congr fun z => (real_inner_self_eq_norm_sq z.2).symm)

end DifferentialGeometry.Geometry.Metric

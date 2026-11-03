module

public import Mathlib.Topology.VectorBundle.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set Topology

namespace DifferentialGeometry.Topology

variable {B : Type*} {F : Type*} {E : B → Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContinuousNeg F]

theorem continuous_neg_fiber :
    Continuous (fun v : TotalSpace F E => (⟨v.proj, -v.snd⟩ : TotalSpace F E)) := by
  rw [continuous_iff_continuousAt]
  intro v
  set e := trivializationAt F E v.proj with he
  have hbase : v.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E v.proj
  have hvsrc : v ∈ e.source := (e.mem_source).mpr hbase
  have hsrc_nhds : e.source ∈ 𝓝 v := e.open_source.mem_nhds hvsrc
  have hneg : ∀ u : TotalSpace F E, u ∈ e.source →
      e (⟨u.proj, -u.snd⟩ : TotalSpace F E) = (u.proj, -(e u).2) := by
    intro u hu
    have hub : u.proj ∈ e.baseSet := (e.mem_source).mp hu
    have hleft : e (⟨u.proj, -u.snd⟩ : TotalSpace F E) =
        (u.proj, e.continuousLinearEquivAt ℝ u.proj hub (-u.snd)) :=
      e.apply_eq_prod_continuousLinearEquivAt ℝ u.proj hub (-u.snd)
    have hright : e (⟨u.proj, u.snd⟩ : TotalSpace F E) =
        (u.proj, e.continuousLinearEquivAt ℝ u.proj hub u.snd) :=
      e.apply_eq_prod_continuousLinearEquivAt ℝ u.proj hub u.snd
    refine Prod.ext ?_ ?_
    · rw [hleft]
    · rw [show (e (⟨u.proj, -u.snd⟩ : TotalSpace F E)).2 =
          e.continuousLinearEquivAt ℝ u.proj hub (-u.snd) by
        simpa only [] using congrArg Prod.snd hleft]
      rw [show (e u).2 = e.continuousLinearEquivAt ℝ u.proj hub u.snd by
        simpa only [] using congrArg Prod.snd hright]
      rw [map_neg]
  let coord : TotalSpace F E → B × F := fun u => (u.proj, -(e u).2)
  have heq : (fun u : TotalSpace F E => (⟨u.proj, -u.snd⟩ : TotalSpace F E)) =ᶠ[𝓝 v]
      fun u => e.toOpenPartialHomeomorph.symm (coord u) := by
    filter_upwards [hsrc_nhds] with u hu
    dsimp [coord]
    have hnegsrc : (⟨u.proj, -u.snd⟩ : TotalSpace F E) ∈ e.source := by
      rw [e.mem_source] at hu ⊢
      exact hu
    rw [← hneg u hu]
    exact (e.toOpenPartialHomeomorph.left_inv hnegsrc).symm
  have hcoordv : coord v ∈ e.target := by
    dsimp [coord]
    rw [e.target_eq]
    exact ⟨hbase, mem_univ _⟩
  have h1 : ContinuousAt coord v := by
    dsimp [coord]
    exact (FiberBundle.continuous_proj F E).continuousAt.prodMk
      ((e.continuousOn.continuousAt hsrc_nhds).snd.neg)
  have h2 : ContinuousAt (fun u : TotalSpace F E =>
      e.toOpenPartialHomeomorph.symm (coord u)) v :=
    (e.toOpenPartialHomeomorph.continuousAt_symm hcoordv).comp h1
  exact h2.congr heq.symm

end DifferentialGeometry.Topology

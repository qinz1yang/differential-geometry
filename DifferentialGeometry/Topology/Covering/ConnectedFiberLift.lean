module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.ContinuousMap.Basic

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem existsUnique_covering_lift_of_connected_fibers
    {X Y B E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace E]
    {σ : C(X, Y)} (hσ : _root_.Topology.IsQuotientMap σ)
    (hfib : ∀ y, IsConnected (σ ⁻¹' {y}))
    {p : E → B} (hp : IsCoveringMap p)
    {γ : C(Y, B)} {δ : C(X, E)}
    (hproj : ∀ x, p (δ x) = γ (σ x)) :
    ∃! γLift : C(Y, E), (∀ y, p (γLift y) = γ y) ∧ δ = γLift.comp σ := by
  have hfactor : Function.FactorsThrough δ σ := by
    intro x y hxy
    let : PreconnectedSpace (σ ⁻¹' {σ x}) :=
      Subtype.preconnectedSpace (hfib (σ x)).isPreconnected
    have hconst : ∀ a b : σ ⁻¹' {σ x}, δ a = δ b :=
      hp.const_of_comp (δ.continuous.comp continuous_subtype_val)
        (fun a b => by rw [hproj, hproj, a.property, b.property])
    exact hconst ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  let γLift : C(Y, E) := hσ.lift δ hfactor
  have hcomp : γLift.comp σ = δ := hσ.lift_comp δ hfactor
  refine ⟨γLift, ⟨?_, hcomp.symm⟩, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hσ.surjective y
    exact (congrArg p (DFunLike.congr_fun hcomp x)).trans (hproj x)
  · intro η hη
    ext y
    obtain ⟨x, rfl⟩ := hσ.surjective y
    exact (DFunLike.congr_fun hη.2 x).symm.trans (DFunLike.congr_fun hcomp x).symm

end DifferentialGeometry.Topology

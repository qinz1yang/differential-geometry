module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.GroupTheory.OrderOfElement
public import DifferentialGeometry.Geometry.Metric.Isometry.Covering

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Metric

variable {X B G : Type*} [PseudoEMetricSpace X] [TopologicalSpace B]
  [PreconnectedSpace X] [Nonempty X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [MulAction G X] [ContinuousSMul G X] [IsIsometricSMul G X]

theorem discreteTopology_and_torsionFree_of_covering_action
    {p : X → B} (hp : IsCoveringMap p)
    (hinv : ∀ (g : G) (x : X), p (g • x) = p x)
    (hfree : IsCancelSMul G X)
    (hfix : ∀ g : G, IsOfFinOrder g → ∃ (x : X), g • x = x) :
    DiscreteTopology G ∧ ∀ g : G, IsOfFinOrder g → g = 1 := by
  let ρ : G →* X ≃ᵢ X :=
    { toFun := IsometryEquiv.constSMul
      map_one' := by
        ext x
        change (1 : G) • x = x
        simp
      map_mul' := by
        intro g h
        ext x
        change (g * h) • x = g • (h • x)
        rw [mul_smul] }
  have hρapply (g : G) (x : X) : ρ g x = g • x := rfl
  have hρinj : Function.Injective ρ := by
    intro g h hgh
    let x : X := Classical.choice (inferInstance : Nonempty X)
    have hx : (h⁻¹ * g) • x = x := by
      have hpoint := congrFun (congrArg (fun e : X ≃ᵢ X => (e : X → X)) hgh) x
      rw [hρapply, hρapply] at hpoint
      rw [mul_smul, hpoint, inv_smul_smul]
    have hg : h⁻¹ * g = 1 := IsCancelSMul.eq_one_of_smul hx
    exact ((inv_mul_eq_one (a := h) (b := g)).mp hg).symm
  let Γ : Subgroup (X ≃ᵢ X) := ρ.range
  let ρΓ : G → Γ := fun g => ⟨ρ g, ⟨g, rfl⟩⟩
  have hρcont : Continuous ρ := by
    rw [IsometryEquiv.continuous_iff]
    intro x
    exact continuous_id.smul continuous_const
  have hρΓcont : Continuous ρΓ :=
    hρcont.subtype_mk (fun g => ⟨g, rfl⟩)
  have hΓ : DiscreteTopology Γ :=
    IsometryEquiv.discreteTopology_subgroup_of_isCoveringMap hp Γ (by
      intro g x
      obtain ⟨g0, hg0⟩ := g.property
      rw [← hg0]
      exact hinv g0 x)
  have hsingle : IsOpen ({1} : Set Γ) :=
    discreteTopology_iff_isOpen_singleton_one.mp hΓ
  have hpre : ρΓ ⁻¹' ({1} : Set Γ) = ({1} : Set G) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hg
      have hval : ρ g = 1 := congrArg Subtype.val hg
      exact hρinj (by simpa using hval)
    · intro hg
      subst g
      apply Subtype.ext
      exact ρ.map_one
  have hopen : IsOpen ({1} : Set G) := by
    rw [← hpre]
    exact hsingle.preimage hρΓcont
  refine ⟨discreteTopology_of_isOpen_singleton_one hopen, ?_⟩
  intro g hg
  obtain ⟨x, hx⟩ := hfix g hg
  exact IsCancelSMul.eq_one_of_smul hx

end DifferentialGeometry.Geometry.Metric

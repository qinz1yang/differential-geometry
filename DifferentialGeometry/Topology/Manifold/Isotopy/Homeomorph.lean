module

public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Tactic.FunProp

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.Manifold.Isotopy

def isotopyHomeo {M : Type*} [TopologicalSpace M] (Φ : ℝ → ℝ → M → M)
    (hc : Continuous fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2)
    (hself : ∀ s y, Φ s s y = y) (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y) (s t : ℝ) :
    M ≃ₜ M where
  toFun := Φ s t
  invFun := Φ t s
  left_inv y := by rw [hcoc, hself]
  right_inv y := by rw [hcoc, hself]
  continuous_toFun := hc.comp (f := fun y : M => ((s, t), y)) (by fun_prop)
  continuous_invFun := hc.comp (f := fun y : M => ((t, s), y)) (by fun_prop)

@[simp] theorem isotopyHomeo_apply {M : Type*} [TopologicalSpace M] (Φ : ℝ → ℝ → M → M)
    (hc : Continuous fun q : (ℝ × ℝ) × M => Φ q.1.1 q.1.2 q.2)
    (hself : ∀ s y, Φ s s y = y) (hcoc : ∀ s t u y, Φ t u (Φ s t y) = Φ s u y) (s t : ℝ) (y : M) :
    isotopyHomeo Φ hc hself hcoc s t y = Φ s t y := rfl

end DifferentialGeometry.Topology.Manifold.Isotopy

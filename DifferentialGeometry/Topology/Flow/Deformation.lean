module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.UnitInterval
public import DifferentialGeometry.Topology.Morse.Strip.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter

namespace DifferentialGeometry.Topology

theorem isHomotopyEquivInclusion_of_flow_deformation {X : Type*} [TopologicalSpace X]
    {Φ : ℝ → X → X} {A B : Set X} {T : X → ℝ} (hAB : A ⊆ B)
    (hΦ : Continuous fun p : ℝ × X => Φ p.1 p.2) (hΦ0 : ∀ x, Φ 0 x = x)
    (hT : ContinuousOn T B) (hTA : ∀ y ∈ B, Φ (T y) y ∈ A)
    (hstay : ∀ y ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, Φ (s * T y) y ∈ B)
    (hfix : ∀ y ∈ A, T y = 0) :
    isHomotopyEquivInclusion A B := by
  have hT' : Continuous fun y : B => T (y : X) :=
    hT.comp_continuous continuous_subtype_val fun y => y.2
  have hΦ' : Continuous fun y : B => Φ (T (y : X)) (y : X) := by
    have hp : Continuous fun y : B => ((T (y : X), (y : X)) : ℝ × X) :=
      hT'.prodMk continuous_subtype_val
    exact hΦ.comp hp
  let r : C(B, A) := ⟨fun y => ⟨Φ (T y) y, hTA y y.2⟩, hΦ'.subtype_mk _⟩
  let i : C(A, B) := ⟨fun a => ⟨a, hAB a.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨⟨i, r, ?_, ?_⟩, fun a => rfl⟩
  · have hri : r.comp i = ContinuousMap.id A := by
      ext a
      change Φ (T (a : X)) (a : X) = (a : X)
      rw [hfix a a.2]
      exact hΦ0 (a : X)
    rw [hri]
  · refine ContinuousMap.Homotopic.symm ⟨?_⟩
    have hc : Continuous fun p : unitInterval × B =>
        Φ ((p.1 : ℝ) * T (p.2 : X)) (p.2 : X) := by
      have h1 : Continuous fun p : unitInterval × B => ((p.1 : ℝ) * T (p.2 : X), (p.2 : X)) :=
        ((continuous_subtype_val.comp continuous_fst).mul
          (hT.comp_continuous (continuous_subtype_val.comp continuous_snd)
            fun p => p.2.2)).prodMk (continuous_subtype_val.comp continuous_snd)
      exact hΦ.comp h1
    exact
      { toFun := fun p => ⟨Φ ((p.1 : ℝ) * T (p.2 : X)) (p.2 : X),
          hstay (p.2 : X) p.2.2 (p.1 : ℝ) p.1.2⟩
        continuous_toFun := hc.subtype_mk _
        map_zero_left := fun y => by
          apply Subtype.ext
          change Φ ((0 : ℝ) * T (y : X)) (y : X) = (y : X)
          rw [zero_mul]
          exact hΦ0 (y : X)
        map_one_left := fun y => by
          apply Subtype.ext
          change Φ ((1 : ℝ) * T (y : X)) (y : X) = Φ (T (y : X)) (y : X)
          rw [one_mul] }

end DifferentialGeometry.Topology

module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem exists_uniform_time_neighborhood
    {C : Type*} [TopologicalSpace C] {a b : ℝ}
    (t₀ : {t : ℝ // t ∈ Ico a b}) (c₀ : C)
    {ρ T₀ : ℝ} (hρ : 0 < ρ) (hT₀ : 0 < T₀)
    {V : Set C} (hV : IsOpen V) (hc₀ : c₀ ∈ V) :
    ∃ T : ℝ, 0 < T ∧ T ≤ T₀ ∧ T ≤ ρ / 4 ∧
      ∃ U : Set ({t : ℝ // t ∈ Ico a b} × C),
        IsOpen U ∧ (t₀, c₀) ∈ U ∧
        ∃ pull : U → Ioo (-ρ / 4) (ρ / 4) × V,
          Continuous pull ∧
          (∀ p : U, (pull p).1.val = p.val.1.val - t₀.val) ∧
          (∀ p : U, (pull p).2.val = p.val.2) ∧
          (∀ p : U, p.val.1.val + T ≤ b) ∧
          ∀ p : U, -ρ ≤ (pull p).1.val ∧ (pull p).1.val + T ≤ ρ := by
  let θ := min (ρ / 4) ((b - t₀.val) / 2)
  have hθ : 0 < θ := lt_min (by linarith) (by linarith [t₀.property.2])
  have hθρ : θ ≤ ρ / 4 := min_le_left _ _
  have hθb : θ ≤ (b - t₀.val) / 2 := min_le_right _ _
  let T := min T₀ θ
  have hT : 0 < T := lt_min hT₀ hθ
  have hTT₀ : T ≤ T₀ := min_le_left _ _
  have hTθ : T ≤ θ := min_le_right _ _
  let shift : ({t : ℝ // t ∈ Ico a b} × C) → ℝ := fun p => p.1.val - t₀.val
  have hshift : Continuous shift :=
    continuous_sub.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
  let U : Set ({t : ℝ // t ∈ Ico a b} × C) :=
    shift ⁻¹' Ioo (-θ) θ ∩ Prod.snd ⁻¹' V
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage hshift).inter (hV.preimage continuous_snd)
  have hmem : (t₀, c₀) ∈ U := by
    refine ⟨?_, hc₀⟩
    change -θ < t₀.val - t₀.val ∧ t₀.val - t₀.val < θ
    constructor <;> linarith
  let pull : U → Ioo (-ρ / 4) (ρ / 4) × V := fun p =>
    (⟨shift p.val, by
      have hp := p.property.1
      change -θ < shift p.val ∧ shift p.val < θ at hp
      constructor <;> linarith⟩,
      ⟨p.val.2, p.property.2⟩)
  have hpull : Continuous pull := by
    apply Continuous.prodMk
    · exact (hshift.comp continuous_subtype_val).subtype_mk _
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
  refine ⟨T, hT, hTT₀, hTθ.trans hθρ, U, hU, hmem, pull, hpull,
    fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro p
    have hp := p.property.1.2
    change p.val.1.val - t₀.val < θ at hp
    linarith
  · intro p
    have hp := p.property.1
    change -θ < p.val.1.val - t₀.val ∧ p.val.1.val - t₀.val < θ at hp
    change -ρ ≤ p.val.1.val - t₀.val ∧ p.val.1.val - t₀.val + T ≤ ρ
    constructor <;> linarith

end DifferentialGeometry.Analysis.ODE

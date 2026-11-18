module

public import DifferentialGeometry.Analysis.Order.MinimalBad

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem minimal_bad_induction {ι : Type*} (time radius : ι → ℝ) (D G : ι → Prop)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (htime : ∀ i, D i → 0 ≤ time i) (hfloor : ∀ i, D i → ρ ≤ radius i)
    (hstep : ∀ i, D i →
      (∀ j, time j ≤ time i → 0 ≤ radius j → radius j ≤ θ * radius i → D j → G j) → G i) :
    ∀ i, D i → G i := by
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hDi0, hGi0⟩ := hcon
  obtain ⟨i, ⟨hDi, hGi⟩, hmin⟩ :=
    DifferentialGeometry.Analysis.Order.exists_bad_without_smaller_predecessor
      time radius {i | D i ∧ ¬ G i} ⟨i0, hDi0, hGi0⟩ hρ hθ hθ1
      (fun i hi => htime i hi.1) (fun i hi => hfloor i hi.1)
  exact hGi (hstep i hDi fun j hj hr hrj hDj => by_contra fun hGj => hmin j hj hr hrj ⟨hDj, hGj⟩)

end DifferentialGeometry.Analysis

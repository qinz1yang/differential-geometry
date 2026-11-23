module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.RicciFlow.Entropy

variable {M : Type*}

theorem potential_density (n : ℕ) {tau : ℝ} (htau : 0 < tau) (f : M → ℝ) :
    perelmanPotential n tau (perelmanDensity n tau f) = f := by
  funext x
  have hpref := (prefactor_pos n htau).ne'
  simp only [perelmanPotential, perelmanDensity]
  rw [mul_div_cancel_left₀ _ hpref, Real.log_exp, neg_neg]

end DifferentialGeometry.RicciFlow.Entropy

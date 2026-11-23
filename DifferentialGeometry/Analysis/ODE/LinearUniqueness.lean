module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

section WronskianBody

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

theorem wronskian_hasDerivAt_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : ℝ → F →L[ℝ] F) (J K J' K' : ℝ → F) {t : ℝ}
    (hJ : HasDerivAt J (J' t) t) (hJ' : HasDerivAt J' (-(A t) (J t)) t)
    (hK : HasDerivAt K (K' t) t) (hK' : HasDerivAt K' (-(A t) (K t)) t)
    (hA : ∀ x y, inner ℝ (A t x) y = inner ℝ x (A t y)) :
    HasDerivAt (fun s => inner ℝ (J' s) (K s) - inner ℝ (J s) (K' s)) 0 t := by
  have hleft : HasDerivAt (fun s => inner ℝ (J' s) (K s))
      (inner ℝ (J' t) (K' t) + inner ℝ (-(A t) (J t)) (K t)) t :=
    HasDerivAt.inner ℝ hJ' hK
  have hright : HasDerivAt (fun s => inner ℝ (J s) (K' s))
      (inner ℝ (J t) (-(A t) (K t)) + inner ℝ (J' t) (K' t)) t :=
    HasDerivAt.inner ℝ hJ hK'
  have hsub : HasDerivAt (fun s => inner ℝ (J' s) (K s) - inner ℝ (J s) (K' s))
      ((inner ℝ (J' t) (K' t) + inner ℝ (-(A t) (J t)) (K t)) -
        (inner ℝ (J t) (-(A t) (K t)) + inner ℝ (J' t) (K' t))) t :=
    hleft.sub hright
  refine hsub.congr_deriv ?_
  simp only [inner_neg_left, inner_neg_right]
  rw [hA (J t) (K t)]
  ring

end DifferentialGeometry.Analysis.ODE

end

end WronskianBody

noncomputable section

open Set

namespace DifferentialGeometry.Analysis.ODE

theorem eqOn_zero_of_hasDerivAt_mul {a b t₀ : ℝ} (h0 : t₀ ∈ Ioo a b) {P k : ℝ → ℝ}
    (hk : ContinuousOn k (Ioo a b)) (hP : ∀ t ∈ Ioo a b, HasDerivAt P (k t * P t) t)
    (hP0 : P t₀ = 0) : ∀ t ∈ Ioo a b, P t = 0 := by
  let K : ℝ → ℝ := fun t => ∫ s in t₀..t, k s
  have hK : ∀ t ∈ Ioo a b, HasDerivAt K (k t) t := by
    intro t ht
    have hsub : uIcc t₀ t ⊆ Ioo a b := (ordConnected_Ioo).uIcc_subset h0 ht
    exact intervalIntegral.integral_hasDerivAt_right ((hk.mono hsub).intervalIntegrable)
      (hk.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hk.continuousAt (isOpen_Ioo.mem_nhds ht))
  let Q : ℝ → ℝ := fun t => P t * Real.exp (-K t)
  have hQ : ∀ t ∈ Ioo a b, HasDerivAt Q 0 t := by
    intro t ht
    have he := ((hK t ht).neg).exp
    have h := (hP t ht).mul he
    refine h.congr_deriv ?_
    ring
  intro t ht
  have hQt : Q t = Q t₀ := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hQ t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hQ t ht).deriv) ht h0
  have hQ0 : Q t₀ = 0 := by simp only [Q, hP0, zero_mul]
  have hpos : 0 < Real.exp (-K t) := Real.exp_pos _
  have hzero : P t * Real.exp (-K t) = 0 := hQt.trans hQ0
  rcases mul_eq_zero.mp hzero with h | h
  · exact h
  · exact absurd h hpos.ne'

end DifferentialGeometry.Analysis.ODE

end

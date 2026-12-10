module

public import DifferentialGeometry.Analysis.Calculus.Variation.QuadraticLagrangian

public section

set_option autoImplicit false

section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis.Calculus.Variation

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem weak_euler_lagrange_of_isLocalMinOn
    {L : ℝ} (hL : 0 < L)
    (A : ℝ → X → X →L[ℝ] X) (V : ℝ → X → ℝ)
    (u : timeH1 X L)
    (hfv : ∀ v : timeH1 X L, v.initial = 0 → v.toFun L = 0 →
      HasDerivAt
        (fun c : ℝ => ∫ t in (0 : ℝ)..L,
          quadraticLagrangian A V (u + c • v) t)
        (∫ t in (0 : ℝ)..L,
          inner ℝ
            (quadraticVariationalForce A V t (u.toFun t) (u.deriv t))
            (v.toFun t) +
          inner ℝ (A t (u.toFun t) (u.deriv t)) (v.deriv t)) 0)
    (hmin : IsLocalMinOn
      (fun w : timeH1 X L => ∫ t in (0 : ℝ)..L,
        quadraticLagrangian A V w t) (EulerLagrange.sameTimeEnds u) u)
    (hFint : IntegrableOn
      (fun t => quadraticVariationalForce A V t (u.toFun t) (u.deriv t))
      (Icc (0 : ℝ) L) volume) :
    IntegrableOn
        (fun t => quadraticVariationalForce A V t (u.toFun t) (u.deriv t))
        (Icc (0 : ℝ) L) volume ∧
      ∀ v : timeH1 X L, v.initial = 0 → v.toFun L = 0 →
        (∫ t in (0 : ℝ)..L,
          inner ℝ
            (quadraticVariationalForce A V t (u.toFun t) (u.deriv t))
            (v.toFun t) +
          inner ℝ (A t (u.toFun t) (u.deriv t)) (v.deriv t)) = 0 := by
  refine ⟨hFint, ?_⟩
  intro v hv0 hvL
  let line : ℝ → timeH1 X L := fun c => u + c • v
  have hline0 : line 0 = u := by simp only [line, zero_smul, add_zero]
  have hmaps : univ ⊆ line ⁻¹' EulerLagrange.sameTimeEnds u := by
    intro c _
    constructor
    · simp only [line, timeH1.initial_add, timeH1.initial_smul,
        hv0, smul_zero, add_zero]
    · change (u + c • v).toFun L = u.toFun L
      rw [timeH1.toFun_add u (c • v) ⟨hL.le, le_rfl⟩,
        timeH1.toFun_smul c v ⟨hL.le, le_rfl⟩, hvL, smul_zero, add_zero]
  have hminLine : IsLocalMin
      (fun c : ℝ => ∫ t in (0 : ℝ)..L,
        quadraticLagrangian A V (u + c • v) t) 0 := by
    rw [← isLocalMinOn_univ_iff]
    have hmin' : IsLocalMinOn
        (fun w : timeH1 X L => ∫ t in (0 : ℝ)..L,
          quadraticLagrangian A V w t) (EulerLagrange.sameTimeEnds u) (line 0) := by
      simpa only [hline0] using hmin
    exact hmin'.comp_continuousOn hmaps
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      (mem_univ (0 : ℝ))
  have hzero := hminLine.deriv_eq_zero
  rw [(hfv v hv0 hvL).deriv] at hzero
  exact hzero

end DifferentialGeometry.Analysis.Calculus.Variation

end

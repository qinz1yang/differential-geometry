import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.Interpolation_S66

set_option autoImplicit false

/-!
# CH12-S75 / G1a: Landau–Kolmogorov with a first-order lower-order term (pure real analysis)

In the chart route for the one-step manifold Landau inequality (`hstep`), the second derivative of a
coordinate component `u(σ) = S(c σ)(e_I)` along a chart line is
`u'' = (∇²S)(…) + Γ * (∇S) + (∂Γ + Γ Γ) * S`, i.e. `‖u''‖ ≤ M2 + c ‖u'‖` with `M2 = β + c' α`.
`landau_1d_S66` does not accept a bound of this shape (its `M2` is a constant), so the `‖u'‖`-term
is absorbed here:  `‖u'‖ ≤ 8 √(M0 M2) + 8 M0 / ℓ + 16 c M0`.
-/

noncomputable section
open Set Metric
namespace GC.LongTime.Ch12

section OneD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Landau with absorbed first-order term.**  If `‖f‖ ≤ M0` and `‖f''‖ ≤ M2 + c ‖f'‖` on
`Icc a b`, then `‖f'‖ ≤ 8 √(M0 M2) + 8 M0 / (b - a) + 16 c M0` on `Icc a b` (all points, endpoints
included). -/
theorem landau_1d_lower_S75 {f f' f'' : ℝ → E} {a b M0 M2 c : ℝ} (hab : a < b) (hM2 : 0 ≤ M2)
    (hc : 0 ≤ c)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f' (f'' x) (Icc a b) x)
    (h0 : ∀ x ∈ Icc a b, ‖f x‖ ≤ M0) (h2 : ∀ x ∈ Icc a b, ‖f'' x‖ ≤ M2 + c * ‖f' x‖) :
    ∀ x ∈ Icc a b, ‖f' x‖ ≤ 8 * √(M0 * M2) + 8 * M0 / (b - a) + 16 * c * M0 := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hM0 : 0 ≤ M0 := (norm_nonneg _).trans (h0 a ha)
  have hcont : ContinuousOn (fun x => ‖f' x‖) (Icc a b) :=
    (show ContinuousOn f' (Icc a b) from fun x hx => (hf' x hx).continuousWithinAt).norm
  obtain ⟨xs, hxs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ha⟩ hcont
  set S : ℝ := ‖f' xs‖ with hS
  have hSle : ∀ x ∈ Icc a b, ‖f' x‖ ≤ S := fun x hx => hmax hx
  have hS0 : 0 ≤ S := norm_nonneg _
  have h2' : ∀ x ∈ Icc a b, ‖f'' x‖ ≤ M2 + c * S := fun x hx =>
    (h2 x hx).trans (by
      have hmul : c * ‖f' x‖ ≤ c * S := mul_le_mul_of_nonneg_left (hSle x hx) hc
      exact add_le_add le_rfl hmul)
  have key := landau_1d_S66 hab hf hf' h0 h2' xs hxs
  have hx1 : 0 ≤ M0 * M2 := mul_nonneg hM0 hM2
  have hx2 : 0 ≤ M0 * (c * S) := mul_nonneg hM0 (mul_nonneg hc hS0)
  have hsub : √(M0 * (M2 + c * S)) ≤ √(M0 * M2) + √(M0 * (c * S)) := by
    have hsplit : M0 * (M2 + c * S) = M0 * M2 + M0 * (c * S) := by ring
    rw [hsplit]
    have hsa : 0 ≤ √(M0 * M2) := Real.sqrt_nonneg _
    have hsb : 0 ≤ √(M0 * (c * S)) := Real.sqrt_nonneg _
    have hsab : 0 ≤ √(M0 * M2) + √(M0 * (c * S)) := add_nonneg hsa hsb
    have hsum : 0 ≤ M0 * M2 + M0 * (c * S) := add_nonneg hx1 hx2
    have hlhs : √(M0 * M2 + M0 * (c * S)) ^ 2 = M0 * M2 + M0 * (c * S) := Real.sq_sqrt hsum
    have hrhs : (√(M0 * M2) + √(M0 * (c * S))) ^ 2 =
        M0 * M2 + M0 * (c * S) + 2 * (√(M0 * M2) * √(M0 * (c * S))) := by
      rw [add_pow_two, Real.sq_sqrt hx1, Real.sq_sqrt hx2]
      ring
    have hsq : √(M0 * M2 + M0 * (c * S)) ^ 2 ≤ (√(M0 * M2) + √(M0 * (c * S))) ^ 2 := by
      rw [hlhs, hrhs]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (mul_nonneg hsa hsb))
    exact (abs_le_of_sq_le_sq' hsq hsab).2
  set u : ℝ := √(M0 * (c * S)) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = M0 * (c * S) := Real.sq_sqrt hx2
  have hamgm : 4 * u ≤ S / 2 + 8 * (M0 * c) := by
    have h4u : 0 ≤ 4 * u := mul_nonneg (by norm_num) hu0
    have hsm : 0 ≤ S / 2 + 8 * (M0 * c) :=
      add_nonneg (div_nonneg hS0 (by norm_num)) (mul_nonneg (by norm_num) (mul_nonneg hM0 hc))
    refine (pow_le_pow_iff_left₀ h4u hsm two_ne_zero).mp ?_
    have hsq : (S / 2 + 8 * (M0 * c)) ^ 2 = (S / 2 - 8 * (M0 * c)) ^ 2 + 16 * u ^ 2 := by
      rw [hu2]
      ring
    have h4u2 : (4 * u) ^ 2 = 16 * u ^ 2 := by ring
    rw [hsq, h4u2]
    exact le_add_of_nonneg_left (sq_nonneg (S / 2 - 8 * (M0 * c)))
  have hdiv : 0 ≤ M0 / (b - a) := div_nonneg hM0 (sub_pos.2 hab).le
  have hS' : S ≤ 4 * (√(M0 * M2) + u + M0 / (b - a)) :=
    key.trans (mul_le_mul_of_nonneg_left (add_le_add hsub le_rfl) (by norm_num))
  have hfin : S ≤ 8 * √(M0 * M2) + 8 * M0 / (b - a) + 16 * c * M0 := by
    have h8 : 8 * M0 / (b - a) = 8 * (M0 / (b - a)) := by ring
    rw [h8]
    nlinarith only [hamgm, hS']
  intro x hx
  exact (hSle x hx).trans hfin

end OneD

end GC.LongTime.Ch12

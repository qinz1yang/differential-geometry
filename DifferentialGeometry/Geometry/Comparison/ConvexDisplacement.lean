module

public import DifferentialGeometry.Geometry.Comparison.ConvexProjection

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Hyperbolic

open Filter Matrix HyperbolicAction HyperbolicConvexity
open scoped Topology

variable {n : ℕ}

noncomputable def normalGeodesic (p : HUpper n) (e : LorVec n)
    (he : lorB e e = 1) (hep : lorB e p.val = 0) (t : ℝ) : HUpper n where
  val := Real.cosh t • p.val + Real.sinh t • e
  is_unit := by
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    simp only [lorB_add_left, lorB_add_right, lorB_smul_left, lorB_smul_right]
    rw [p.is_unit, he, lorB_comm p.val e, hep]
    nlinarith
  future := by
    have hB : |tc e| < tc p.val := abs_tc_lt_tc_of_orth_unit p he hep
    have hA : 0 < tc p.val := p.future
    have hcosh : 0 < Real.cosh t := Real.cosh_pos t
    have hsinc : |Real.sinh t| < Real.cosh t := by
      have h1 : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      have h2 : Real.sinh t ^ 2 < Real.cosh t ^ 2 := by nlinarith
      have h3 := sq_lt_sq.mp h2
      rwa [abs_of_pos hcosh] at h3
    have hstep1 : -(|Real.sinh t| * |tc e|) ≤ Real.sinh t * tc e := by
      rw [← abs_mul]
      exact neg_abs_le _
    have hstep2 : |Real.sinh t| * |tc e| < Real.cosh t * tc p.val := by
      rcases eq_or_lt_of_le (abs_nonneg (Real.sinh t)) with hs0 | hspos
      · rw [← hs0]
        simpa using mul_pos hcosh hA
      · rcases eq_or_lt_of_le (abs_nonneg (tc e)) with hu0 | hupos
        · rw [← hu0]
          simpa using mul_pos hcosh hA
        · exact mul_lt_mul hsinc hB.le hupos hcosh.le
    have hcosh_tc : tc (Real.cosh t • p.val) = Real.cosh t * tc p.val := by
      simpa only [tc, smul_eq_mul] using Pi.smul_apply (Real.cosh t) p.val (Sum.inr 0)
    have hsinh_tc : tc (Real.sinh t • e) = Real.sinh t * tc e := by
      simpa only [tc, smul_eq_mul] using Pi.smul_apply (Real.sinh t) e (Sum.inr 0)
    rw [tc_add, hcosh_tc, hsinh_tc]
    linarith

@[simp] theorem normalGeodesic_zero (p : HUpper n) (e : LorVec n)
    (he : lorB e e = 1) (hep : lorB e p.val = 0) :
    normalGeodesic p e he hep 0 = p := by
  apply HUpper.ext
  change Real.cosh 0 • p.val + Real.sinh 0 • e = p.val
  rw [Real.cosh_zero, Real.sinh_zero, zero_smul, add_zero, one_smul]

theorem smul_val_of_tc_pos (A : LorGrp n) {x : HUpper n}
    (hx : 0 < tc (matOf A *ᵥ x.val)) :
    (A • x).val = matOf A *ᵥ x.val := by
  change upperize (matOf A *ᵥ x.val) = matOf A *ᵥ x.val
  unfold upperize
  rw [ite_eq_left hx]

private theorem lorB_le_cosh_dist_of_normal {p q : HUpper n} {e f : LorVec n}
    (he : lorB e e = 1) (hep : lorB e p.val = 0)
    (hf : lorB f f = 1) (hfq : lorB f q.val = 0) :
    lorB f e ≤ Real.cosh (dist p q) := by
  by_cases hpq : p = q
  · subst q
    have hcs : lorB f e ^ 2 ≤ 1 := by
      have h := lorB_sq_le_of_orth p.is_unit hfq hep
      simpa [hf, he] using h
    have habs : |lorB f e| ≤ 1 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc
        Real.sqrt ((lorB f e) ^ 2) ≤ Real.sqrt (1 * 1) := Real.sqrt_le_sqrt (by simpa using hcs)
        _ = 1 := by simp
    simpa using (le_abs_self (lorB f e)).trans habs
  · let c : ℝ := dist p q
    let S : ℝ := Real.sinh c
    let P : ℝ := Real.cosh c
    let eq : LorVec n := dirVec p q
    have hc : 0 < c := dist_pos.mpr hpq
    have hS : 0 < S := Real.sinh_pos_iff.mpr hc
    have hP : 0 < P := Real.cosh_pos c
    have heq_unit : lorB eq eq = 1 := lorB_dirVec_self hpq
    have heq_p : lorB eq p.val = 0 := lorB_dirVec_left p q
    have hq_decomp : q.val = P • p.val + S • eq := by
      dsimp [P, S, eq, c, dirVec]
      rw [smul_smul, mul_inv_cancel₀ (Real.sinh_pos_iff.mpr hc).ne', one_smul]
      abel
    have hA1_eq : -lorB q.val e = -S * lorB eq e := by
      rw [hq_decomp, lorB_add_left, lorB_smul_left, lorB_smul_left,
        lorB_comm p.val e, hep, mul_zero, zero_add]
      ring
    have hA1_sq : (-lorB q.val e) ^ 2 ≤ S ^ 2 := by
      rw [hA1_eq]
      have hcs : lorB eq e ^ 2 ≤ 1 := by
        have h := lorB_sq_le_of_orth p.is_unit heq_p hep
        simpa [heq_unit, he] using h
      nlinarith [hcs]
    let A1 : ℝ := -lorB q.val e
    let w : LorVec n := e - A1 • q.val
    have hwq : lorB w q.val = 0 := by
      dsimp [w]
      rw [lorB_sub_left, lorB_smul_left, q.is_unit, lorB_comm e q.val]
      dsimp [A1]
      rw [lorB_comm q.val e]
      ring
    have hww : lorB w w = 1 + A1 ^ 2 := by
      dsimp [w]
      rw [lorB_sub_smul_self, q.is_unit, he, lorB_comm e q.val]
      dsimp [A1]
      rw [lorB_comm q.val e]
      ring
    have hfe : lorB f e = lorB f w := by
      dsimp [w]
      rw [lorB_sub_right, lorB_smul_right, hfq]
      ring
    have hL_sq : lorB f e ^ 2 ≤ 1 + A1 ^ 2 := by
      have hcs := lorB_sq_le_of_orth q.is_unit hfq hwq
      rw [hfe]
      simpa [hf, hww] using hcs
    have hsq : lorB f e ^ 2 ≤ P ^ 2 := by
      calc
        lorB f e ^ 2 ≤ 1 + A1 ^ 2 := hL_sq
        _ ≤ 1 + S ^ 2 := by nlinarith [hA1_sq]
        _ = P ^ 2 := by
          dsimp [P]
          linarith [Real.cosh_sq_sub_sinh_sq c]
    have hLabs : |lorB f e| ≤ P := by
      rw [← Real.sqrt_sq_eq_abs]
      calc
        Real.sqrt (lorB f e ^ 2) ≤ Real.sqrt (P ^ 2) := Real.sqrt_le_sqrt hsq
        _ = P := Real.sqrt_sq hP.le
    exact (le_abs_self (lorB f e)).trans hLabs

theorem monotoneOn_dist_smul_of_preserves_convex {C : Set (HUpper n)}
    (_hC : IsClosed C) (_hconv : IsGeodesicallyConvex C)
    (A : LorGrp n) (hA : ∀ x : HUpper n, 0 < tc (matOf A *ᵥ x.val))
    (hAC : (fun x : HUpper n => A • x) '' C = C)
    {p : HUpper n} (hp : p ∈ C) {e : LorVec n}
    (he : lorB e e = 1) (hep : lorB e p.val = 0)
    (hnormal : ∀ a ∈ C, lorB e a.val ≤ 0) :
    MonotoneOn (fun t : ℝ => dist (A • normalGeodesic p e he hep t)
      (normalGeodesic p e he hep t)) (Set.Ici 0) := by
  let γ : ℝ → HUpper n := normalGeodesic p e he hep
  let q : HUpper n := A • p
  let f : LorVec n := matOf A *ᵥ e
  have hqval : q.val = matOf A *ᵥ p.val := smul_val_of_tc_pos A (hA p)
  have hff : lorB f f = 1 := by
    dsimp [f]
    rw [lorB_matOf_mulVec, he]
  have hfq : lorB f q.val = 0 := by
    dsimp [f, q]
    rw [hqval, lorB_matOf_mulVec, hep]
  have hqC : q ∈ C := by
    dsimp [q]
    rw [← hAC]
    exact ⟨p, hp, rfl⟩
  have hnormal_q : ∀ a ∈ C, lorB f a.val ≤ 0 := by
    intro a ha
    have ha' : a ∈ (fun x : HUpper n => A • x) '' C := hAC.symm ▸ ha
    obtain ⟨x, hx, rfl⟩ := ha'
    rw [smul_val_of_tc_pos A (hA x)]
    dsimp [f]
    rw [lorB_matOf_mulVec]
    exact hnormal x hx
  have hmap (t : ℝ) : A • γ t = normalGeodesic q f hff hfq t := by
    apply HUpper.ext
    rw [smul_val_of_tc_pos A (hA (γ t))]
    dsimp [γ, normalGeodesic, q, f]
    rw [hqval, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  let P : ℝ := -lorB q.val p.val
  let A1 : ℝ := -lorB q.val e
  let B1 : ℝ := -lorB f p.val
  let L : ℝ := lorB f e
  have hP : 1 ≤ P := by
    dsimp [P]
    rw [← HyperbolicConvexity.cosh_dist q p]
    exact Real.one_le_cosh _
  have hA1 : 0 ≤ A1 := by
    dsimp [A1]
    have h := hnormal q hqC
    rw [lorB_comm] at h
    linarith
  have hB1 : 0 ≤ B1 := by
    dsimp [B1]
    linarith [hnormal_q p hp]
  have hPL : L ≤ P := by
    dsimp [L, P]
    rw [lorB_comm q.val p.val, ← HyperbolicConvexity.cosh_dist p q]
    exact lorB_le_cosh_dist_of_normal he hep hff hfq
  have hD (t : ℝ) : Real.cosh (dist (A • γ t) (γ t)) =
      ((P - L) / 2) * Real.cosh (2 * t) + ((A1 + B1) / 2) * Real.sinh (2 * t)
        + ((P + L) / 2) := by
    rw [HyperbolicConvexity.cosh_dist]
    have hAγ : (A • γ t).val = Real.cosh t • q.val + Real.sinh t • f := by
      rw [hmap t]
      rfl
    have hγ : (γ t).val = Real.cosh t • p.val + Real.sinh t • e := rfl
    rw [hAγ, hγ]
    simp only [lorB_add_left, lorB_add_right, lorB_smul_left, lorB_smul_right]
    have hqp : lorB q.val p.val = -P := by
      dsimp [P]
      ring
    have hqe : lorB q.val e = -A1 := by
      dsimp [A1]
      ring
    have hfp : lorB f p.val = -B1 := by
      dsimp [B1]
      ring
    have hfe : lorB f e = L := rfl
    rw [hqp, hqe, hfp, hfe]
    have hc2 : Real.cosh (2 * t) = 2 * Real.cosh t ^ 2 - 1 := by
      rw [Real.cosh_two_mul]
      nlinarith [Real.cosh_sq_sub_sinh_sq t]
    have hs2 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t :=
      Real.sinh_two_mul t
    rw [hc2, hs2]
    nlinarith [Real.cosh_sq_sub_sinh_sq t]
  have hmono : MonotoneOn (fun t : ℝ => Real.cosh (dist (A • γ t) (γ t)))
      (Set.Ici 0) := by
    intro s hs t ht hst
    change Real.cosh (dist (A • γ s) (γ s)) ≤ Real.cosh (dist (A • γ t) (γ t))
    rw [hD s, hD t]
    have hs0 : 0 ≤ s := hs
    have ht0 : 0 ≤ t := ht
    have hcs : Real.cosh (2 * s) ≤ Real.cosh (2 * t) :=
      Real.cosh_strictMonoOn.monotoneOn
        (show 2 * s ∈ Set.Ici (0 : ℝ) by rw [Set.mem_Ici]; linarith)
        (show 2 * t ∈ Set.Ici (0 : ℝ) by rw [Set.mem_Ici]; linarith)
        (by linarith)
    have hsn : Real.sinh (2 * s) ≤ Real.sinh (2 * t) :=
      Real.sinh_le_sinh.mpr (by linarith)
    have hPL2 : 0 ≤ (P - L) / 2 := by linarith
    have hK2 : 0 ≤ (A1 + B1) / 2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hcs hPL2,
      mul_le_mul_of_nonneg_left hsn hK2]
  intro s hs t ht hst
  exact (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp (hmono hs ht hst)


theorem normalGeodesic_dirVec (p y : HUpper n) (hpy : p ≠ y) (t : ℝ) :
    normalGeodesic p (dirVec p y) (lorB_dirVec_self hpy) (lorB_dirVec_left p y) t =
      geodFromTo p y hpy t := by
  apply HUpper.ext
  rfl

end DifferentialGeometry.Hyperbolic

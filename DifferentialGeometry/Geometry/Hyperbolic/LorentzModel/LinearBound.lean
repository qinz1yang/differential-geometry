module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic.Interpolation

public section

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel

open DifferentialGeometry.Hyperbolic DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic

variable {n : ℕ}

private theorem exists_lorB_representation (l : LorVec n →ₗ[ℝ] ℝ) :
    ∃ u : LorVec n, ∀ v : LorVec n, l v = lorB u v := by
  classical
  let u : LorVec n := Sum.elim
    (fun i => l (Pi.single (Sum.inl i) 1))
    (fun _ => -l (Pi.single (Sum.inr 0) 1))
  have hexpand (v : LorVec n) : l v =
      ∑ a : Fin n ⊕ Fin 1, v a * l (Pi.single a 1) := by
    have heq : (∑ a : Fin n ⊕ Fin 1, v a • Pi.single a (1 : ℝ)) = v := by
      ext a
      simp [Pi.single_apply]
    calc
      l v = l (∑ a : Fin n ⊕ Fin 1, v a • Pi.single a 1) := by rw [heq]
      _ = ∑ a : Fin n ⊕ Fin 1, v a * l (Pi.single a 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨u, fun v => ?_⟩
  rw [hexpand]
  simp [lorB, sdot, tc, u, Fintype.sum_sum_type, mul_comm]

theorem exists_abs_apply_le_of_mem_tube (l : LorVec n →ₗ[ℝ] ℝ)
    (V : Submodule ℝ (LorVec n)) (hker : V ≤ l.ker)
    {Z : Set (HUpper n)} {R : ℝ} (hR : 0 ≤ R)
    (hnear : ∀ x ∈ Z, ∃ p : HUpper n, p.val ∈ V ∧ dist x p ≤ R) :
    ∃ M : ℝ, ∀ x ∈ Z, |l x.val| ≤ M := by
  obtain ⟨u, hu⟩ := exists_lorB_representation l
  refine ⟨Real.sqrt (lorB u u * (Real.cosh R ^ 2 - 1)), fun x hx => ?_⟩
  obtain ⟨p, hp, hdist⟩ := hnear x hx
  have hup : lorB u p.val = 0 := (hu p.val).symm.trans (hker hp)
  have hupos : 0 ≤ lorB u u := lorB_self_nonneg_of_orth p.is_unit hup
  let a := Real.cosh (dist x p)
  let v := x.val - a • p.val
  have hxp : lorB x.val p.val = -a := by dsimp [a]; rw [cosh_dist]; ring
  have hvp : lorB v p.val = 0 := by
    dsimp [v]
    rw [lorB_sub_left, lorB_smul_left, p.is_unit, hxp]
    ring
  have hvv : lorB v v = a ^ 2 - 1 := by
    rw [show v = x.val - a • p.val from rfl, lorB_sub_smul_self,
      x.is_unit, p.is_unit, hxp]
    ring
  have huv : lorB u v = l x.val := by
    dsimp [v]
    rw [lorB_sub_right, lorB_smul_right, hup, mul_zero, sub_zero, ← hu]
  have hcs := lorB_sq_le_of_orth p.is_unit hup hvp
  rw [hvv, huv] at hcs
  have ha : a ≤ Real.cosh R :=
    Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR hdist
  have ha0 : 0 ≤ a := (Real.cosh_pos _).le
  have hsq : a ^ 2 - 1 ≤ Real.cosh R ^ 2 - 1 := by
    nlinarith [Real.cosh_pos R]
  have hb : (l x.val) ^ 2 ≤ lorB u u * (Real.cosh R ^ 2 - 1) :=
    hcs.trans (mul_le_mul_of_nonneg_left hsq hupos)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hb

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel

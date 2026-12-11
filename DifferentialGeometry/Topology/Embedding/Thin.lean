module

public import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerDefs

public section

open Set
open scoped Manifold

namespace DifferentialGeometry.Topology

theorem isThin_sphere (k : ℕ) (hk : 1 ≤ k) :
    Morse.Handle.Partners.isThin (I := 𝓘(ℝ, Fin k → ℝ)) (k - 1)
      (Metric.sphere (0 : Fin k → ℝ) 1) := by
  classical
  let n := k - 1
  have hnk : n + 1 = k := Nat.sub_add_cancel hk
  let g : Fin (n + 1) × Bool → (Fin n → ℝ) → Fin k → ℝ := fun ib t j =>
    @Fin.insertNth n (fun _ => ℝ) ib.1 (if ib.2 then (1 : ℝ) else -1) t (Fin.cast hnk.symm j)
  refine ⟨Fin (n + 1) × Bool, inferInstance, fun _ => univ, g, fun _ => isOpen_univ, ?_, ?_⟩
  · intro ib
    have hg : ContDiff ℝ 1 (g ib) := by
      apply contDiff_pi.2
      intro j
      let j' : Fin (n + 1) := Fin.cast hnk.symm j
      change ContDiff ℝ 1 (fun t =>
        @Fin.insertNth n (fun _ => ℝ) ib.1 (if ib.2 then (1 : ℝ) else -1) t j')
      induction j' using Fin.succAboveCases ib.1 with
      | x => simpa using contDiff_const
      | p l => simpa using contDiff_apply ℝ (fun _ => ℝ) l
    exact hg.contDiffOn.contMDiffOn
  · intro x hx
    have hxnorm : ‖x‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hx
    have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne (fun i => ‖x i‖₊)
    have hsup : (Finset.univ.sup fun i => ‖x i‖₊) = 1 := by
      apply NNReal.coe_injective
      rw [← Pi.norm_def, hxnorm]
      norm_num
    have hi1 : ‖x i‖ = 1 := by
      have hnn : ‖x i‖₊ = 1 := by rw [← hi, hsup]
      have hreal : (‖x i‖₊ : ℝ) = 1 := by rw [hnn]; norm_num
      simpa using hreal
    have hxi : x i = 1 ∨ x i = -1 := by
      have habs : |x i| = 1 := by simpa [Real.norm_eq_abs] using hi1
      exact eq_or_eq_neg_of_abs_eq habs
    let b : Bool := decide (x i = 1)
    have hval : (if b then (1 : ℝ) else -1) = x i := by
      by_cases h : x i = 1
      · have hb : b = true := by simp [b, h]
        rw [hb]
        simp only [ite_true]
        exact h.symm
      · have hneg : x i = -1 := hxi.resolve_left h
        have hb : b = false := by simp [b, h]
        rw [hb]
        simp only [Bool.false_eq_true, ite_false]
        exact hneg.symm
    let i' : Fin (n + 1) := Fin.cast hnk.symm i
    let x' : Fin (n + 1) → ℝ := fun j => x (Fin.cast hnk j)
    let t : Fin n → ℝ := fun l => x' (i'.succAbove l)
    have hxi' : x' i' = x i := by
      simp [x', i']
    have hx' : x' = @Fin.insertNth n (fun _ => ℝ) i' (x i) t := by
      rw [eq_comm, Fin.insertNth_eq_iff]
      exact ⟨hxi', rfl⟩
    refine mem_iUnion.2 ⟨(i', b), t, mem_univ _, ?_⟩
    funext j
    dsimp only [g]
    change @Fin.insertNth n (fun _ => ℝ) i' (if b = true then (1 : ℝ) else -1) t
      (Fin.cast hnk.symm j) = x j
    have hval' : (if b = true then (1 : ℝ) else -1) = x i := by
      simpa using hval
    rw [hval', ← hx']
    simp [x']

end DifferentialGeometry.Topology

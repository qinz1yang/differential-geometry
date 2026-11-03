module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace GramSchmidt

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

noncomputable def gramSchmidt
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) {m : ℕ} (v : Fin m → F) (i : Fin m) : F :=
  let raw : F :=
    v i - ∑ j : Fin i.val,
      (B (v i) (gramSchmidt B v ⟨j.val, lt_trans j.isLt i.isLt⟩)) •
        gramSchmidt B v ⟨j.val, lt_trans j.isLt i.isLt⟩
  (Real.sqrt (B raw raw))⁻¹ • raw
termination_by i.val
decreasing_by exact j.isLt

private noncomputable def raw
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) {m : ℕ} (v : Fin m → F) (i : Fin m) : F :=
  v i - ∑ j : Fin i.val,
    (B (v i) (gramSchmidt B v ⟨j.val, lt_trans j.isLt i.isLt⟩)) •
      gramSchmidt B v ⟨j.val, lt_trans j.isLt i.isLt⟩

private lemma gramSchmidt_eq
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) {m : ℕ} (v : Fin m → F) (i : Fin m) :
    gramSchmidt B v i =
      (Real.sqrt (B (raw B v i) (raw B v i)))⁻¹ •
        raw B v i := by
  unfold gramSchmidt raw
  rfl

private lemma sum_right
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) (x : F)
    {ι : Type*} (s : Finset ι) (w : ι → F) (c : ι → ℝ) :
    B x (∑ k ∈ s, c k • w k) = ∑ k ∈ s, c k * B x (w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, map_add,
      show (B x) (c a • w a) = c a * B x (w a) from by
        rw [map_smul, smul_eq_mul], ih]

private lemma gramSchmidt_self_norm
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (Bpos : ∀ x : F, x ≠ 0 → 0 < B x x)
    {m : ℕ} (v : Fin m → F) (i : Fin m)
    (hne : raw B v i ≠ 0) :
    B (gramSchmidt B v i) (gramSchmidt B v i) = 1 := by
  have hpos : 0 < B (raw B v i) (raw B v i) := Bpos _ hne
  have hs_sq : Real.sqrt (B (raw B v i) (raw B v i)) *
      Real.sqrt (B (raw B v i) (raw B v i)) =
      B (raw B v i) (raw B v i) :=
    Real.mul_self_sqrt (le_of_lt hpos)
  set s : ℝ := Real.sqrt (B (raw B v i) (raw B v i)) with hs_def
  have hei_eq : gramSchmidt B v i = s⁻¹ • raw B v i := by
    rw [gramSchmidt_eq B v i, ← hs_def]
  rw [hei_eq]
  have hsmul : B (s⁻¹ • raw B v i) (s⁻¹ • raw B v i) =
      s⁻¹ * (s⁻¹ * B (raw B v i) (raw B v i)) := by
    rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
  rw [hsmul]
  rw [show s⁻¹ * (s⁻¹ * B (raw B v i) (raw B v i)) =
      (s * s)⁻¹ * B (raw B v i) (raw B v i) from by
    rw [mul_inv]; ring]
  rw [hs_sq]; exact inv_mul_cancel₀ (ne_of_gt hpos)

private theorem gramSchmidt_orth_strong
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (Bsymm : ∀ x y : F, B x y = B y x)
    (Bpos : ∀ x : F, x ≠ 0 → 0 < B x x)
    {m : ℕ} (v : Fin m → F) (hLI : LinearIndependent ℝ v) :
    ∀ k : ℕ, ∀ i : Fin m, i.val ≤ k →
      raw B v i ≠ 0 ∧
      (∀ j : Fin m, j.val < i.val →
        B (gramSchmidt B v j) (gramSchmidt B v i) = 0) ∧
      B (gramSchmidt B v i) (gramSchmidt B v i) = 1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro i hi_le
    have hi_val : i.val = 0 := Nat.le_zero.mp hi_le
    have hempty : IsEmpty (Fin i.val) := by rw [hi_val]; exact Fin.isEmpty
    have hraw : raw B v i = v i := by
      unfold raw
      rw [Finset.sum_eq_zero (fun j _ => hempty.elim j)]
      simp
    have hne : raw B v i ≠ 0 := by rw [hraw]; exact hLI.ne_zero i
    refine ⟨hne, ?_, ?_⟩
    · intro j hj; rw [hi_val] at hj; omega
    · exact gramSchmidt_self_norm B Bpos v i hne
  | succ k ih =>
    intro i hi_le
    by_cases hi_lt : i.val ≤ k
    · exact ih i hi_lt
    · have hi_eq : i.val = k + 1 := by omega
      have ih_below : ∀ j : Fin m, j.val < i.val →
          raw B v j ≠ 0 ∧
          (∀ j' : Fin m, j'.val < j.val →
            B (gramSchmidt B v j') (gramSchmidt B v j) = 0) ∧
          B (gramSchmidt B v j) (gramSchmidt B v j) = 1 :=
        fun j hj => ih j (by omega)
      have horth_raw : ∀ j : Fin m, j.val < i.val →
          B (gramSchmidt B v j) (raw B v i) = 0 := by
        intro j hj_lt
        rw [show raw B v i =
            v i - ∑ j' : Fin i.val,
              (B (v i) (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩)) •
                gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩ from rfl]
        rw [map_sub]
        rw [sum_right B (gramSchmidt B v j) (Finset.univ : Finset (Fin i.val))
            (fun j' => gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩)
            (fun j' => B (v i)
              (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩))]
        have hsum_eq :
            ∑ j' ∈ (Finset.univ : Finset (Fin i.val)),
                B (v i) (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩) *
                  B (gramSchmidt B v j)
                    (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩) =
              B (gramSchmidt B v j) (v i) := by
          set j_inFin : Fin i.val := ⟨j.val, hj_lt⟩
          rw [Finset.sum_eq_single j_inFin]
          · have hj_eq : (⟨j_inFin.val, lt_trans j_inFin.isLt i.isLt⟩ : Fin m) = j :=
              Fin.ext rfl
            rw [hj_eq, (ih_below j hj_lt).2.2, mul_one, Bsymm]
          · intro j' _ hj'
            have hj'_neq : j'.val ≠ j.val := fun h => hj' (Fin.ext h)
            by_cases hcompare : j'.val < j.val
            · have hzero := (ih_below j hj_lt).2.1
                ⟨j'.val, lt_trans hcompare j.isLt⟩ hcompare
              rw [show B (gramSchmidt B v j)
                  (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩) =
                  B (gramSchmidt B v ⟨j'.val, lt_trans hcompare j.isLt⟩)
                    (gramSchmidt B v j) from by rw [Bsymm]]
              rw [hzero, mul_zero]
            · have hcompare' : j.val < j'.val :=
                lt_of_le_of_ne (Nat.le_of_not_lt hcompare) hj'_neq.symm
              have hzero := (ih_below ⟨j'.val, lt_trans j'.isLt i.isLt⟩ j'.isLt).2.1
                j hcompare'
              rw [hzero, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j_inFin) h
        rw [hsum_eq, Bsymm (gramSchmidt B v j) (v i)]; ring
      have hraw_ne : raw B v i ≠ 0 := by
        intro hraw_zero
        have hv_eq : v i =
            ∑ j' : Fin i.val,
              (B (v i) (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩)) •
                gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩ := by
          have h_eq : v i -
              ∑ j' : Fin i.val,
                (B (v i) (gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩)) •
                  gramSchmidt B v ⟨j'.val, lt_trans j'.isLt i.isLt⟩ = 0 := by
            simpa [raw] using hraw_zero
          exact sub_eq_zero.mp h_eq
        have h_e_in_span : ∀ kk : ℕ, ∀ mm : Fin m, mm.val ≤ kk → mm.val < i.val →
            gramSchmidt B v mm ∈
              Submodule.span ℝ
                ((fun n : Fin i.val => v ⟨n.val, lt_trans n.isLt i.isLt⟩) '' Set.univ) := by
          intro kk
          induction kk with
          | zero =>
            intro mm hm_le hm_lt
            have hm_val : mm.val = 0 := Nat.le_zero.mp hm_le
            have hempty : IsEmpty (Fin mm.val) := by rw [hm_val]; exact Fin.isEmpty
            rw [gramSchmidt_eq B v mm]
            apply Submodule.smul_mem
            have hraw_mm : raw B v mm = v mm := by
              unfold raw
              rw [Finset.sum_eq_zero (fun j _ => hempty.elim j)]; simp
            rw [hraw_mm]
            apply Submodule.subset_span
            exact ⟨⟨mm.val, hm_lt⟩, Set.mem_univ _, rfl⟩
          | succ kk ih_kk =>
            intro mm hm_le hm_lt
            by_cases hcase : mm.val ≤ kk
            · exact ih_kk mm hcase hm_lt
            · rw [gramSchmidt_eq B v mm]
              apply Submodule.smul_mem
              unfold raw
              apply Submodule.sub_mem
              · apply Submodule.subset_span
                exact ⟨⟨mm.val, hm_lt⟩, Set.mem_univ _, rfl⟩
              · apply Submodule.sum_mem
                intro j _
                apply Submodule.smul_mem
                have hj_in : j.val < i.val := lt_trans j.isLt hm_lt
                have hj_le : j.val ≤ kk := by have := j.isLt; omega
                exact ih_kk ⟨j.val, lt_trans j.isLt mm.isLt⟩ hj_le hj_in
        have hvi_in_span : v i ∈
            Submodule.span ℝ
              ((fun n : Fin i.val => v ⟨n.val, lt_trans n.isLt i.isLt⟩) '' Set.univ) := by
          rw [hv_eq]
          apply Submodule.sum_mem
          intro j' _
          apply Submodule.smul_mem
          have hj'_le : j'.val ≤ k := by have := j'.isLt; omega
          exact h_e_in_span k ⟨j'.val, lt_trans j'.isLt i.isLt⟩ hj'_le j'.isLt
        have hset_eq :
            ((fun n : Fin i.val => v ⟨n.val, lt_trans n.isLt i.isLt⟩) '' Set.univ) =
              (v '' {n : Fin m | n.val < i.val}) := by
          ext x
          constructor
          · rintro ⟨n, _, rfl⟩
            exact ⟨⟨n.val, lt_trans n.isLt i.isLt⟩, n.isLt, rfl⟩
          · rintro ⟨n, hn, rfl⟩
            exact ⟨⟨n.val, hn⟩, Set.mem_univ _, rfl⟩
        rw [hset_eq] at hvi_in_span
        have hi_notin : i ∉ {n : Fin m | n.val < i.val} := by simp [Set.mem_ofPred_eq]
        exact hLI.notMem_span_image hi_notin hvi_in_span
      set s : ℝ := Real.sqrt (B (raw B v i) (raw B v i))
        with hs_def
      have hei_eq : gramSchmidt B v i = s⁻¹ • raw B v i := by
        rw [gramSchmidt_eq B v i, ← hs_def]
      refine ⟨hraw_ne, ?_, ?_⟩
      · intro j hj_lt
        rw [hei_eq,
          show (B (gramSchmidt B v j)) (s⁻¹ • raw B v i) =
            s⁻¹ * B (gramSchmidt B v j) (raw B v i) from by
          rw [map_smul, smul_eq_mul]]
        rw [horth_raw j hj_lt, mul_zero]
      · exact gramSchmidt_self_norm B Bpos v i hraw_ne

theorem orthonormal
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (Bsymm : ∀ x y : F, B x y = B y x)
    (Bpos : ∀ x : F, x ≠ 0 → 0 < B x x)
    {m : ℕ} (v : Fin m → F) (hLI : LinearIndependent ℝ v) (i j : Fin m) :
    B (gramSchmidt B v i) (gramSchmidt B v j) = if i = j then 1 else 0 := by
  classical
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · have h := gramSchmidt_orth_strong B Bsymm Bpos v hLI j.val j (le_refl _)
    have hne : i ≠ j := fun h_eq => by rw [h_eq] at hlt; omega
    rw [ite_eq_right hne]; exact h.2.1 i hlt
  · have hij : i = j := Fin.ext heq
    rw [ite_eq_left hij, ← hij]
    exact (gramSchmidt_orth_strong B Bsymm Bpos v hLI i.val i (le_refl _)).2.2
  · have h := gramSchmidt_orth_strong B Bsymm Bpos v hLI i.val i (le_refl _)
    have hne : i ≠ j := fun h_eq => by rw [h_eq] at hgt; omega
    rw [ite_eq_right hne, Bsymm]; exact h.2.1 j hgt

theorem mem_span
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) {m : ℕ} (v : Fin m → F)
    (W : Submodule ℝ F) (hv : ∀ k, v k ∈ W) (i : Fin m) :
    gramSchmidt B v i ∈ W := by
  classical
  induction hk : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst hk
    rw [gramSchmidt_eq B v i]
    apply Submodule.smul_mem
    unfold raw
    refine W.sub_mem (hv i) (Submodule.sum_mem _ ?_)
    intro j _
    exact Submodule.smul_mem _ _ (ih j.val j.isLt ⟨j.val, lt_trans j.isLt i.isLt⟩ rfl)


theorem orthonormal_linearIndependent
    (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ) {m : ℕ} {e : Fin m → F}
    (hON : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    LinearIndependent ℝ e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun x : F => B x (e j)) hc
  have hsum : (∑ i, c i * B (e i) (e j)) = 0 := by
    simpa [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] using h
  have hsingle : (∑ i, c i * B (e i) (e j)) = c j := by
    rw [Finset.sum_eq_single j]
    · simp [hON j j]
    · intro i _ hij
      rw [hON i j, ite_eq_right hij, mul_zero]
    · simp
  simpa [hsingle] using hsum

end GramSchmidt

theorem gramSchmidt_orthonormal_of_pos_def_bilinear {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hBsymm : ∀ x y, B x y = B y x) (hBpos : ∀ x, x ≠ 0 → 0 < B x x)
    {m : ℕ} (v : Fin m → F) (hLI : LinearIndependent ℝ v) :
    ∃ e : Fin m → F,
      (∀ i j, B (e i) (e j) = if i = j then 1 else 0) ∧
      Submodule.span ℝ (Set.range e) = Submodule.span ℝ (Set.range v) := by
  classical
  let e : Fin m → F := fun i => GramSchmidt.gramSchmidt B v i
  have hON : ∀ i j, B (e i) (e j) = if i = j then 1 else 0 :=
    fun i j => GramSchmidt.orthonormal B hBsymm hBpos v hLI i j
  have hspan_le : Submodule.span ℝ (Set.range e) ≤ Submodule.span ℝ (Set.range v) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact GramSchmidt.mem_span B v (Submodule.span ℝ (Set.range v))
      (fun k => Submodule.subset_span ⟨k, rfl⟩) i
  have hLIe : LinearIndependent ℝ e := GramSchmidt.orthonormal_linearIndependent B hON
  have hfin_e : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = m := by
    rw [finrank_span_eq_card hLIe]
    simp
  have hfin_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = m := by
    rw [finrank_span_eq_card hLI]
    simp
  refine ⟨e, hON, ?_⟩
  exact Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfin_e, hfin_v])

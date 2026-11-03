module

public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.SmoothCoefWeakPartialIBP
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {K : ℕ} {p : ℝ≥0∞} {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem norm_iteratedFDeriv_partial_le_of_contDiffOn
    {Ω : Set E} (hΩ : IsOpen Ω) {η : E → ℝ}
    (hη : ContDiffOn ℝ (⊤ : ℕ∞) η Ω) (i : Fin d) (j : ℕ) {x : E} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ η y (EuclideanSpace.single i 1)) x‖ ≤
      ‖iteratedFDeriv ℝ (j + 1) η x‖ := by
  have hη_succ : ContDiffOn ℝ ((j + 1 : ℕ) : ℕ∞) η Ω :=
    hη.of_le (by simp)
  have hf : ContDiffOn ℝ (j : ℕ∞) (fderiv ℝ η) Ω :=
    hη_succ.fderiv_of_isOpen hΩ (by simp)
  have hfat : ContDiffAt ℝ (j : ℕ∞) (fderiv ℝ η) x :=
    hf.contDiffAt (hΩ.mem_nhds hx)
  have h1 := norm_iteratedFDeriv_clm_apply_const (𝕜 := ℝ)
    (f := fderiv ℝ η) (c := EuclideanSpace.single i 1) (N := (j : ℕ∞ω))
    (n := j) (x := x) hfat le_rfl
  have h2 : ‖iteratedFDeriv ℝ j (fderiv ℝ η) x‖ =
      ‖iteratedFDeriv ℝ (j + 1) η x‖ :=
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := η) (n := j) (x := x)
  calc
    ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ η y (EuclideanSpace.single i 1)) x‖
        ≤ ‖(EuclideanSpace.single i (1 : ℝ))‖ *
            ‖iteratedFDeriv ℝ j (fderiv ℝ η) x‖ := h1
    _ = 1 * ‖iteratedFDeriv ℝ (j + 1) η x‖ := by
          rw [h2]
          congr 1
          simp
    _ = ‖iteratedFDeriv ℝ (j + 1) η x‖ := one_mul _

private theorem MemWkp.smul_contDiffOn_bounded
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω)
    {η : E → ℝ} (hη : ContDiffOn ℝ (⊤ : ℕ∞) η Ω)
    {C : ℝ}
    (hC : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j η x‖ ≤ C)
    {u : E → ℝ} (hu : MemWkp k p u Ω) :
    MemWkp k p (fun x => η x * u x) Ω := by
  induction k generalizing η u with
  | zero =>
      rw [MemWkp_zero] at hu ⊢
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x hx
        have h := hC 0 (le_refl 0) x hx
        simpa only [norm_iteratedFDeriv_zero] using h
      refine MemLp.of_le_mul (g := u) (c := C) hu ?_ ?_
      · exact hη.continuousOn.aestronglyMeasurable hΩ.measurableSet |>.mul
          hu.aestronglyMeasurable
      · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
        exact Filter.Eventually.of_forall fun x hx => by
          calc
            ‖η x * u x‖ = ‖η x‖ * ‖u x‖ := norm_mul _ _
            _ ≤ C * ‖u x‖ := by
                  gcongr
                  exact h0 x hx
  | succ k ih =>
      have huw : MemWkp (k + 1) p u Ω := hu
      rw [MemWkp_succ] at hu ⊢
      have hprod : MemLp (fun x => η x * u x) p (volume.restrict Ω) := by
        have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
          intro x hx
          have h := hC 0 (Nat.zero_le _) x hx
          simpa only [norm_iteratedFDeriv_zero] using h
        refine MemLp.of_le_mul (g := u) (c := C) hu.1.1 ?_ ?_
        · exact hη.continuousOn.aestronglyMeasurable hΩ.measurableSet |>.mul
            hu.1.1.aestronglyMeasurable
        · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
          exact Filter.Eventually.of_forall fun x hx => by
            calc
              ‖η x * u x‖ = ‖η x‖ * ‖u x‖ := norm_mul _ _
              _ ≤ C * ‖u x‖ := by
                    gcongr
                    exact h0 x hx
      let g (i : Fin d) (x : E) : ℝ :=
        η x * chosenWeakPartialOrZero p i u Ω x +
          fderiv ℝ η x (EuclideanSpace.single i 1) * u x
      have hηderiv (i : Fin d) : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) Ω :=
        (hη.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const
      have hg_memLp (i : Fin d) : MemLp (g i) p (volume.restrict Ω) := by
        have h1 : MemLp (fun x => η x * chosenWeakPartialOrZero p i u Ω x)
            p (volume.restrict Ω) := by
          have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
            intro x hx
            have h := hC 0 (Nat.zero_le _) x hx
            simpa only [norm_iteratedFDeriv_zero] using h
          refine MemLp.of_le_mul (g := chosenWeakPartialOrZero p i u Ω) (c := C)
            (chosenWeakPartialOrZero_memLp_of_mem hu.1 i) ?_ ?_
          · exact hη.continuousOn.aestronglyMeasurable hΩ.measurableSet |>.mul
              (chosenWeakPartialOrZero_memLp_of_mem hu.1 i).aestronglyMeasurable
          · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
            exact Filter.Eventually.of_forall fun x hx => by
              calc
                ‖η x * chosenWeakPartialOrZero p i u Ω x‖ =
                    ‖η x‖ * ‖chosenWeakPartialOrZero p i u Ω x‖ := norm_mul _ _
                _ ≤ C * ‖chosenWeakPartialOrZero p i u Ω x‖ := by
                      gcongr
                      exact h0 x hx
        have h2 : MemLp
            (fun x => fderiv ℝ η x (EuclideanSpace.single i 1) * u x)
            p (volume.restrict Ω) := by
          have h1b : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ C := by
            intro x hx
            have h := hC 1 (Nat.succ_le_succ (Nat.zero_le _)) x hx
            simpa only [norm_iteratedFDeriv_one] using h
          refine MemLp.of_le_mul (g := u) (c := C) hu.1.1 ?_ ?_
          · exact hηderiv i |>.continuousOn.aestronglyMeasurable hΩ.measurableSet |>.mul
              hu.1.1.aestronglyMeasurable
          · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
            exact Filter.Eventually.of_forall fun x hx => by
              calc
                ‖fderiv ℝ η x (EuclideanSpace.single i 1) * u x‖ =
                    ‖fderiv ℝ η x (EuclideanSpace.single i 1)‖ * ‖u x‖ := norm_mul _ _
                _ ≤ ‖fderiv ℝ η x‖ * ‖u x‖ := by
                      gcongr
                      exact ContinuousLinearMap.le_opNorm _ _ |>.trans (by
                        rw [show ‖(EuclideanSpace.single i (1 : ℝ))‖ = 1 by simp,
                          mul_one])
                _ ≤ C * ‖u x‖ := by
                      gcongr
                      exact h1b x hx
        convert h1.add h2 using 1
      let hw : DeGiorgi.MemW1pWitness p (fun x => η x * u x) Ω :=
        { memLp := hprod
          weakGrad := fun x => WithLp.toLp 2 (fun i => g i x)
          weakGrad_component_memLp := fun i => by
            simpa only [WithLp.ofLp_toLp] using hg_memLp i
          isWeakGrad := fun i =>
            DeGiorgi.HasWeakPartialDeriv.mul_contDiffOn hΩ
              (chosenWeakPartialOrZero_isWeakPartial_of_mem hu.1 i) hη
              (hu.1.1.locallyIntegrable hp)
              ((chosenWeakPartialOrZero_memLp_of_mem hu.1 i).locallyIntegrable hp) }
      have hgrad (i : Fin d) : MemWkp k p (fun x => g i x) Ω := by
        have h1 : MemWkp k p
            (fun x => η x * chosenWeakPartialOrZero p i u Ω x) Ω :=
          ih (η := η) (u := chosenWeakPartialOrZero p i u Ω) hη
            (fun j hj x hx => hC j (Nat.le_trans hj (Nat.le_succ k)) x hx)
            (huw.chosenWeakPartial_mem i)
        have h2 : MemWkp k p
            (fun x => fderiv ℝ η x (EuclideanSpace.single i 1) * u x) Ω :=
          ih (η := fun x => fderiv ℝ η x (EuclideanSpace.single i 1)) (u := u)
            (hηderiv i)
            (fun j hj x hx =>
              (norm_iteratedFDeriv_partial_le_of_contDiffOn hΩ hη i j hx).trans
                (hC (j + 1) (Nat.succ_le_succ hj) x hx))
            huw.le_succ
        simpa only [g] using MemWkp.add (d := d) hp hΩ h1 h2
      refine MemWkp.of_weakGrad_memWkp hp hΩ hw (fun i => ?_)
      dsimp only [hw]
      simpa only [WithLp.ofLp_toLp] using hgrad i

theorem MemWkp.finset_sum_mul_of_contDiffOn
    (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω)
    {A Y : ι → E → ℝ}
    (hA : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (A j) Ω)
    (hAbound : ∀ j k, k ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k (A j) x‖ ≤ C)
    (hY : ∀ j, MemWkp K p (Y j) Ω) :
    MemWkp K p (fun x => ∑ j, A j x * Y j x) Ω := by
  classical
  let C (j : ι) : ℝ := (Finset.range (K + 1)).sum
    (fun k => if hk : k ≤ K then max 0 (Classical.choose (hAbound j k hk)) else 0)
  have hC_bound (j : ι) : ∀ k ≤ K, ∀ x ∈ Ω,
      ‖iteratedFDeriv ℝ k (A j) x‖ ≤ C j := by
    intro k hk x hx
    have hk' : k ∈ Finset.range (K + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hterm : max 0 (Classical.choose (hAbound j k hk)) ≤ C j := by
      dsimp only [C]
      have hsingle := Finset.single_le_sum
        (s := Finset.range (K + 1))
        (f := fun k => if hk : k ≤ K then
          max 0 (Classical.choose (hAbound j k hk)) else 0)
        (fun i _ => by split_ifs <;> positivity) hk'
      simpa only [dite_eq_left hk] using hsingle
    have hchoose : Classical.choose (hAbound j k hk) ≤
        max 0 (Classical.choose (hAbound j k hk)) := le_max_right _ _
    exact ((Classical.choose_spec (hAbound j k hk)).2 x hx).trans
      (hchoose.trans hterm)
  have hterm (j : ι) : MemWkp K p (fun x => A j x * Y j x) Ω :=
    MemWkp.smul_contDiffOn_bounded K hp hΩ (hA j) (hC_bound j) (hY j)
  have hsum : ∀ s : Finset ι,
      MemWkp K p (fun x => ∑ j ∈ s, A j x * Y j x) Ω := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simpa only [Finset.sum_empty] using
          (MemWkp_zero_fun (d := d) (k := K) hp hΩ)
    | insert j s hj ih =>
        simpa only [Finset.sum_insert hj] using
          (MemWkp.add (d := d) hp hΩ (hterm j) ih)
  simpa using hsum Finset.univ

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Parameter
public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.SmoothCoefWeakPartialIBP
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialTree
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakDerivativeFiniteSum
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

public section

section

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

end

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem memWkp_mul_of_finite_weak_partial_trees
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (A Y : ∀ n : ℕ, (Fin n → Fin d) → E → ℝ)
    (hA : ∀ n ≤ K, ∀ α, MemLp (A n α) ∞ (volume.restrict Ω))
    (hY : ∀ n ≤ K, ∀ α, MemLp (Y n α) p (volume.restrict Ω))
    (hAsmooth : ∀ n < K, ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (A n α) Ω)
    (hDA : ∀ n < K, ∀ α i,
      A (n + 1) (Fin.cons i α) =ᵐ[volume.restrict Ω]
        fun x => fderiv ℝ (A n α) x (EuclideanSpace.single i 1))
    (hYweak : ∀ n < K, ∀ α i,
      DeGiorgi.HasWeakPartialDeriv i (Y (n + 1) (Fin.cons i α)) (Y n α) Ω) :
    MemWkp K p (fun x => A 0 (fun i => Fin.elim0 i) x *
      Y 0 (fun i => Fin.elim0 i) x) Ω := by
  let _ : ENNReal.HolderTriple p ∞ p := ENNReal.HolderTriple.instInfty p
  have hnode : ∀ k n m α β, n + k ≤ K → m + k ≤ K →
      MemWkp k p (fun x => A n α x * Y m β x) Ω := by
    intro k
    induction k with
    | zero =>
        intro n m α β hn hm
        exact ((hY m (by omega) β).mul (hA n (by omega) α)).ae_eq
          (Filter.Eventually.of_forall (fun x => by simp [Pi.mul_apply, mul_comm]))
    | succ k ih =>
        intro n m α β hn hm
        have hnK : n < K := by omega
        have hmK : m < K := by omega
        have hAY : MemLp (fun x => A n α x * Y m β x) p (volume.restrict Ω) := by
          exact ((hY m (by omega) β).mul (hA n (by omega) α)).ae_eq
            (Filter.Eventually.of_forall (fun x => by simp [Pi.mul_apply, mul_comm]))
        apply memWkp_succ_of_hasWeakPartialDeriv hp hΩ hAY
          (g := fun i x => A n α x * Y (m + 1) (Fin.cons i β) x +
            A (n + 1) (Fin.cons i α) x * Y m β x)
        · intro i
          exact MemWkp.add hp hΩ
            (ih n (m + 1) α (Fin.cons i β) (by omega) (by omega))
            (ih (n + 1) m (Fin.cons i α) β (by omega) (by omega))
        · intro i
          have hw := (hYweak m hmK β i).mul_contDiffOn hΩ (hAsmooth n hnK α)
            ((hY m (by omega) β).locallyIntegrable hp)
            ((hY (m + 1) (by omega) (Fin.cons i β)).locallyIntegrable hp)
          intro φ hφ hφc hφs
          refine (hw φ hφ hφc hφs).trans ?_
          congr 1
          apply integral_congr_ae
          filter_upwards [hDA n hnK α i] with x hx
          rw [hx]
  exact hnode K 0 0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (by omega) (by omega)

theorem ae_memWkp_of_finite_sum_weak_partial_trees
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (f : Z × E → ℝ)
    (A Y : ι → ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hA : ∀ j n, n ≤ K → ∀ α, MemLp (A j n α) ∞ (μ.prod (volume.restrict Ω)))
    (hY : ∀ j n, n ≤ K → ∀ α, MemLp (Y j n α) p (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ j n, n < K → ∀ α, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A j n α (t, x)) Ω)
    (hDA : ∀ j n, n < K → ∀ α i,
      A j (n + 1) (Fin.cons i α) =ᵐ[μ.prod (volume.restrict Ω)]
        fun q => fderiv ℝ (fun x => A j n α (q.1, x)) q.2 (EuclideanSpace.single i 1))
    (hYweak : ∀ j n, n < K → ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => Y j (n + 1) (Fin.cons i α) (t, x))
        (fun x => Y j n α (t, x)) Ω)
    (hf : f =ᵐ[μ.prod (volume.restrict Ω)] fun q => ∑ j,
      A j 0 (fun i => Fin.elim0 i) q * Y j 0 (fun i => Fin.elim0 i) q) :
    ∀ᵐ t ∂μ, MemWkp K p (fun x => f (t, x)) Ω := by
  classical
  let _ : ENNReal.HolderTriple p ∞ p := ENNReal.HolderTriple.instInfty p
  have hAslice : ∀ j n (hn : n ≤ K) α, ∀ᵐ t ∂μ,
      MemLp (fun x => A j n α (t, x)) ∞ (volume.restrict Ω) :=
    fun j n hn α => (hA j n hn α).prodMk_left_top
  have hYslice : ∀ j n (hn : n ≤ K) α, ∀ᵐ t ∂μ,
      MemLp (fun x => Y j n α (t, x)) p (volume.restrict Ω) := by
    intro j n hn α
    by_cases hptop : p = ⊤
    · subst p
      exact (hY j n hn α).prodMk_left_top
    · exact (hY j n hn α).prodMk_left hptop
  have hDAslice : ∀ j n (hn : n < K) α i, ∀ᵐ t ∂μ,
      (fun x => A j (n + 1) (Fin.cons i α) (t, x)) =ᵐ[volume.restrict Ω]
        fun x => fderiv ℝ (fun y => A j n α (t, y)) x (EuclideanSpace.single i 1) :=
    fun j n hn α i => Measure.ae_ae_of_ae_prod (hDA j n hn α i)
  have hAp := ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
    ae_all_iff.mpr fun hn => ae_all_iff.mpr (hAslice j n hn)
  have hYp := ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
    ae_all_iff.mpr fun hn => ae_all_iff.mpr (hYslice j n hn)
  have hAsp := ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
    ae_all_iff.mpr fun hn => ae_all_iff.mpr (hAsmooth j n hn)
  have hDAp := ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
    ae_all_iff.mpr fun hn => ae_all_iff.mpr fun α => ae_all_iff.mpr (hDAslice j n hn α)
  have hYwp := ae_all_iff.mpr fun j => ae_all_iff.mpr fun n =>
    ae_all_iff.mpr fun hn => ae_all_iff.mpr fun α => ae_all_iff.mpr (hYweak j n hn α)
  filter_upwards [hAp, hYp, hAsp, hDAp, hYwp, Measure.ae_ae_of_ae_prod hf]
    with t hAt hYt hAst hDAt hYwt hft
  apply (MemWkp_congr_ae hp hΩ hft).mpr
  have hterm (j : ι) : MemWkp K p (fun x =>
      A j 0 (fun i => Fin.elim0 i) (t, x) * Y j 0 (fun i => Fin.elim0 i) (t, x)) Ω :=
    memWkp_mul_of_finite_weak_partial_trees hp hΩ K
      (fun n α x => A j n α (t, x)) (fun n α x => Y j n α (t, x))
      (hAt j) (hYt j) (hAst j) (hDAt j) (hYwt j)
  have hsum : MemWkp K p (fun x => ∑ j, (1 : ℝ) *
      (A j 0 (fun i => Fin.elim0 i) (t, x) * Y j 0 (fun i => Fin.elim0 i) (t, x))) Ω := by
    apply MemWkp.finset_sum_mul_of_contDiffOn (K := K) (p := p) (ι := ι)
      (A := fun _ : ι => fun _ : E => (1 : ℝ))
      (Y := fun j x => A j 0 (fun i => Fin.elim0 i) (t, x) *
        Y j 0 (fun i => Fin.elim0 i) (t, x)) hp hΩ
    · intro j
      exact contDiffOn_const
    · intro j k hk
      refine ⟨1, zero_le_one, ?_⟩
      intro x hx
      by_cases hk0 : k = 0
      · subst k
        simp
      · rw [iteratedFDeriv_const_of_ne hk0]
        simp
    · intro j
      exact hterm j
  simpa only [one_mul] using hsum

private theorem hasWeakPartialDeriv_sum
    {ι : Type*} [Fintype ι] {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E}
    {V W : ι → E → ℝ} {i : Fin d}
    (hV : ∀ j, MemLp (V j) p (volume.restrict Ω))
    (hW : ∀ j, MemLp (W j) p (volume.restrict Ω))
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv i (W j) (V j) Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => ∑ j, W j x) (fun x => ∑ j, V j x) Ω := by
  intro φ hφ hφc hφs
  have hI j : Integrable (fun x => V j x *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    (hV j).locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ (EuclideanSpace.single i 1))
  have hJ j : Integrable (fun x => W j x * φ x) (volume.restrict Ω) :=
    (hW j).locallyIntegrable hp |>.integrable_smul_right_of_hasCompactSupport
      hφ.continuous hφc
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => hI j, integral_finsetSum _ fun j _ => hJ j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => hweak j φ hφ hφc hφs

theorem exists_lp_weak_partial_tree_of_finite_sum
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (f : Lp ℝ p (μ.prod (volume.restrict Ω)))
    (A Y : ι → ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hA : ∀ j n, n ≤ K → ∀ α, MemLp (A j n α) ∞ (μ.prod (volume.restrict Ω)))
    (hY : ∀ j n, n ≤ K → ∀ α, MemLp (Y j n α) p (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ j n, n < K → ∀ α, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A j n α (t, x)) Ω)
    (hDA : ∀ j n, n < K → ∀ α i,
      A j (n + 1) (Fin.cons i α) =ᵐ[μ.prod (volume.restrict Ω)]
        fun q => fderiv ℝ (fun x => A j n α (q.1, x)) q.2 (EuclideanSpace.single i 1))
    (hYweak : ∀ j n, n < K → ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => Y j (n + 1) (Fin.cons i α) (t, x))
        (fun x => Y j n α (t, x)) Ω)
    (hf : f =ᵐ[μ.prod (volume.restrict Ω)] fun q => ∑ j,
      A j 0 (fun i => Fin.elim0 i) q * Y j 0 (fun i => Fin.elim0 i) q) :
    ∃ F : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)),
      F 0 (fun i => Fin.elim0 i) = f ∧
        ∀ n < K, ∀ α i, ∀ᵐ t ∂μ,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => F (n + 1) (Fin.cons i α) (t, x))
            (fun x => F n α (t, x)) Ω := by
  classical
  have hslices {g : Z × E → ℝ} (hg : MemLp g p (μ.prod (volume.restrict Ω))) :
      ∀ᵐ t ∂μ, MemLp (fun x => g (t, x)) p (volume.restrict Ω) := by
    by_cases hpt : p = ⊤
    · subst p
      exact hg.prodMk_left_top
    · exact hg.prodMk_left hpt
  induction K generalizing ι f with
  | zero =>
      exact ⟨fun _ _ => f, rfl, fun n hn => by omega⟩
  | succ K ih =>
      let e : Fin 0 → Fin d := fun i => Fin.elim0 i
      let V := fun j q => A j 0 e q * Y j 0 e q
      let D := fun i j q => A j 0 e q * Y j 1 (Fin.cons i e) q +
        A j 1 (Fin.cons i e) q * Y j 0 e q
      let W := fun i q => ∑ j, D i j q
      have hV j : MemLp (V j) p (μ.prod (volume.restrict Ω)) :=
        by
          exact ((hY j 0 (by omega) e).mul (hA j 0 (by omega) e)).ae_eq
            (Filter.Eventually.of_forall (fun q => by simp [V, Pi.mul_apply, mul_comm]))
      have hD i j : MemLp (D i j) p (μ.prod (volume.restrict Ω)) :=
        by
          have hD' :=
            ((hY j 1 (by omega) (Fin.cons i e)).mul (r := p) (hA j 0 (by omega) e)).add
              ((hY j 0 (by omega) e).mul (r := p) (hA j 1 (by omega) (Fin.cons i e)))
          exact hD'.ae_eq
            (Filter.Eventually.of_forall (fun q => by simp [D, Pi.add_apply, Pi.mul_apply, mul_comm]))
      have hW i : MemLp (W i) p (μ.prod (volume.restrict Ω)) :=
        memLp_finsetSum Finset.univ fun j _ => hD i j
      let w := fun i => (hW i).toLp (W i)
      have hweak i : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
          (fun x => w i (t, x)) (fun x => f (t, x)) Ω := by
        have hterm j : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
            (fun x => D i j (t, x)) (fun x => V j (t, x)) Ω := by
          filter_upwards [hAsmooth j 0 (by omega) e, hYweak j 0 (by omega) e i,
            hslices (hY j 0 (by omega) e),
            hslices (hY j 1 (by omega) (Fin.cons i e)),
            Measure.ae_ae_of_ae_prod (hDA j 0 (by omega) e i)]
            with t hAt hwt hYt hDYt hDAt
          have hw := hwt.mul_contDiffOn hΩ hAt
            (hYt.locallyIntegrable hp) (hDYt.locallyIntegrable hp)
          intro φ hφ hφc hφs
          refine (hw φ hφ hφc hφs).trans ?_
          congr 1
          apply integral_congr_ae
          filter_upwards [hDAt] with x hx
          dsimp [D]
          rw [hx]
        filter_upwards [ae_all_iff.mpr hterm,
          ae_all_iff.mpr (fun j => hslices (hV j)),
          ae_all_iff.mpr (fun j => hslices (hD i j)),
          Measure.ae_ae_of_ae_prod hf,
          Measure.ae_ae_of_ae_prod (hW i).coeFn_toLp] with t hwt hVt hDt hft hWt
        have hw := hasWeakPartialDeriv_sum hp hVt hDt hwt
        intro φ hφ hφc hφs
        calc
          (∫ x in Ω, f (t, x) * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
              ∫ x in Ω, (∑ j, V j (t, x)) * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
            apply integral_congr_ae
            filter_upwards [hft] with x hx
            rw [hx]
          _ = -∫ x in Ω, (∑ j, D i j (t, x)) * φ x := hw φ hφ hφc hφs
          _ = -∫ x in Ω, w i (t, x) * φ x := by
            congr 1
            apply integral_congr_ae
            filter_upwards [hWt] with x hx
            rw [hx]
      have hchild i :
          ∃ F : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)),
            F 0 e = w i ∧ ∀ n < K, ∀ α r, ∀ᵐ t ∂μ,
              DeGiorgi.HasWeakPartialDeriv r
                (fun x => F (n + 1) (Fin.cons r α) (t, x))
                (fun x => F n α (t, x)) Ω := by
        let B : ι ⊕ ι → ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ :=
          Sum.elim (fun j n α => A j n α) (fun j n α => A j (n + 1) (Fin.snoc α i))
        let U : ι ⊕ ι → ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ :=
          Sum.elim (fun j n α => Y j (n + 1) (Fin.snoc α i)) (fun j n α => Y j n α)
        apply ih (w i) B U
        · intro j n hn α
          cases j with
          | inl j => exact hA j n (by omega) α
          | inr j => exact hA j (n + 1) (by omega) (Fin.snoc α i)
        · intro j n hn α
          cases j with
          | inl j => exact hY j (n + 1) (by omega) (Fin.snoc α i)
          | inr j => exact hY j n (by omega) α
        · intro j n hn α
          cases j with
          | inl j => exact hAsmooth j n (by omega) α
          | inr j => exact hAsmooth j (n + 1) (by omega) (Fin.snoc α i)
        · intro j n hn α r
          cases j with
          | inl j => exact hDA j n (by omega) α r
          | inr j =>
              simpa only [B, Sum.elim_inr, Fin.cons_snoc_eq_snoc_cons] using
                hDA j (n + 1) (by omega) (Fin.snoc α i) r
        · intro j n hn α r
          cases j with
          | inl j =>
              simpa only [U, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
                hYweak j (n + 1) (by omega) (Fin.snoc α i) r
          | inr j => exact hYweak j n (by omega) α r
        · refine ((hW i).coeFn_toLp).trans ?_
          apply Filter.Eventually.of_forall
          intro q
          simp only [W, D, B, U, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Finset.sum_add_distrib]
          congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> congr 2 <;>
            funext r <;> fin_cases r <;> rfl
      choose C hC hCW using hchild
      let F : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)) :=
        fun n => match n with
        | 0 => fun _ => f
        | n + 1 => fun α => C (α (Fin.last n)) n (Fin.init α)
      refine ⟨F, rfl, ?_⟩
      intro n hn α i
      cases n with
      | zero =>
          have hα : α = e := Subsingleton.elim _ _
          subst α
          have he : Fin.init (Fin.cons i e : Fin 1 → Fin d) = e :=
            Subsingleton.elim _ _
          simpa only [F, Fin.cons_zero, Fin.last_zero, hC,
            he] using hweak i
      | succ n =>
          obtain ⟨β, j, rfl⟩ : ∃ (β : Fin n → Fin d) (j : Fin d), α = Fin.snoc β j :=
            ⟨Fin.init α, α (Fin.last n), (Fin.snoc_init_self α).symm⟩
          simpa only [F, Fin.cons_snoc_eq_snoc_cons, Fin.snoc_last, Fin.init_snoc] using
            hCW j n (by omega) β i

theorem ae_memWkp_and_memLp_wkpNorm_of_finite_sum_weak_partial_trees
    {Z ι : Type*} [MeasurableSpace Z] [Fintype ι] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (f : Z × E → ℝ)
    (A Y : ι → ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hA : ∀ j n, n ≤ K → ∀ α, MemLp (A j n α) ∞ (μ.prod (volume.restrict Ω)))
    (hY : ∀ j n, n ≤ K → ∀ α, MemLp (Y j n α) p (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ j n, n < K → ∀ α, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A j n α (t, x)) Ω)
    (hDA : ∀ j n, n < K → ∀ α i,
      A j (n + 1) (Fin.cons i α) =ᵐ[μ.prod (volume.restrict Ω)]
        fun q => fderiv ℝ (fun x => A j n α (q.1, x)) q.2 (EuclideanSpace.single i 1))
    (hYweak : ∀ j n, n < K → ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => Y j (n + 1) (Fin.cons i α) (t, x))
        (fun x => Y j n α (t, x)) Ω)
    (hf : f =ᵐ[μ.prod (volume.restrict Ω)] fun q => ∑ j,
      A j 0 (fun i => Fin.elim0 i) q * Y j 0 (fun i => Fin.elim0 i) q) :
    (∀ᵐ t ∂μ, MemWkp K p (fun x => f (t, x)) Ω) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm K p (fun x => f (t, x)) Ω).toReal) p μ := by
  let _ : ENNReal.HolderTriple p ∞ p := ENNReal.HolderTriple.instInfty p
  have hfLp : MemLp f p (μ.prod (volume.restrict Ω)) :=
    (have hsum := memLp_finsetSum Finset.univ fun j _ =>
      (hY j 0 (by omega) (fun i => Fin.elim0 i)).mul (r := p)
        (hA j 0 (by omega) (fun i => Fin.elim0 i))
    have hsum' := hsum.ae_eq
      (Filter.Eventually.of_forall (fun q => by simp [Pi.mul_apply, mul_comm]))
    hsum'.ae_eq hf.symm)
  obtain ⟨F, hF, hFW⟩ := exists_lp_weak_partial_tree_of_finite_sum hp hΩ K
    (hfLp.toLp f) A Y hA hY hAsmooth hDA hYweak (hfLp.coeFn_toLp.trans hf)
  have heq : ∀ᵐ t ∂μ, (fun x => F 0 (fun i => Fin.elim0 i) (t, x)) =ᵐ[volume.restrict Ω]
      fun x => f (t, x) := by
    rw [hF]
    exact Measure.ae_ae_of_ae_prod hfLp.coeFn_toLp
  obtain ⟨hmem, hnorm⟩ := ae_memWkp_and_memLp_wkpNorm_of_finite_weak_partial_tree hp hpt hΩ K
    (fun n α q => F n α q) (fun n _ α => Lp.memLp (F n α)) hFW
  constructor
  · filter_upwards [hmem, heq] with t ht he
    exact (MemWkp_congr_ae hp hΩ he).mp ht
  · apply hnorm.ae_eq
    filter_upwards [heq] with t ht
    exact congrArg ENNReal.toReal (wkpNorm_congr_ae hp hΩ ht)

theorem ae_memWkp_mul_and_memLp_wkpNorm_of_finite_weak_partial_trees
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) {Ω : Set E} (hΩ : IsOpen Ω) (K : ℕ)
    (A Y : ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hA : ∀ n, n ≤ K → ∀ α, MemLp (A n α) ∞ (μ.prod (volume.restrict Ω)))
    (hY : ∀ n, n ≤ K → ∀ α, MemLp (Y n α) p (μ.prod (volume.restrict Ω)))
    (hAsmooth : ∀ n, n < K → ∀ α, ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A n α (t, x)) Ω)
    (hDA : ∀ n, n < K → ∀ α i,
      A (n + 1) (Fin.cons i α) =ᵐ[μ.prod (volume.restrict Ω)]
        fun q => fderiv ℝ (fun x => A n α (q.1, x)) q.2 (EuclideanSpace.single i 1))
    (hYweak : ∀ n, n < K → ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => Y (n + 1) (Fin.cons i α) (t, x))
        (fun x => Y n α (t, x)) Ω) :
    (∀ᵐ t ∂μ, MemWkp K p (fun x => A 0 (fun i => Fin.elim0 i) (t, x) *
      Y 0 (fun i => Fin.elim0 i) (t, x)) Ω) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm K p
        (fun x => A 0 (fun i => Fin.elim0 i) (t, x) *
          Y 0 (fun i => Fin.elim0 i) (t, x)) Ω).toReal) p μ := by
  simpa only [Fintype.sum_unique] using
    ae_memWkp_and_memLp_wkpNorm_of_finite_sum_weak_partial_trees hp hpt hΩ K
      (fun q => A 0 (fun i => Fin.elim0 i) q * Y 0 (fun i => Fin.elim0 i) q)
      (fun _ : Unit => A) (fun _ : Unit => Y)
      (fun _ => hA) (fun _ => hY) (fun _ => hAsmooth) (fun _ => hDA) (fun _ => hYweak)
      (Filter.Eventually.of_forall fun _ => by simp only [Fintype.sum_unique])

theorem exists_lp_weak_partial_tree_of_finite_sum_of_contDiffOn
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} {J : Set Z} (hJ : IsCompact J)
    {W Ω : Set E} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (K : ℕ)
    (f : Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (A : ι → Z × E → ℝ)
    (hA : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (A j) (J ×ˢ W))
    (Y : ι → ∀ n : ℕ, (Fin n → Fin d) → Z × E → ℝ)
    (hY : ∀ j n, n ≤ K → ∀ α, MemLp (Y j n α) p ((μ.restrict J).prod (volume.restrict Ω)))
    (hYweak : ∀ j n, n < K → ∀ α i, ∀ᵐ t ∂μ.restrict J,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => Y j (n + 1) (Fin.cons i α) (t, x))
        (fun x => Y j n α (t, x)) Ω)
    (hf : f =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun q => ∑ j,
      A j q * Y j 0 (fun i => Fin.elim0 i) q) :
    ∃ F : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)),
      F 0 (fun i => Fin.elim0 i) = f ∧
        ∀ n < K, ∀ α i, ∀ᵐ t ∂μ.restrict J,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => F (n + 1) (Fin.cons i α) (t, x))
            (fun x => F n α (t, x)) Ω := by
  let B := fun j n (α : Fin n → Fin d) (q : Z × E) =>
    iteratedFDeriv ℝ n (fun x => A j (q.1, x)) q.2 (fun i => EuclideanSpace.single (α i) 1)
  have hjet (j n) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : Z × E => iteratedFDeriv ℝ n (fun x => A j (q.1, x)) q.2) (J ×ˢ W) :=
    spatial_iteratedFDeriv_contDiffOn (𝕜 := ℝ) (G := fun t x => A j (t, x)) hW (hA j) n
  have hB (j n α) : ContDiffOn ℝ (⊤ : ℕ∞) (B j n α) (J ×ˢ W) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ
      (fun i => EuclideanSpace.single (α i) 1)).contDiff.comp_contDiffOn (hjet j n)
  have hmem : ∀ᵐ q ∂(μ.restrict J).prod (volume.restrict Ω), q ∈ J ×ˢ Ω := by
    apply (Measure.ae_prod_iff_ae_ae (hJ.measurableSet.prod hΩ.measurableSet)).mpr
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    exact (ae_restrict_mem hΩ.measurableSet).mono fun x hx => ⟨ht, hx⟩
  have hBmem (j n α) : MemLp (B j n α) ∞ ((μ.restrict J).prod (volume.restrict Ω)) := by
    have hb := ((hB j n α).continuousOn.mono (prod_mono Subset.rfl hΩW)).memLp_top_of_subset_isCompact
      (hJ.prod hΩc) (hJ.measurableSet.prod hΩ.measurableSet) (prod_mono Subset.rfl subset_closure)
      (μ := (μ.restrict J).prod (volume.restrict Ω))
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hb
  have hBs (j n α) : ∀ᵐ t ∂μ.restrict J,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B j n α (t, x)) Ω := by
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    exact (hB j n α).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨ht, hΩW (subset_closure hx)⟩)
  have hDB (j n α k) :
      B j (n + 1) (Fin.cons k α) =ᵐ[(μ.restrict J).prod (volume.restrict Ω)]
        fun q => fderiv ℝ (fun x => B j n α (q.1, x)) q.2 (EuclideanSpace.single k 1) := by
    filter_upwards [hmem] with q hq
    have hc : ContDiffOn ℝ (⊤ : ℕ∞)
        (iteratedFDeriv ℝ n (fun x => A j (q.1, x))) W :=
      (hjet j n).comp (contDiffOn_const.prodMk contDiffOn_id) (fun x hx => ⟨hq.1, hx⟩)
    have hd := (hc.differentiableOn (by simp) q.2 (hΩW (subset_closure hq.2))).differentiableAt
      (hW.mem_nhds (hΩW (subset_closure hq.2)))
    simpa only [B, Fin.tail_def, Fin.cons_succ, Fin.cons_zero] using
      (hd.iteratedFDeriv_succ_apply_left'
        (m := fun i => EuclideanSpace.single (Fin.cons k α i) 1))
  apply exists_lp_weak_partial_tree_of_finite_sum hp hΩ K f B Y
    (fun j n _ α => hBmem j n α) hY (fun j n _ α => hBs j n α)
    (fun j n _ α k => hDB j n α k) hYweak
  simpa only [B, iteratedFDeriv_zero_apply] using hf

theorem exists_lp_weak_deriv_partial_tree_of_finite_sum
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    {J V : Set Z} (hJ : IsCompact J) (hV : IsOpen V) (hJV : J ⊆ V)
    {W Ω : Set E} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (N : ℕ) (v : Z)
    (f : Z × E → ℝ) (A : ι → Z × E → ℝ)
    (hA : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (A j) (V ×ˢ W))
    (Y DY : ι → ∀ m : ℕ, (Fin m → Fin d) →
      Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (hY : ∀ j m, m < N → ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => Y j (m + 1) (Fin.cons i β) (t, z)) (fun z => Y j m β (t, z)) Ω)
    (hDY : ∀ j m, m < N → ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => DY j (m + 1) (Fin.cons i β) (t, z)) (fun z => DY j m β (t, z)) Ω)
    (htime : ∀ j (φ : Z × E → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ interior J ×ˢ Ω →
      (∫ q, Y j 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (v, 0)
        ∂(μ.restrict J).prod (volume.restrict Ω)) =
        -∫ q, DY j 0 (fun i => Fin.elim0 i) q * φ q ∂(μ.restrict J).prod (volume.restrict Ω))
    (hf : f =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun q =>
      ∑ j, A j q * Y j 0 (fun i => Fin.elim0 i) q) :
    ∃ R : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)),
      (R 0 (fun i => Fin.elim0 i) =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun q =>
        ∑ j, (A j q * DY j 0 (fun i => Fin.elim0 i) q +
          fderiv ℝ (A j) q (v, 0) * Y j 0 (fun i => Fin.elim0 i) q)) ∧
      (∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => R (m + 1) (Fin.cons i β) (t, z)) (fun z => R m β (t, z)) Ω) ∧
      ∀ φ : Z × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ interior J ×ˢ Ω →
        (∫ q, f q * fderiv ℝ φ q (v, 0) ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ q, R 0 (fun i => Fin.elim0 i) q * φ q ∂(μ.restrict J).prod (volume.restrict Ω) := by
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  let DA := fun j q => fderiv ℝ (A j) q (v, 0)
  have hDA (j) : ContDiffOn ℝ (⊤ : ℕ∞) (DA j) (V ×ˢ W) :=
    ((hA j).fderiv_of_isOpen (hV.prod hW) (by simp)).clm_apply contDiffOn_const
  have hmem : ∀ᵐ q ∂(μ.restrict J).prod (volume.restrict Ω), q ∈ J ×ˢ Ω := by
    apply (Measure.ae_prod_iff_ae_ae (hJ.measurableSet.prod hΩ.measurableSet)).mpr
    filter_upwards [ae_restrict_mem hJ.measurableSet] with t ht
    exact (ae_restrict_mem hΩ.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hbounded {B : Z × E → ℝ} (hB : ContDiffOn ℝ (⊤ : ℕ∞) B (V ×ˢ W)) :
      MemLp B ∞ ((μ.restrict J).prod (volume.restrict Ω)) := by
    have h := (hB.continuousOn.mono (prod_mono hJV hΩW)).memLp_top_of_subset_isCompact
      (hJ.prod hΩc) (hJ.measurableSet.prod hΩ.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (μ.restrict J).prod (volume.restrict Ω))
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h
  have hregion : interior J ×ˢ Ω ⊆ V ×ˢ W :=
    prod_mono (interior_subset.trans hJV) (subset_closure.trans hΩW)
  obtain ⟨D, hD, hDtime⟩ := exists_lp_weak_deriv_of_ae_eq_finite_sum
    Finset.univ (isOpen_interior.prod hΩ) hp (v, 0) f (fun j => Y j 0 e) (fun j => DY j 0 e) A
    (fun j _ => hbounded (hA j)) (fun j _ => hbounded (hDA j))
    (fun j _ => (hA j).mono hregion) (fun j _ => htime j) hf
  let B : ι ⊕ ι → Z × E → ℝ := Sum.elim A DA
  let U : ι ⊕ ι → ∀ m : ℕ, (Fin m → Fin d) → Z × E → ℝ :=
    Sum.elim (fun j m β q => DY j m β q) (fun j m β q => Y j m β q)
  have hB (j : ι ⊕ ι) : ContDiffOn ℝ (⊤ : ℕ∞) (B j) (J ×ˢ W) := by
    cases j with
    | inl j => exact (hA j).mono (prod_mono hJV Subset.rfl)
    | inr j => exact (hDA j).mono (prod_mono hJV Subset.rfl)
  have hU (j : ι ⊕ ι) (m β) : MemLp (U j m β) p ((μ.restrict J).prod (volume.restrict Ω)) := by
    cases j with
    | inl j => exact Lp.memLp (DY j m β)
    | inr j => exact Lp.memLp (Y j m β)
  have hUw (j : ι ⊕ ι) (m) (hm : m < N) (β i) : ∀ᵐ t ∂μ.restrict J,
      DeGiorgi.HasWeakPartialDeriv i
        (fun z => U j (m + 1) (Fin.cons i β) (t, z)) (fun z => U j m β (t, z)) Ω := by
    cases j with
    | inl j => exact hDY j m hm β i
    | inr j => exact hY j m hm β i
  have hsum : D =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun q => ∑ j : ι ⊕ ι, B j q * U j 0 e q := by
    filter_upwards [hD] with q hq
    simpa only [B, U, DA, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_add_distrib] using hq
  obtain ⟨R, hR, hRw⟩ := exists_lp_weak_partial_tree_of_finite_sum_of_contDiffOn
    hJ hW hΩ hΩc hΩW hp N D B hB U (fun j m _ β => hU j m β) hUw hsum
  refine ⟨R, ?_, hRw, ?_⟩
  · rw [hR]
    exact hD
  · rw [hR]
    exact hDtime

theorem exists_lp_mixed_weak_partial_trees_of_finite_sum
    {Z ι : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] [Fintype ι]
    {μ : Measure Z} [IsLocallyFiniteMeasure μ]
    {J V : Set Z} (hJ : IsCompact J) (hV : IsOpen V) (hJV : J ⊆ V)
    {W Ω : Set E} (hW : IsOpen W) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩW : closure Ω ⊆ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (K N : ℕ) (v : Z)
    (f : Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (A : ι → Z × E → ℝ)
    (hA : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (A j) (V ×ˢ W))
    (Y : ι → ℕ → ∀ m : ℕ, (Fin m → Fin d) →
      Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)))
    (hY : ∀ j k, k ≤ K → ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
      (fun z => Y j k (m + 1) (Fin.cons i β) (t, z)) (fun z => Y j k m β (t, z)) Ω)
    (htime : ∀ j k, k < K → ∀ φ : Z × E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ interior J ×ˢ Ω →
      (∫ q, Y j k 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (v, 0)
        ∂(μ.restrict J).prod (volume.restrict Ω)) =
        -∫ q, Y j (k + 1) 0 (fun i => Fin.elim0 i) q * φ q ∂(μ.restrict J).prod (volume.restrict Ω))
    (hf : f =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun q =>
      ∑ j, A j q * Y j 0 0 (fun i => Fin.elim0 i) q) :
    ∃ C : ℕ → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)),
      C 0 0 (fun i => Fin.elim0 i) = f ∧
      (∀ k ≤ K, ∀ m < N, ∀ β i, ∀ᵐ t ∂μ.restrict J, DeGiorgi.HasWeakPartialDeriv i
        (fun z => C k (m + 1) (Fin.cons i β) (t, z)) (fun z => C k m β (t, z)) Ω) ∧
      ∀ k < K, ∀ φ : Z × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ interior J ×ˢ Ω →
        (∫ q, C k 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (v, 0)
          ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ q, C (k + 1) 0 (fun i => Fin.elim0 i) q * φ q
            ∂(μ.restrict J).prod (volume.restrict Ω) := by
  induction K generalizing ι f with
  | zero =>
    obtain ⟨R, hR, hRw⟩ := exists_lp_weak_partial_tree_of_finite_sum_of_contDiffOn
      hJ hW hΩ hΩc hΩW hp N f A (fun j => (hA j).mono (prod_mono hJV Subset.rfl))
      (fun j m β q => Y j 0 m β q) (fun j m _ β => Lp.memLp (Y j 0 m β))
      (fun j m hm β i => hY j 0 le_rfl m hm β i) hf
    exact ⟨fun _ => R, hR, fun _ _ => hRw, fun k hk => by omega⟩
  | succ K ih =>
    let e : Fin 0 → Fin d := fun i => Fin.elim0 i
    obtain ⟨R, hR, hRw⟩ := exists_lp_weak_partial_tree_of_finite_sum_of_contDiffOn
      hJ hW hΩ hΩc hΩW hp N f A (fun j => (hA j).mono (prod_mono hJV Subset.rfl))
      (fun j m β q => Y j 0 m β q) (fun j m _ β => Lp.memLp (Y j 0 m β))
      (fun j m hm β i => hY j 0 (by omega) m hm β i) hf
    obtain ⟨D, hD, _, hDtime⟩ := exists_lp_weak_deriv_partial_tree_of_finite_sum
      hJ hV hJV hW hΩ hΩc hΩW hp N v f A hA (fun j => Y j 0) (fun j => Y j 1)
      (fun j m hm β i => hY j 0 (by omega) m hm β i)
      (fun j m hm β i => hY j 1 (by omega) m hm β i) (fun j => htime j 0 (by omega)) hf
    let DA := fun j q => fderiv ℝ (A j) q (v, 0)
    let B : ι ⊕ ι → Z × E → ℝ := Sum.elim A DA
    let X : ι ⊕ ι → ℕ → ∀ m : ℕ, (Fin m → Fin d) →
        Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω)) :=
      Sum.elim (fun j k => Y j (k + 1)) (fun j k => Y j k)
    have hB (j : ι ⊕ ι) : ContDiffOn ℝ (⊤ : ℕ∞) (B j) (V ×ˢ W) := by
      cases j with
      | inl j => exact hA j
      | inr j =>
        exact ((hA j).fderiv_of_isOpen (hV.prod hW) (by simp)).clm_apply contDiffOn_const
    have hX (j : ι ⊕ ι) (k) (hk : k ≤ K) (m) (hm : m < N) (β i) : ∀ᵐ t ∂μ.restrict J,
        DeGiorgi.HasWeakPartialDeriv i
          (fun z => X j k (m + 1) (Fin.cons i β) (t, z)) (fun z => X j k m β (t, z)) Ω := by
      cases j with
      | inl j => exact hY j (k + 1) (by omega) m hm β i
      | inr j => exact hY j k (by omega) m hm β i
    have hXtime (j : ι ⊕ ι) (k) (hk : k < K) (φ : Z × E → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
        (hφs : tsupport φ ⊆ interior J ×ˢ Ω) :
        (∫ q, X j k 0 e q * fderiv ℝ φ q (v, 0) ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ q, X j (k + 1) 0 e q * φ q ∂(μ.restrict J).prod (volume.restrict Ω) := by
      cases j with
      | inl j => exact htime j (k + 1) (by omega) φ hφ hφc hφs
      | inr j => exact htime j k (by omega) φ hφ hφc hφs
    have hDsum : D 0 e =ᵐ[(μ.restrict J).prod (volume.restrict Ω)] fun q =>
        ∑ j : ι ⊕ ι, B j q * X j 0 0 e q := by
      filter_upwards [hD] with q hq
      simpa only [B, X, DA, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Finset.sum_add_distrib] using hq
    obtain ⟨T, hT, hTw, hTtime⟩ := ih (D 0 e) B hB X hX hXtime hDsum
    let C : ℕ → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p ((μ.restrict J).prod (volume.restrict Ω))
      | 0 => R
      | k + 1 => T k
    refine ⟨C, hR, ?_, ?_⟩
    · intro k hk m hm β i
      cases k with
      | zero => exact hRw m hm β i
      | succ k => exact hTw k (by omega) m hm β i
    · intro k hk φ hφ hφc hφs
      cases k with
      | zero =>
        change (∫ q, R 0 e q * fderiv ℝ φ q (v, 0) ∂(μ.restrict J).prod (volume.restrict Ω)) =
          -∫ q, T 0 0 e q * φ q ∂(μ.restrict J).prod (volume.restrict Ω)
        rw [hR, hT]
        exact hDtime φ hφ hφc hφs
      | succ k => exact hTtime k (by omega) φ hφ hφc hφs

end DifferentialGeometry.Analysis.Sobolev.Euclidean

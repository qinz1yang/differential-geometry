/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Basic
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.FormsDuality
public import DifferentialGeometry.Analysis.GeometricMeasure.Currents.Mass
public import DifferentialGeometry.Analysis.GeometricMeasure.AreaFormula.CoareaPieces

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

open Currents
open CurrentOn
open AreaFormula Rectifiable

noncomputable section

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

theorem exists_compactlyContainedOpen_exhaustion :
    ∀ (P : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∃ W : ℕ → Set (EuclideanSpace ℝ (Fin P)),
      (∀ i, IsCompactlyContainedOpen (W i) U) ∧
      ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ U → ∃ i, K ⊆ W i := by
  intro P U hU
  have hd : Continuous fun x : EuclideanSpace ℝ (Fin P) => infEDist x Uᶜ := continuous_infEDist
  have hpos : ∀ x ∈ U, 0 < infEDist x Uᶜ := fun x hx => by
    rw [infEDist_pos_iff_notMem_closure, hU.isClosed_compl.closure_eq, notMem_compl_iff]
    exact hx
  refine ⟨fun i => {x | ‖x‖ < i} ∩ {x | ((i : ℝ≥0∞) + 1)⁻¹ < infEDist x Uᶜ}, fun i => ?_,
    fun K hK hKU => ?_⟩
  · have hcl : closure ({x : EuclideanSpace ℝ (Fin P) | ‖x‖ < i} ∩ {x | ((i : ℝ≥0∞) + 1)⁻¹ < infEDist x Uᶜ}) ⊆
        closedBall 0 i ∩ {x | ((i : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Uᶜ} :=
      closure_minimal (fun x hx => ⟨mem_closedBall_zero_iff.2 hx.1.le,
        show ((i : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Uᶜ from hx.2.le⟩)
        (isClosed_closedBall.inter (isClosed_le continuous_const hd))
    refine ⟨(isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const hd),
      (isCompact_closedBall 0 _).of_isClosed_subset isClosed_closure (hcl.trans inter_subset_left),
      fun x hx => ?_⟩
    by_contra hxU
    have h : ((i : ℝ≥0∞) + 1)⁻¹ ≤ infEDist x Uᶜ := (hcl hx).2
    rw [infEDist_zero_of_mem hxU, nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top i, ENNReal.one_ne_top⟩ h
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, empty_subset _⟩
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
    obtain ⟨i₁, hi₁⟩ := exists_nat_gt R
    obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMinOn hne hd.continuousOn
    obtain ⟨i₂, hi₂⟩ := ENNReal.exists_inv_nat_lt (hpos x₀ (hKU hx₀K)).ne'
    refine ⟨max i₁ i₂, fun x hx => ⟨?_, ?_⟩⟩
    · change ‖x‖ < ((max i₁ i₂ : ℕ) : ℝ)
      calc ‖x‖ ≤ R := hR x hx
        _ < i₁ := hi₁
        _ ≤ (max i₁ i₂ : ℕ) := Nat.cast_le.2 (le_max_left _ _)
    · change (((max i₁ i₂ : ℕ) : ℝ≥0∞) + 1)⁻¹ < infEDist x Uᶜ
      calc (((max i₁ i₂ : ℕ) : ℝ≥0∞) + 1)⁻¹ ≤ (i₂ : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.2 (by exact_mod_cast (le_max_right i₁ i₂).trans (Nat.le_succ _))
        _ < infEDist x₀ Uᶜ := hi₂
        _ ≤ infEDist x Uᶜ := isMinOn_iff.1 hx₀ x hx

theorem abs_apply_le_of_massOn_le :
    ∀ (P n : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))) (T : CurrentOn U n) (ω : TestFormOn U n) (B C : ℝ),
      0 ≤ B → T.massOn W ≤ ENNReal.ofReal B → tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W →
      (∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ C) →
      |T ω| ≤ B * C := by
  intro P n U W T ω B C hB hM hW hC
  have hsmul : ∀ (t : ℝ) (α : Covector (EuclideanSpace ℝ (Fin P)) n),
      euclideanCovectorNorm (t • α) = |t| * euclideanCovectorNorm α := by
    intro t α
    unfold euclideanCovectorNorm
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    split_ifs
    · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_pow]
    · simp
  have hC0 : 0 ≤ C := (euclideanCovectorNorm_nonneg _).trans (hC 0)
  have key : ∀ c, C < c → |T ω| ≤ B * c := by
    intro c hc
    have hc0 : 0 < c := hC0.trans_lt hc
    have hbound : ∀ s : ℝ, |s| = c⁻¹ → s * T ω ≤ B := by
      intro s hs
      have hadm : s • ω ∈ massAdmissibleOn U n W := by
        refine ⟨(tsupport_smul_subset_right (fun _ => s) _).trans hW, fun x => ?_⟩
        change euclideanCovectorNorm (s • (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ 1
        rw [hsmul, hs, inv_mul_le_iff₀ hc0, mul_one]
        exact (hC x).trans hc.le
      have hle := (T.le_massOn hadm).trans hM
      rw [ENNReal.ofReal_le_ofReal_iff hB] at hle
      have hlin : T (s • ω) = s * T ω := by
        rw [map_smul, smul_eq_mul]
      rwa [hlin] at hle
    have h1 := hbound c⁻¹ (abs_of_pos (inv_pos.mpr hc0))
    have h2 := hbound (-c⁻¹) (by rw [abs_neg, abs_of_pos (inv_pos.mpr hc0)])
    have e1 : c * (c⁻¹ * T ω) = T ω := by field_simp
    have e2 : c * (-c⁻¹ * T ω) = -T ω := by field_simp
    rw [abs_le]
    constructor
    · have := mul_le_mul_of_nonneg_left h2 hc0.le
      rw [e2] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h1 hc0.le
      rw [e1] at this
      linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB1 : 0 < B + 1 := by linarith
  have hδ : 0 < ε / (B + 1) := div_pos hε hB1
  have hBδ : B * (ε / (B + 1)) ≤ ε := by
    calc B * (ε / (B + 1)) ≤ (B + 1) * (ε / (B + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by field_simp
  have := key (C + ε / (B + 1)) (by linarith)
  calc |T ω| ≤ B * (C + ε / (B + 1)) := this
    _ = B * C + B * (ε / (B + 1)) := by ring
    _ ≤ B * C + ε := by linarith

theorem covector_eq_sum_euclideanCovectorCoordinate_smul_wedge :
    ∀ (P n : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) n), α = ∑ β : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate α β • wedgeCovectors n (fun j => EuclideanSpace.proj (β j)) := by
  intro P n α
  classical
  set e : (Fin n → Fin P) → Fin n → EuclideanSpace ℝ (Fin P) := fun v j => EuclideanSpace.single (v j) 1
  set R : Covector (EuclideanSpace ℝ (Fin P)) n := ∑ β : IncreasingMultiIndex n P,
    euclideanCovectorCoordinate α β • wedgeCovectors n (fun j => EuclideanSpace.proj (β j)) with hR
  have hK : ∀ β γ : IncreasingMultiIndex n P,
      wedgeCovectors n (fun j => EuclideanSpace.proj (β j)) (e γ) = if β = γ then 1 else 0 := by
    intro β γ
    rw [wedgeCovectors_apply_det]
    split_ifs with hβγ
    · subst hβγ
      convert Matrix.det_one (n := Fin n) (R := ℝ)
      ext i j
      simp [e, Matrix.one_apply, PiLp.single_apply, β.injective.eq_iff]
    · obtain ⟨i, hi⟩ : ∃ i, ∀ j, β i ≠ γ j := by
        by_contra! h
        apply hβγ
        rw [← OrderEmbedding.range_inj_of_wellFoundedLT]
        have hsub : Set.range β ⊆ Set.range γ := by
          rintro _ ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := h i
          exact ⟨j, hj.symm⟩
        refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.finite_range γ)
        rw [Set.ncard_range_of_injective γ.injective, Set.ncard_range_of_injective β.injective]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [e, PiLp.single_apply, hi j]
  have h1 : ∀ γ : IncreasingMultiIndex n P, R (e γ) = α (e γ) := by
    intro γ
    rw [hR, ContinuousAlternatingMap.sum_apply]
    simp only [ContinuousAlternatingMap.smul_apply, hK, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h2 : ∀ v : Fin n → Fin P, Function.Injective v → R (e v) = α (e v) := by
    intro v hv
    have hsm : StrictMono (v ∘ Tuple.sort v) :=
      (Tuple.monotone_sort v).strictMono_of_injective (hv.comp (Tuple.sort v).injective)
    have hγ := h1 (OrderEmbedding.ofStrictMono _ hsm)
    have heq : e (OrderEmbedding.ofStrictMono _ hsm) = e v ∘ Tuple.sort v := rfl
    rw [heq, ← ContinuousAlternatingMap.coe_toAlternatingMap R,
      ← ContinuousAlternatingMap.coe_toAlternatingMap α, AlternatingMap.map_perm,
      AlternatingMap.map_perm] at hγ
    exact smul_left_cancel _ hγ
  symm
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating (EuclideanSpace.basisFun (Fin P) ℝ).toBasis fun v hv => ?_
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousAlternatingMap.coe_toAlternatingMap]
  exact h2 v hv

theorem abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm :
    ∀ (P n : ℕ) (α : Covector (EuclideanSpace ℝ (Fin P)) n) (β : IncreasingMultiIndex n P),
      |euclideanCovectorCoordinate α β| ≤ euclideanCovectorNorm α := by
  intro P n α β
  rw [euclideanCovectorNorm, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun I _ => ?_) (Finset.mem_univ ⇑β))
  · simp only [euclideanCovectorCoordinate, β.strictMono, ↓reduceIte,
      EuclideanSpace.basisFun_apply]
  · exact ite_nonneg (sq_nonneg _) le_rfl

private theorem exists_countable_dense_testFormOn : ∀ (P n : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))), IsCompact (closure W) → ∃ E : Set (TestFormOn U n), E.Countable ∧ (∀ η ∈ E, tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W) ∧ ∀ ω : TestFormOn U n, tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W → ∀ ε : ℝ, 0 < ε → ∃ η ∈ E, ∀ x, euclideanCovectorNorm ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ ε := by
  intro P n U W hW
  classical
  let c : Covector (EuclideanSpace ℝ (Fin P)) n → (Fin n → Fin P) → ℝ :=
    fun α I => α (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
  have hc_cont : Continuous c := continuous_pi fun I => by fun_prop
  have hc_sub : ∀ α γ, c (α - γ) = c α - c γ := fun α γ => by funext I; simp [c]
  have hc_zero : c 0 = 0 := by funext I; simp [c]
  set N : ℝ := Real.sqrt (Fintype.card (Fin n → Fin P)) with hN_def
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hcmp : ∀ α, euclideanCovectorNorm α ≤ N * ‖c α‖ := by
    intro α
    unfold euclideanCovectorNorm
    rw [hN_def, ← Real.sqrt_sq (norm_nonneg (c α)), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ I : Fin n → Fin P,
          (if StrictMono I then (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 else 0)
        ≤ ∑ _I : Fin n → Fin P, ‖c α‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro I _
          split_ifs
          · have h : |c α I| ≤ ‖c α‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (c α) I
            calc (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 = |c α I| ^ 2 :=
                  (sq_abs _).symm
              _ ≤ ‖c α‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          · positivity
      _ = (Fintype.card (Fin n → Fin P) : ℝ) * ‖c α‖ ^ 2 := by simp
  let D : Set (TestFormOn U n) := {ω | tsupport (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W}
  have hzero : ∀ ω ∈ D, ∀ x ∉ closure W, (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = 0 :=
    fun ω hω x hx => image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hω h))
  have hnet : ∀ j : ℕ, ∃ t : Finset (EuclideanSpace ℝ (Fin P)),
      closure W ⊆ ⋃ y ∈ t, Metric.ball y (1 / ((j : ℝ) + 1)) := by
    intro j
    obtain ⟨t, -, ht, hcov⟩ := hW.finite_cover_balls (e := 1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨ht.toFinset, by simpa using hcov⟩
  choose net hnet using hnet
  have key : ∀ m j : ℕ, ∃ E' : Set (TestFormOn U n), E'.Countable ∧ E' ⊆ D ∧
      ∀ ω ∈ D, (∀ x y, dist x y < 1 / ((j : ℝ) + 1) →
          dist (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)) (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y))
            < 1 / ((m : ℝ) + 1)) →
        ∃ η ∈ E', ∀ x, ‖c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
          - c ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ ≤ 3 / ((m : ℝ) + 1) := by
    intro m j
    set r : ℝ := 1 / ((m : ℝ) + 1) with hr_def
    have hr : 0 < r := by positivity
    let Dj : Set (TestFormOn U n) := {ω | ω ∈ D ∧ ∀ x y, dist x y < 1 / ((j : ℝ) + 1) →
      dist (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x))
        (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y)) < r}
    let g : TestFormOn U n → (net j → (Fin n → Fin P) → ℝ) :=
      fun ω y => c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y)
    obtain ⟨S, hSA, hSc, hAS⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (g '' Dj)).exists_countable_dense_subset
    have hpre : ∀ s : S, ∃ ω ∈ Dj, g ω = s := fun s => hSA s.2
    choose pick hpickD hpickg using hpre
    have : Countable S := hSc.to_subtype
    refine ⟨Set.range pick, Set.countable_range pick, ?_, ?_⟩
    · rintro _ ⟨s, rfl⟩
      exact (hpickD s).1
    · intro ω hωD hωmod
      obtain ⟨s, hsS, hdist⟩ :=
        Metric.mem_closure_iff.mp (hAS ⟨ω, ⟨hωD, hωmod⟩, rfl⟩) r hr
      set η := pick ⟨s, hsS⟩ with hη_def
      have hηD : η ∈ Dj := hpickD ⟨s, hsS⟩
      have hgη : g η = s := hpickg ⟨s, hsS⟩
      refine ⟨η, ⟨⟨s, hsS⟩, rfl⟩, fun x => ?_⟩
      by_cases hx : x ∈ closure W
      · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hnet j hx)
        have h1 := hωmod x y (Metric.mem_ball.mp hxy)
        rw [← hgη] at hdist
        have h2 : dist (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y))
            (c ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y)) < r :=
          (dist_le_pi_dist (g ω) (g η) ⟨y, hy⟩).trans_lt hdist
        have h3 := hηD.2 y x (by rwa [dist_comm])
        have h4 := dist_triangle4 (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x))
          (c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y)) (c ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) y))
          (c ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x))
        rw [← dist_eq_norm, show 3 / ((m : ℝ) + 1) = r + r + r by rw [hr_def]; ring]
        linarith
      · rw [hzero ω hωD x hx, hzero η hηD.1 x hx, sub_self, norm_zero]
        positivity
  choose E' hE'c hE'D hE' using key
  refine ⟨⋃ m, ⋃ j, E' m j,
    Set.countable_iUnion fun m => Set.countable_iUnion fun j => hE'c m j, ?_, ?_⟩
  · intro η hη
    obtain ⟨m, j, hη⟩ := Set.mem_iUnion₂.mp hη
    exact hE'D m j hη
  · intro ω hω ε hε
    obtain ⟨m, hm⟩ : ∃ m : ℕ, N * (3 / ((m : ℝ) + 1)) ≤ ε := by
      obtain ⟨m, hm⟩ := exists_nat_gt (3 * N / ε)
      refine ⟨m, ?_⟩
      rw [div_lt_iff₀ hε] at hm
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    have huc : UniformContinuous (c ∘ (ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n)) :=
      (ω.property.1.2.comp_left hc_zero).uniformContinuous_of_continuous
        (hc_cont.comp ω.property.1.1.continuous)
    obtain ⟨δ, hδ, hδ'⟩ :=
      Metric.uniformContinuous_iff.mp huc (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    obtain ⟨η, hηE, hη⟩ := hE' m j ω hω fun x y hxy => hδ' (hxy.trans hj)
    refine ⟨η, Set.mem_iUnion.2 ⟨m, Set.mem_iUnion.2 ⟨j, hηE⟩⟩, fun x => ?_⟩
    calc euclideanCovectorNorm
          ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
        ≤ N * ‖c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x
            - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ := hcmp _
      _ = N * ‖c ((ω : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)
            - c ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)‖ := by rw [hc_sub]
      _ ≤ N * (3 / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left (hη x) hN
      _ ≤ ε := hm

theorem exists_testFormOn_covectorEuclideanNorm_sub_le : ∀ (P n : ℕ) (U V : Set (EuclideanSpace ℝ (Fin P))) (ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n), IsOpen V → V ⊆ U → Continuous ω → HasCompactSupport ω → tsupport ω ⊆ V → ∀ ε : ℝ, 0 < ε → ∃ η : TestFormOn U n, tsupport (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ V ∧ ∀ x, euclideanCovectorNorm (ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ ε := by
  intro P n U V ω hV hVU hω hωc hωV ε hε
  set N : ℝ := Real.sqrt (Fintype.card (Fin n → Fin P)) with hN_def
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hcmp : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, euclideanCovectorNorm α ≤ N * ‖α‖ := by
    intro α
    unfold euclideanCovectorNorm
    rw [hN_def, ← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ I : Fin n → Fin P,
          (if StrictMono I then (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 else 0)
        ≤ ∑ _I : Fin n → Fin P, ‖α‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro I _
          split_ifs
          · have h := α.le_opNorm fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)
            simp only [EuclideanSpace.basisFun_apply, PiLp.norm_single, norm_one,
              Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
            exact sq_le_sq.mpr (by simpa [abs_of_nonneg (norm_nonneg α)] using h)
          · positivity
      _ = (Fintype.card (Fin n → Fin P) : ℝ) * ‖α‖ ^ 2 := by simp
  have hN1 : 0 < N + 1 := by linarith
  set ε' : ℝ := ε / (N + 1) with hε'_def
  have hε' : 0 < ε' := div_pos hε hN1
  obtain ⟨V', hV'o, hKV', hV'V, hV'c⟩ :=
    exists_open_between_and_isCompact_closure hωc.isCompact hV hωV
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV'o (isClosed_tsupport ω) hKV'
  obtain ⟨δ, hδ, hωδ⟩ :=
    Metric.uniformContinuous_iff.mp (hωc.uniformContinuous_of_continuous hω) ε' hε'
  obtain ⟨φ, hφs, hφc, hφd, hφr, hφ0⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (ball_mem_nhds (0 : EuclideanSpace ℝ (Fin P)) hδ)
  have hφnn : ∀ y, 0 ≤ φ y := fun y => (hφr (mem_range_self y)).1
  have hφint : 0 < ∫ y, φ y :=
    hφd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hφc (fun y => hφnn y)
      (hφ0.symm ▸ one_ne_zero : φ 0 ≠ 0)
  set ψ : EuclideanSpace ℝ (Fin P) → ℝ := fun y => (∫ z, φ z)⁻¹ * φ y with hψ_def
  have hψd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := contDiff_const.mul hφd
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψnn : ∀ y, 0 ≤ ψ y := fun y => mul_nonneg (inv_nonneg.mpr hφint.le) (hφnn y)
  have hψs : Function.support ψ ⊆ ball 0 δ :=
    (Function.support_mul_subset_right _ _).trans ((subset_tsupport φ).trans hφs)
  have hψ1 : ∫ y, ψ y = 1 := by
    rw [hψ_def, integral_const_mul, inv_mul_cancel₀ hφint.ne']
  obtain ⟨g, hg, hgd⟩ : ∃ g : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ ∀ x, dist (g x) (ω x) ≤ ε' :=
    ⟨convolution ψ ω (ContinuousLinearMap.lsmul ℝ ℝ) volume,
      hψc.contDiff_convolution_left _ hψd hω.locallyIntegrable,
      fun x => dist_convolution_le hε'.le hψs hψnn hψ1 hω.aestronglyMeasurable
        fun y hy => (hωδ (mem_ball.mp hy)).le⟩
  have hη_supp : tsupport (fun x => χ x • g x) ⊆ closure V' := by
    refine (tsupport_smul_subset_left χ g).trans ?_
    rw [tsupport, hχs]
  have hη_cpt : HasCompactSupport (fun x => χ x • g x) :=
    hV'c.of_isClosed_subset (isClosed_tsupport _) hη_supp
  refine ⟨⟨fun x => χ x • g x, ⟨⟨hχ.smul hg, hη_cpt⟩, hη_supp.trans (hV'V.trans hVU)⟩⟩,
    hη_supp.trans hV'V, fun x => ?_⟩
  have hle : ‖ω x - χ x • g x‖ ≤ ε' := by
    by_cases hx : x ∈ tsupport ω
    · rw [(hχ1 x).1 hx, one_smul, ← dist_eq_norm, dist_comm]
      exact hgd x
    · have h0 : ω x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hχx := hχr (mem_range_self x)
      have hgx : ‖g x‖ ≤ ε' := by simpa [h0, dist_eq_norm] using hgd x
      rw [h0, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hχx.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχx.2).trans hgx
  calc euclideanCovectorNorm (ω x - χ x • g x) ≤ N * ‖ω x - χ x • g x‖ := hcmp _
    _ ≤ N * ε' := mul_le_mul_of_nonneg_left hle hN
    _ ≤ ε := by
      rw [hε'_def, mul_div_assoc', div_le_iff₀ hN1]
      nlinarith
open scoped CompactlySupported in
theorem isMeasureRepresentation_integrableOn_coord :
    ∀ (P n : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))), IsOpen W → W ⊆ U → ∀ (T : CurrentOn U n)
      (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsMeasureRepresentation T μ v →
      ∀ K : Set (EuclideanSpace ℝ (Fin P)), IsCompact K → K ⊆ W → ∀ β : IncreasingMultiIndex n P,
        IntegrableOn (fun x => euclideanNVectorCoordinate (v x) β) K μ := by
  intro P n U W hW hWU T μ v hrep K hK hKW β
  obtain ⟨V, hVo, hKV, hVW, hVc⟩ := exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨χ, hχs, -, hχV, hχK⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  let c : Covector (EuclideanSpace ℝ (Fin P)) n := wedgeCovectors n (fun j => EuclideanSpace.proj (β j))
  let ψ : EuclideanForm (EuclideanSpace ℝ (Fin P)) n := fun x => χ x • c
  have hψV : tsupport ψ ⊆ closure V := by
    simpa [tsupport, hχV] using tsupport_smul_subset_left χ (fun _ => c)
  have hψ : ψ ∈ TestFormOn U n :=
    ⟨⟨hχs.smul contDiff_const, hVc.of_isClosed_subset (isClosed_tsupport _) hψV⟩,
      hψV.trans (hVW.trans hWU)⟩
  refine (hrep ⟨ψ, hψ⟩).1.integrableOn.congr_fun (fun x hx => ?_) hK.isClosed.measurableSet
  simp [ψ, c, (hχK x).1 hx, euclideanNVectorCoordinate]

private theorem integral_coord_pairing_le : ∀ (P n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (K : Set (EuclideanSpace ℝ (Fin P))), MeasurableSet K → (∀ β : IncreasingMultiIndex n P, IntegrableOn (fun x => euclideanNVectorCoordinate (v x) β) K μ) → ∀ (θ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n) (D : ℝ), Continuous θ → (∀ x, x ∉ K → θ x = 0) → (∀ x, euclideanCovectorNorm (θ x) ≤ D) → Integrable (fun x => ∑ β : IncreasingMultiIndex n P, euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β) μ ∧ |∫ x, ∑ β : IncreasingMultiIndex n P, euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β ∂μ| ≤ D * ∑ β : IncreasingMultiIndex n P, ∫ x in K, |euclideanNVectorCoordinate (v x) β| ∂μ := by
  intro P n μ v K _hK hv θ D hθ hθK hθD
  have hcD : ∀ (β : IncreasingMultiIndex n P) (x : EuclideanSpace ℝ (Fin P)),
      |euclideanCovectorCoordinate (θ x) β| ≤ D := fun β x =>
    (abs_euclideanCovectorCoordinate_le_covectorEuclideanNorm P n (θ x) β).trans (hθD x)
  have hcc : ∀ β : IncreasingMultiIndex n P,
      Continuous fun x => euclideanCovectorCoordinate (θ x) β := fun β =>
    hθ.eval_const _
  have hfK : IntegrableOn (fun x => ∑ β : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β) K μ :=
    integrable_finsetSum _ fun β _ => Integrable.bdd_mul (hv β) (hcc β).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hcD β x))
  have hf0 : ∀ x, x ∉ K → ∑ β : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β = 0 := by
    intro x hx
    simp [euclideanCovectorCoordinate, hθK x hx]
  refine ⟨(integrableOn_iff_integrable_of_support_subset
    (Function.support_subset_iff'.2 hf0)).1 hfK, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0]
  have hg : ∀ β ∈ (Finset.univ : Finset (IncreasingMultiIndex n P)),
      IntegrableOn (fun x => D * |euclideanNVectorCoordinate (v x) β|) K μ := fun β _ =>
    (hv β).abs.const_mul D
  calc |∫ x in K, ∑ β : IncreasingMultiIndex n P,
          euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β ∂μ|
      ≤ ∫ x in K, |∑ β : IncreasingMultiIndex n P,
          euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in K, ∑ β : IncreasingMultiIndex n P, D * |euclideanNVectorCoordinate (v x) β| ∂μ :=
        integral_mono hfK.abs (integrable_finsetSum _ hg) fun x =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hcD β x) (abs_nonneg _))
    _ = ∑ β : IncreasingMultiIndex n P, D * ∫ x in K, |euclideanNVectorCoordinate (v x) β| ∂μ := by
        rw [integral_finsetSum _ hg]
        simp only [integral_const_mul]
    _ = D * ∑ β : IncreasingMultiIndex n P, ∫ x in K, |euclideanNVectorCoordinate (v x) β| ∂μ :=
        (Finset.mul_sum _ _ _).symm

theorem euclideanCovectorNorm_add_le :
    ∀ (P n : ℕ) (α γ : Covector (EuclideanSpace ℝ (Fin P)) n),
      euclideanCovectorNorm (α + γ) ≤ euclideanCovectorNorm α + euclideanCovectorNorm γ := by
  intro P n α γ
  let c : Covector (EuclideanSpace ℝ (Fin P)) n → EuclideanSpace ℝ (Fin n → Fin P) := fun a =>
    WithLp.toLp 2 fun I =>
      if StrictMono I then a (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) else 0
  have hc : ∀ a, euclideanCovectorNorm a = ‖c a‖ := by
    intro a
    rw [EuclideanSpace.norm_eq, euclideanCovectorNorm]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c, Real.norm_eq_abs, sq_abs]
    split_ifs <;> simp
  have hadd : c (α + γ) = c α + c γ := by
    ext I
    simp only [c, PiLp.add_apply, ContinuousAlternatingMap.add_apply]
    split_ifs <;> simp
  rw [hc, hc, hc, hadd]
  exact norm_add_le _ _

theorem isMeasureRepresentation_abs_integral_le_of_massOn_le : ∀ (P n : ℕ) (U W : Set (EuclideanSpace ℝ (Fin P))), IsCompactlyContainedOpen W U → ∀ (T : CurrentOn U n) (μ : Measure (EuclideanSpace ℝ (Fin P))) (v : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsMeasureRepresentation T μ v → ∀ (B C : ℝ), 0 ≤ B → T.massOn W ≤ ENNReal.ofReal B → ∀ ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n, Continuous ω → tsupport ω ⊆ W → (∀ x, euclideanCovectorNorm (ω x) ≤ C) → Integrable (fun x => v x (ω x)) μ ∧ |∫ x, v x (ω x) ∂μ| ≤ B * C := by
  intro P n U W hWU T μ v hT B C hB hM ω hω hωW hωC
  obtain ⟨hWo, hWc, hWU'⟩ := hWU
  have hWU₀ : W ⊆ U := subset_closure.trans hWU'
  have hωc : HasCompactSupport ω :=
    hWc.of_isClosed_subset (isClosed_tsupport ω) (hωW.trans subset_closure)
  obtain ⟨V, hVo, hωV, hVW, hVc⟩ :=
    exists_open_between_and_isCompact_closure hωc.isCompact hWo hωW
  have hVU : V ⊆ U := subset_closure.trans (hVW.trans hWU₀)
  have hcoef : ∀ β : IncreasingMultiIndex n P,
      IntegrableOn (fun x => euclideanNVectorCoordinate (v x) β) (closure V) μ :=
    isMeasureRepresentation_integrableOn_coord P n U W hWo hWU₀ T μ v hT
      (closure V) hVc hVW
  set G : ℝ := ∑ β : IncreasingMultiIndex n P,
    ∫ x in closure V, |euclideanNVectorCoordinate (v x) β| ∂μ
  have hG : 0 ≤ G := Finset.sum_nonneg fun β _ => integral_nonneg fun x => abs_nonneg _
  have hexp : ∀ (x : EuclideanSpace ℝ (Fin P)) (α : Covector (EuclideanSpace ℝ (Fin P)) n), v x α = ∑ β : IncreasingMultiIndex n P,
      euclideanCovectorCoordinate α β * euclideanNVectorCoordinate (v x) β := by
    intro x α
    conv_lhs => rw [covector_eq_sum_euclideanCovectorCoordinate_smul_wedge P n α]
    simp only [map_sum, map_smul, smul_eq_mul, euclideanNVectorCoordinate]
  have hpair : ∀ (θ : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n) (D : ℝ), Continuous θ →
      (∀ x, x ∉ closure V → θ x = 0) → (∀ x, euclideanCovectorNorm (θ x) ≤ D) →
      Integrable (fun x => v x (θ x)) μ ∧ |∫ x, v x (θ x) ∂μ| ≤ D * G := by
    intro θ D hθ hθV hθD
    have hfun : (fun x => v x (θ x)) = fun x => ∑ β : IncreasingMultiIndex n P,
        euclideanCovectorCoordinate (θ x) β * euclideanNVectorCoordinate (v x) β :=
      funext fun x => hexp x (θ x)
    rw [hfun]
    exact integral_coord_pairing_le P n μ v (closure V)
      isClosed_closure.measurableSet hcoef θ D hθ hθV hθD
  have hωV' : ∀ x, x ∉ closure V → ω x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hωV h))
  refine ⟨(hpair ω C hω hωV' hωC).1, ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → |∫ x, v x (ω x) ∂μ| ≤ B * (C + ε) + ε * G := by
    intro ε hε
    obtain ⟨η, hηV, hηω⟩ :=
      exists_testFormOn_covectorEuclideanNorm_sub_le P n U V ω hVo hVU hω hωc hωV ε hε
    have hηC : ∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ C + ε := by
      intro x
      have h := euclideanCovectorNorm_add_le P n (ω x)
        (-(ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x))
      have heq : ω x + -(ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) =
          (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x := by abel
      rw [heq, euclideanCovectorNorm_neg] at h
      linarith [hωC x, hηω x]
    have hTη : |T η| ≤ B * (C + ε) :=
      abs_apply_le_of_massOn_le P n U W T η B (C + ε) hB hM
        (hηV.trans (subset_closure.trans hVW)) hηC
    have hηc : Continuous (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) := ContDiff.continuous η.property.1.1
    have hθV : ∀ x, x ∉ closure V → ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x = 0 := by
      intro x hx
      rw [hωV' x hx, image_eq_zero_of_notMem_tsupport fun h => hx (subset_closure (hηV h)),
        sub_zero]
    obtain ⟨hθi, hθb⟩ :
        Integrable (fun x => v x (ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x)) μ ∧
          |∫ x, v x (ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂μ| ≤ ε * G :=
      hpair (fun x => ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ε (hω.sub hηc) hθV hηω
    obtain ⟨hηi, hηT⟩ := hT η
    have hsplit : ∫ x, v x (ω x) ∂μ =
        T η + ∫ x, v x (ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂μ := by
      rw [hηT, ← integral_add hηi hθi]
      congr 1
      funext x
      rw [← map_add, add_sub_cancel]
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hTη hθb)
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  have hBG : 0 < B + G + 1 := by linarith
  have hε : 0 < ε₀ / (B + G + 1) := div_pos hε₀ hBG
  have hεε₀ : ε₀ / (B + G + 1) * (B + G + 1) = ε₀ := div_mul_cancel₀ ε₀ hBG.ne'
  have h := key _ hε
  nlinarith

theorem tendsto_integral_of_weaklyConvergesOn : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ (S : ℕ → CurrentOn U n) (S₀ : CurrentOn U n), (∀ W, IsCompactlyContainedOpen W U → (⨆ q, (S q).massOn W) < ∞) → WeaklyConvergesOn S S₀ → ∀ ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n, Continuous ω → HasCompactSupport ω → tsupport ω ⊆ U → ∀ (μ : ℕ → Measure (EuclideanSpace ℝ (Fin P))) (v : ℕ → EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n) (μ₀ : Measure (EuclideanSpace ℝ (Fin P))) (v₀ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), (∀ q, IsMeasureRepresentation (S q) (μ q) (v q)) → IsMeasureRepresentation S₀ μ₀ v₀ → Tendsto (fun q => ∫ x, v q x (ω x) ∂(μ q)) atTop (𝓝 (∫ x, v₀ x (ω x) ∂μ₀)) := by
  intro P n U hU S S₀ hmass hconv ω hω hωc hωU μ v μ₀ v₀ hrep hrep₀
  obtain ⟨W, hWo, hωW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hωc.isCompact hU hωU
  have hW : IsCompactlyContainedOpen W U := ⟨hWo, hWc, hWU⟩
  set B : ℝ := (⨆ q, (S q).massOn W).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hBeq : ENNReal.ofReal B = ⨆ q, (S q).massOn W := ENNReal.ofReal_toReal (hmass W hW).ne
  have hSB : ∀ q, (S q).massOn W ≤ ENNReal.ofReal B := fun q =>
    (le_iSup (fun q => (S q).massOn W) q).trans hBeq.ge
  have hS₀B : S₀.massOn W ≤ ENNReal.ofReal B :=
    calc S₀.massOn W ≤ liminf (fun q => (S q).massOn W) atTop := hconv.massOn_le_liminf W
      _ ≤ limsup (fun q => (S q).massOn W) atTop := liminf_le_limsup
      _ ≤ ⨆ q, (S q).massOn W := limsup_le_iSup
      _ = ENNReal.ofReal B := hBeq.symm
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * B + 2)
  have hB2 : 0 < 2 * B + 2 := by linarith
  have hδ : 0 < δ := div_pos hε hB2
  obtain ⟨η, hηW, hωη⟩ := exists_testFormOn_covectorEuclideanNorm_sub_le P n U W ω hWo
    (subset_closure.trans hWU) hω hωc hωW δ hδ
  have hω'c : Continuous fun x => ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x :=
    hω.sub (ContDiff.continuous η.2.1.1)
  have hω'W : tsupport (fun x => ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ⊆ W :=
    (tsupport_sub _ _).trans (union_subset hωW hηW)
  have hrem : ∀ (T : CurrentOn U n) (μ' : Measure (EuclideanSpace ℝ (Fin P)))
      (v' : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n), IsMeasureRepresentation T μ' v' →
      T.massOn W ≤ ENNReal.ofReal B → |∫ x, v' x (ω x) ∂μ' - T η| ≤ B * δ := by
    intro T μ' v' hT hTB
    obtain ⟨hint, hbd⟩ := isMeasureRepresentation_abs_integral_le_of_massOn_le P n U W hW T μ'
      v' hT B δ hB hTB _ hω'c hω'W hωη
    obtain ⟨hηint, hTη⟩ := hT η
    have hsplit : ∫ x, v' x (ω x) ∂μ' =
        T η + ∫ x, v' x (ω x - (η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ∂μ' := by
      rw [hTη, ← integral_add hηint hint]
      congr 1
      ext x
      rw [← map_add, add_sub_cancel]
    rwa [hsplit, add_sub_cancel_left]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv η) δ hδ
  refine ⟨N, fun q hq => ?_⟩
  have hq₁ := abs_le.mp (hrem (S q) (μ q) (v q) (hrep q) (hSB q))
  have hq₀ := abs_le.mp (hrem S₀ μ₀ v₀ hrep₀ hS₀B)
  have hqη := abs_lt.mp (Real.dist_eq _ _ ▸ hN q hq)
  have hδε : δ + B * δ + B * δ < ε := by
    have : δ * (2 * B + 2) = ε := div_mul_cancel₀ ε hB2.ne'
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hq₁.1, hq₁.2, hq₀.1, hq₀.2, hqη.1, hqη.2]

private theorem exists_subseq_weaklyConvergesOn_of_massOn_bdd : ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : ℕ → CurrentOn U n, (∀ W, IsCompactlyContainedOpen W U → (⨆ q, (T q).massOn W) < ∞) → ∃ (φ : ℕ → ℕ) (T₀ : CurrentOn U n), StrictMono φ ∧ WeaklyConvergesOn (fun q => T (φ q)) T₀ := by
  intro P n U hU T hT
  classical
  set N : ℝ := Real.sqrt (Fintype.card (Fin n → Fin P)) with hN_def
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hcmp : ∀ α : Covector (EuclideanSpace ℝ (Fin P)) n, euclideanCovectorNorm α ≤ N * ‖α‖ := by
    intro α
    unfold euclideanCovectorNorm
    rw [hN_def, ← Real.sqrt_sq (norm_nonneg α), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    calc ∑ I : Fin n → Fin P,
          (if StrictMono I then (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2 else 0)
        ≤ ∑ _I : Fin n → Fin P, ‖α‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro I _
          split_ifs
          · have h : |α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)| ≤ ‖α‖ := by
              have h1 := α.le_opNorm (fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i))
              have h2 : ∀ i, ‖EuclideanSpace.basisFun (Fin P) ℝ (I i)‖ = 1 := fun i =>
                (EuclideanSpace.basisFun (Fin P) ℝ).orthonormal.1 (I i)
              simpa [Real.norm_eq_abs, h2] using h1
            calc (α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)) ^ 2
                = |α fun i => EuclideanSpace.basisFun (Fin P) ℝ (I i)| ^ 2 := (sq_abs _).symm
              _ ≤ ‖α‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
          · positivity
      _ = (Fintype.card (Fin n → Fin P) : ℝ) * ‖α‖ ^ 2 := by simp
  obtain ⟨W, hW, hWK⟩ := exists_compactlyContainedOpen_exhaustion P U hU
  set B : ℕ → ℝ := fun i => (⨆ q, (T q).massOn (W i)).toReal with hB_def
  have hB0 : ∀ i, 0 ≤ B i := fun i => ENNReal.toReal_nonneg
  have hBm : ∀ i q, (T q).massOn (W i) ≤ ENNReal.ofReal (B i) := fun i q => by
    rw [hB_def, ENNReal.ofReal_toReal (hT (W i) (hW i)).ne]
    exact le_iSup (fun q => (T q).massOn (W i)) q
  choose E hEc hEsupp hEdense using fun i =>
    exists_countable_dense_testFormOn P n U (W i) (hW i).2.1
  have hCη : ∀ η : TestFormOn U n, ∃ C : ℝ,
      ∀ x, euclideanCovectorNorm ((η : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ C := by
    intro η
    obtain ⟨C', hC'⟩ := Continuous.bounded_above_of_compact_support
      η.property.1.1.continuous η.property.1.2
    exact ⟨N * C', fun x => (hcmp _).trans (mul_le_mul_of_nonneg_left (hC' x) hN)⟩
  choose C hC using hCη
  have hidx : ∀ η ∈ ⋃ i, E i, ∃ i, η ∈ E i := fun η h => mem_iUnion.1 h
  choose! idx hidx using hidx
  have hb : ∀ q, ∀ η ∈ ⋃ i, E i, |T q η| ≤ B (idx η) * C η := fun q η hη =>
    abs_apply_le_of_massOn_le P n U (W (idx η)) (T q) η (B (idx η)) (C η)
      (hB0 _) (hBm _ q) (hEsupp _ η (hidx η hη)) (hC η)
  obtain ⟨φ, hφ, hconvE⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η ∈ ⋃ i, E i,
      ∃ l : ℝ, Tendsto (fun q => T (φ q) η) atTop (𝓝 l) := by
    have := (countable_iUnion hEc).to_subtype
    have hK : IsCompact (Set.pi univ fun η : ↥(⋃ i, E i) =>
        Icc (-(B (idx η) * C η)) (B (idx η) * C η)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq
      (x := fun q (η : ↥(⋃ i, E i)) => T q η)
      (fun q => by
        simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
        intro η
        exact abs_le.1 (hb q η η.2))
    exact ⟨φ, hφ, fun η hη => ⟨a ⟨η, hη⟩, (tendsto_pi_nhds.1 hlim) ⟨η, hη⟩⟩⟩
  have hconv : ∀ ω : TestFormOn U n, ∃ l : ℝ, Tendsto (fun q => T (φ q) ω) atTop (𝓝 l) := by
    intro ω
    obtain ⟨i, hi⟩ := hWK _ ω.property.1.2 ω.property.2
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨η, hηE, hη⟩ := hEdense i ω hi (ε / (3 * (B i + 1))) (by have := hB0 i; positivity)
    obtain ⟨l, hl⟩ := hconvE η (mem_iUnion.2 ⟨i, hηE⟩)
    obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff'.1 hl.cauchySeq (ε / 3) (by positivity)
    have hdiff : ∀ q, |T q ω - T q η| ≤ ε / 3 := by
      intro q
      have hsupp : tsupport ((ω - η : TestFormOn U n) : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) ⊆ W i :=
        (tsupport_sub _ _).trans (union_subset hi (hEsupp i η hηE))
      have h := abs_apply_le_of_massOn_le P n U (W i) (T q) (ω - η) (B i)
        (ε / (3 * (B i + 1))) (hB0 i) (hBm i q) hsupp (fun x => by simpa using hη x)
      rw [(T q).toAlgebraicCurrent.map_sub ω η] at h
      refine h.trans ?_
      have hBi := hB0 i
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨N₀, fun m hm => ?_⟩
    have h1 := hdiff (φ m)
    have h2 := hdiff (φ N₀)
    have h3 := hN₀ m hm
    rw [Real.dist_eq] at h3 ⊢
    calc |T (φ m) ω - T (φ N₀) ω|
        ≤ |T (φ m) ω - T (φ m) η| + |T (φ m) η - T (φ N₀) η| + |T (φ N₀) η - T (φ N₀) ω| := by
          have := abs_sub_le (T (φ m) ω) (T (φ m) η) (T (φ N₀) ω)
          have := abs_sub_le (T (φ m) η) (T (φ N₀) η) (T (φ N₀) ω)
          linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [abs_sub_comm (T (φ N₀) η)]
          have : |T (φ m) η - T (φ N₀) η| < ε / 3 := h3
          linarith
      _ = ε := by ring
  choose L hL using hconv
  let Lin : AlgebraicCurrentOn U n :=
    { toFun := L
      map_add' := fun ω ω' => tendsto_nhds_unique (hL (ω + ω'))
        (by simpa only [map_add] using (hL ω).add (hL ω'))
      map_smul' := fun t ω => tendsto_nhds_unique (hL (t • ω))
        (by simpa only [map_smul, smul_eq_mul, RingHom.id_apply] using (hL ω).const_mul t) }
  refine ⟨φ, ⟨Lin, ?_⟩, hφ, fun ω => hL ω⟩
  intro ωs hωs
  obtain ⟨K, hK, hKU, hsupp, -, hunif⟩ := hωs
  obtain ⟨i, hi⟩ := hWK K hK hKU
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hBi := hB0 i
  set δ : ℝ := ε / (2 * (B i + 1) * (N + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hunif 0) δ hδ)
  refine ⟨J, fun j hj => ?_⟩
  have hpt : ∀ x, euclideanCovectorNorm ((ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x) ≤ N * δ := by
    intro x
    by_cases hx : x ∈ K
    · have h2 : ‖(ωs j : EuclideanForm (EuclideanSpace ℝ (Fin P)) n) x‖ < δ := by
        simpa [iteratedFDeriv_fun_zero, norm_iteratedFDeriv_zero] using hJ j hj x hx
      exact (hcmp _).trans (mul_le_mul_of_nonneg_left h2.le hN)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp j h), euclideanCovectorNorm_zero]
      positivity
  have hle : |L (ωs j)| ≤ B i * (N * δ) :=
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hL (ωs j))) fun q =>
      abs_apply_le_of_massOn_le P n U (W i) (T (φ q)) (ωs j) (B i) (N * δ) hBi
        (hBm i (φ q)) ((hsupp j).trans hi) hpt
  have hlt : B i * (N * δ) < ε := by
    have hfrac : B i * (N * δ) = ε * (B i * N) / (2 * (B i + 1) * (N + 1)) := by
      rw [hδ_def]; field_simp
    rw [hfrac, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hBi hN]
  change dist (L (ωs j)) 0 < ε
  rw [Real.dist_eq, sub_zero]
  exact hle.trans_lt hlt

theorem compactness_under_mass_bounds :
    ∀ (P n : ℕ) (U : Set (EuclideanSpace ℝ (Fin P))), IsOpen U → ∀ T : ℕ → CurrentOn U n,
      (∀ W, IsCompactlyContainedOpen W U → (⨆ q, (T q).massOn W) < ∞) →
      ∃ (φ : ℕ → ℕ) (T₀ : CurrentOn U n), StrictMono φ ∧
        WeaklyConvergesOn (fun q => T (φ q)) T₀ ∧
        ∀ ω : EuclideanSpace ℝ (Fin P) → Covector (EuclideanSpace ℝ (Fin P)) n,
          Continuous ω → HasCompactSupport ω → tsupport ω ⊆ U →
          ∀ (μ : ℕ → Measure (EuclideanSpace ℝ (Fin P)))
            (v : ℕ → EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n)
            (μ₀ : Measure (EuclideanSpace ℝ (Fin P)))
            (v₀ : EuclideanSpace ℝ (Fin P) → NVector (EuclideanSpace ℝ (Fin P)) n),
            (∀ q, IsMeasureRepresentation (T (φ q)) (μ q) (v q)) →
            IsMeasureRepresentation T₀ μ₀ v₀ →
            Tendsto (fun q => ∫ x, v q x (ω x) ∂(μ q)) atTop (𝓝 (∫ x, v₀ x (ω x) ∂μ₀)) := by
  intro P n U hU T hT
  obtain ⟨φ, T₀, hφ, hconv⟩ := exists_subseq_weaklyConvergesOn_of_massOn_bdd P n U hU T hT
  have hTφ : ∀ W, IsCompactlyContainedOpen W U → (⨆ q, (T (φ q)).massOn W) < ∞ :=
    fun W hW => (iSup_comp_le (fun q => (T q).massOn W) φ).trans_lt (hT W hW)
  exact ⟨φ, T₀, hφ, hconv,
    tendsto_integral_of_weaklyConvergesOn P n U hU (fun q => T (φ q)) T₀ hTφ hconv⟩

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents

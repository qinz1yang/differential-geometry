import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Recurrence

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open Bundle

open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

variable {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [IsManifold I 1 M]
    [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem contMDiffOn_finsetSum {ι : Type*} {u : Set M} (t : Finset ι)
    (f : ι → M → ℝ) (hf : ∀ i ∈ t, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => f i y) u) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ i ∈ t, f i y) u := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (contMDiffOn_const : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ => (0 : ℝ)) u)
  | insert a t ha ih =>
    rw [show (fun y => ∑ i ∈ insert a t, f i y) = fun y => f a y + ∑ i ∈ t, f i y from by
      funext y; rw [Finset.sum_insert ha]]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [DecidableEq Idx] in
private theorem component_l2_finset_sum_le {ι : Type*} {r : ℕ} (t : Finset ι)
    (f : ι → (Fin r → Idx) → ℝ) :
    compL2 (fun n : Fin r → Idx => ∑ i ∈ t, f i n) ≤ ∑ i ∈ t, compL2 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : compL2 (fun _ : Fin r → Idx => (0 : ℝ)) = 0 := by
      simp [compL2, compL2Sq]
    exact le_of_eq h0
  | insert b t hb ih =>
    have hrw : (fun n : Fin r → Idx => ∑ i ∈ insert b t, f i n) =
        fun n => f b n + ∑ i ∈ t, f i n := by
      funext n; rw [Finset.sum_insert hb]
    rw [hrw, Finset.sum_insert hb]
    exact le_trans (compL2_add_le _ _) (by linarith [ih])

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem iterCov_succ_le_of_connection_change_tower_lt_top
    {r : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrG chrH : M → Idx → Idx → Idx → ℝ)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrG : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (X : M → (Fin r → Idx) → ℝ)
    (hX : ∀ k : Fin r → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => X y k) u)
    (B : ℕ → ℝ) (hB : ∀ i : ℕ, 0 ≤ B i) (ε : ℝ) (hε : 0 ≤ ε)
    (k : ℕ)
    (hDbound : ∀ c : ℕ, c < k → ∀ z ∈ u,
      compL2 (iterCovCompU (I := I) frame chrH
        (christoffelDifferenceField chrG chrH) c z) ≤ B c * ε)
    {x : M} (hx : x ∈ u) :
    compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        (r : ℝ) * compL2 (iterCovCompU (I := I) frame chrH
          (christoffelDifferenceField chrG chrH) k x) * compL2 (X x) +
        ε * ((r : ℝ) * ∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH X j x) := by
  classical
  set D : M → Idx → Idx → Idx → ℝ := fun z d b p => chrG z d b p - chrH z d b p
  have hDsm : ∀ d b p : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => D y d b p) u :=
    fun d b p => (hchrG d b p).sub (hchrH d b p)
  have hsplit : (fun y => iterCovComp (I := I) frame chrG X 1 y) =
      fun z (n : Fin (r + 1) → Idx) =>
        iterCovComp (I := I) frame chrH X 1 z n -
          ∑ s : Fin r, christoffelCorrectionField D X s z n := by
    funext z n
    exact iter_cov_one_christoffel_change frame chrG chrH X z n
  have hHstep_sm : ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => iterCovComp (I := I) frame chrH X 1 y m) u :=
    fun m => iterCovComp_contMDiffOn hu frame chrH X hframe hchrH hX 1 m
  have hcorr_sm : ∀ s : Fin r, ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => christoffelCorrectionField D X s y m) u :=
    fun s m => cont_mdiff_on_christoffel_correction_field D hDsm X hX s m
  have hcorrSum_sm : ∀ m : Fin (r + 1) → Idx,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => ∑ s : Fin r, christoffelCorrectionField D X s y m) u :=
    fun m => contMDiffOn_finsetSum Finset.univ _ (fun s _ => hcorr_sm s m)
  have htri : compL2 (iterCovComp (I := I) frame chrH
      (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) ≤
      compL2 (iterCovComp (I := I) frame chrH
        (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
      ∑ s : Fin r, compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) := by
    have harr' : iterCovComp (I := I) frame chrH
        (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x =
        fun n => iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n +
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n := by
      funext n
      show iterCovComp (I := I) frame chrH
          (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x n =
        iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n +
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n
      have h : iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x n =
          iterCovComp (I := I) frame chrH
            (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x n -
          ∑ s : Fin r, iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x n := by
        rw [hsplit,
          iter_cov_comp_sub hu frame chrH
            (fun z m => iterCovComp (I := I) frame chrH X 1 z m)
            (fun z m => ∑ s : Fin r, christoffelCorrectionField D X s z m)
            hframe hchrH hHstep_sm hcorrSum_sm k x hx n,
          iter_cov_comp_finset_sum hu frame chrH hframe hchrH Finset.univ
            (fun s => christoffelCorrectionField D X s) (fun s _ m => hcorr_sm s m) k x hx n]
      linarith
    rw [harr']
    refine le_trans (compL2_add_le _ _) ?_
    have hsum := component_l2_finset_sum_le (Finset.univ : Finset (Fin r))
      (fun s => iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)
    linarith
  have hshift : compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) =
      compL2 (iterCovComp (I := I) frame chrH
        (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) :=
    compL2_iterCovComp_shift frame chrH X k x
  have hcorrBound : (∑ s : Fin r,
      compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)) ≤
      (r : ℝ) * compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
        compL2 (X x) +
      ε * ((r : ℝ) * ∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH X j x) := by
    cases r with
    | zero =>
      rw [show (∑ s : Fin 0,
          compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x)) = 0 from
        Finset.sum_of_isEmpty _]
      rw [Nat.cast_zero]
      norm_num
    | succ r' =>
      have htopEq : (k.choose k : ℝ) *
          compL2 (iterCovCompU (I := I) frame chrH
            (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) k x) *
          compL2 (iterCovComp (I := I) frame chrH X (k - k) x) =
          compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
            compL2 (X x) := by
        rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, one_mul]
        rfl
      have hslot : ∀ s : Fin (r' + 1),
          compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) ≤
            compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
              compL2 (X x) +
            ε * (∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
        intro s
        refine le_trans (component_l2_iter_cov_christoffel_correction_le hu frame chrH hframe hchrH D hDsm X hX
          s k hx) ?_
        rw [Finset.sum_range_succ, htopEq]
        have hblock : (∑ c ∈ Finset.range k, (k.choose c : ℝ) *
              compL2 (iterCovCompU (I := I) frame chrH
                (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
              compL2 (iterCovComp (I := I) frame chrH X (k - c) x)) ≤
            ε * (∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
              ∑ j ∈ Finset.range (k + 1),
                compL2 (iterCovComp (I := I) frame chrH X j x) := by
          have hterm : ∀ c ∈ Finset.range k,
              (k.choose c : ℝ) *
                compL2 (iterCovCompU (I := I) frame chrH
                  (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
                compL2 (iterCovComp (I := I) frame chrH X (k - c) x) ≤
              ε * ((k.choose c : ℝ) * B c) *
                ∑ j ∈ Finset.range (k + 1),
                  compL2 (iterCovComp (I := I) frame chrH X j x) := by
            intro c hc
            have hc' := Finset.mem_range.mp hc
            have hDc : compL2 (iterCovCompU (I := I) frame chrH
                (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) ≤ B c * ε :=
              hDbound c hc' x hx
            have hXc : compL2 (iterCovComp (I := I) frame chrH X (k - c) x) ≤
                ∑ j ∈ Finset.range (k + 1),
                  compL2 (iterCovComp (I := I) frame chrH X j x) :=
              Finset.single_le_sum
                (f := fun j => compL2 (iterCovComp (I := I) frame chrH X j x))
                (fun j _ => compL2_nonneg _) (Finset.mem_range.mpr (by omega))
            calc (k.choose c : ℝ) *
                  compL2 (iterCovCompU (I := I) frame chrH
                    (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
                  compL2 (iterCovComp (I := I) frame chrH X (k - c) x)
                ≤ (k.choose c : ℝ) * (B c * ε) *
                    compL2 (iterCovComp (I := I) frame chrH X (k - c) x) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hDc (Nat.cast_nonneg _)) (compL2_nonneg _)
              _ = ε * ((k.choose c : ℝ) * B c) *
                    compL2 (iterCovComp (I := I) frame chrH X (k - c) x) := by ring
              _ ≤ ε * ((k.choose c : ℝ) * B c) *
                    ∑ j ∈ Finset.range (k + 1),
                      compL2 (iterCovComp (I := I) frame chrH X j x) :=
                  mul_le_mul_of_nonneg_left hXc
                    (mul_nonneg hε (mul_nonneg (Nat.cast_nonneg _) (hB c)))
          calc (∑ c ∈ Finset.range k, (k.choose c : ℝ) *
                compL2 (iterCovCompU (I := I) frame chrH
                  (fun y (v : Fin (2 + 1) → Idx) => D y (v 0) (v 1) (v 2)) c x) *
                compL2 (iterCovComp (I := I) frame chrH X (k - c) x))
              ≤ ∑ c ∈ Finset.range k, ε * ((k.choose c : ℝ) * B c) *
                  ∑ j ∈ Finset.range (k + 1),
                    compL2 (iterCovComp (I := I) frame chrH X j x) :=
                Finset.sum_le_sum hterm
            _ = ε * (∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
                  ∑ j ∈ Finset.range (k + 1),
                    compL2 (iterCovComp (I := I) frame chrH X j x) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
        linarith [hblock]
      have hsumslot := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin (r' + 1)))) =>
        hslot s
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsumslot
      refine le_trans hsumslot (le_of_eq ?_)
      push_cast
      ring
  calc compL2 (iterCovComp (I := I) frame chrH X (k + 1) x)
      = compL2 (iterCovComp (I := I) frame chrH
          (fun z m => iterCovComp (I := I) frame chrH X 1 z m) k x) := hshift
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        ∑ s : Fin r, compL2 (iterCovComp (I := I) frame chrH (christoffelCorrectionField D X s) k x) :=
        htri
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        (r : ℝ) * compL2 (iterCovCompU (I := I) frame chrH (christoffelDifferenceField chrG chrH) k x) *
          compL2 (X x) +
        ε * ((r : ℝ) * ∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH X j x) := by
        linarith [hcorrBound]

omit [I.Boundaryless] [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M]
    [DecidableEq Idx] in
theorem iterCov_succ_le_of_connection_change_tower_le
    {r : ℕ} {u : Set M} (hu : IsOpen u)
    (frame : Idx → (x : M) → TangentSpace I x)
    (chrG chrH : M → Idx → Idx → Idx → ℝ)
    (hframe : ∀ d : Idx, ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (frame d y)) u)
    (hchrG : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrG y d i j) u)
    (hchrH : ∀ d i j : Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => chrH y d i j) u)
    (X : M → (Fin r → Idx) → ℝ)
    (hX : ∀ k : Fin r → Idx, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => X y k) u)
    (B : ℕ → ℝ) (hB : ∀ i : ℕ, 0 ≤ B i) (ε : ℝ) (hε : 0 ≤ ε)
    (k : ℕ)
    (hDbound : ∀ c : ℕ, c ≤ k → ∀ z ∈ u,
      compL2 (iterCovCompU (I := I) frame chrH
        (christoffelDifferenceField chrG chrH) c z) ≤ B c * ε)
    {x : M} (hx : x ∈ u) :
    compL2 (iterCovComp (I := I) frame chrH X (k + 1) x) ≤
      compL2 (iterCovComp (I := I) frame chrH
          (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
        ε * oneStepConst B k r *
          ∑ j ∈ Finset.range (k + 1),
            compL2 (iterCovComp (I := I) frame chrH X j x) := by
  have htop := iterCov_succ_le_of_connection_change_tower_lt_top hu frame chrG chrH hframe hchrG hchrH
    X hX B hB ε hε k (fun c hc z hz => hDbound c (le_of_lt hc) z hz) hx
  have hDk : compL2 (iterCovCompU (I := I) frame chrH
      (christoffelDifferenceField chrG chrH) k x) ≤ B k * ε :=
    hDbound k le_rfl x hx
  have hXle : compL2 (X x) ≤
      ∑ j ∈ Finset.range (k + 1),
        compL2 (iterCovComp (I := I) frame chrH X j x) := by
    have h0 : compL2 (iterCovComp (I := I) frame chrH X 0 x) = compL2 (X x) := by
      rw [iterCovComp_zero]
    rw [← h0]
    exact Finset.single_le_sum
      (f := fun j => compL2 (iterCovComp (I := I) frame chrH X j x))
      (fun j _ => compL2_nonneg _)
      (Finset.mem_range.mpr (Nat.succ_pos k))
  have hconst_eq : oneStepConst B k r =
      (r : ℝ) * ((∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) + B k) := by
    rw [oneStepConst, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have htop_le : (r : ℝ) * compL2 (iterCovCompU (I := I) frame chrH
        (christoffelDifferenceField chrG chrH) k x) * compL2 (X x) ≤
      ε * ((r : ℝ) * B k) *
        ∑ j ∈ Finset.range (k + 1),
          compL2 (iterCovComp (I := I) frame chrH X j x) := by
    calc (r : ℝ) * compL2 (iterCovCompU (I := I) frame chrH
          (christoffelDifferenceField chrG chrH) k x) * compL2 (X x)
        ≤ (r : ℝ) * (B k * ε) * compL2 (X x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hDk (Nat.cast_nonneg r)) (compL2_nonneg _)
      _ = ε * ((r : ℝ) * B k) * compL2 (X x) := by ring
      _ ≤ ε * ((r : ℝ) * B k) *
            ∑ j ∈ Finset.range (k + 1),
              compL2 (iterCovComp (I := I) frame chrH X j x) :=
          mul_le_mul_of_nonneg_left hXle
            (mul_nonneg hε (mul_nonneg (Nat.cast_nonneg r) (hB k)))
  calc compL2 (iterCovComp (I := I) frame chrH X (k + 1) x)
      ≤ compL2 (iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
          (r : ℝ) * compL2 (iterCovCompU (I := I) frame chrH
            (christoffelDifferenceField chrG chrH) k x) * compL2 (X x) +
          ε * ((r : ℝ) * ∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
            ∑ j ∈ Finset.range (k + 1),
              compL2 (iterCovComp (I := I) frame chrH X j x) := htop
    _ ≤ compL2 (iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
          ε * ((r : ℝ) * B k) *
            ∑ j ∈ Finset.range (k + 1),
              compL2 (iterCovComp (I := I) frame chrH X j x) +
          ε * ((r : ℝ) * ∑ c ∈ Finset.range k, (k.choose c : ℝ) * B c) *
            ∑ j ∈ Finset.range (k + 1),
              compL2 (iterCovComp (I := I) frame chrH X j x) := by
        linarith [htop_le]
    _ = compL2 (iterCovComp (I := I) frame chrH
            (fun y => iterCovComp (I := I) frame chrG X 1 y) k x) +
          ε * oneStepConst B k r *
            ∑ j ∈ Finset.range (k + 1),
              compL2 (iterCovComp (I := I) frame chrH X j x) := by
        rw [hconst_eq]
        ring

end DifferentialGeometry.Geometry.Connection

module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.Parametric.ApplicationJetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.PointwiseBounds

public section

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale




open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem sum_iteratedCovGrad_comp_sq_le_sum_range (g : SmoothRiemannianMetric I M) (r s m p : ℕ)
    (Ψ : SmoothCcTensor g r s) :
    (∑ l ∈ Finset.range (p + 1),
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + m) l
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s m Ψ)‖ ^ 2) ≤
      ∑ j ∈ Finset.range (p + m + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Ψ‖ ^ 2 := by
  classical
  rw [show (∑ l ∈ Finset.range (p + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + m) l
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s m Ψ)‖ ^ 2) =
      ∑ l ∈ Finset.range (p + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (m + l) Ψ‖ ^ 2 from
    Finset.sum_congr rfl (fun l _ => by
      rw [DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.iteratedCovGrad_norm_comp
        (I := I) (M := M) g r s m l Ψ])]
  set f : ℕ → ℝ := fun j => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s j Ψ‖ ^ 2 with hf_def
  have hinj : ∀ l₁ ∈ Finset.range (p + 1), ∀ l₂ ∈ Finset.range (p + 1),
      m + l₁ = m + l₂ → l₁ = l₂ := fun l₁ _ l₂ _ h => by omega
  have himg : (Finset.range (p + 1)).image (fun l => m + l) ⊆
      Finset.range (p + m + 1) := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨l, hl, rfl⟩ := hi
    rw [Finset.mem_range] at hl ⊢
    omega
  calc (∑ l ∈ Finset.range (p + 1), f (m + l))
      = ∑ j ∈ (Finset.range (p + 1)).image (fun l => m + l), f j :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ j ∈ Finset.range (p + m + 1), f j :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)

theorem sqrt_sum_le_sum_sqrt_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine le_trans (DifferentialGeometry.Analysis.sqrt_add_le_add_sqrt _ _ (hf a)
        (Finset.sum_nonneg (fun i _ => hf i))) ?_
      exact add_le_add le_rfl ih

omit [I.Boundaryless] in
theorem iteratedCovGrad_secondOrderAction_bound
    (hDim : Module.finrank ℝ E = 3) {g : SmoothRiemannianMetric I M}
    (C : SmoothCcTensor g 4 2) {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
    (h0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (C.toSection x) ≤ Cδ ^ 2)
    (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hjet : ∀ (i : ℕ) (x : M), riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
      ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C).toSection x) ≤ K i ^ 2)
    (q : ℕ) :
    ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ W : SmoothCcTensor g 0 2,
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 q
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))‖ ≤
        Cq * (Cδ * Real.sqrt (∑ j ∈ Finset.range (q + 3),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2) +
        ∑ i ∈ Finset.Icc 1 q, K i *
          (1 + Real.sqrt (∑ j ∈ Finset.range (i + 3),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) *
          Real.sqrt (∑ j ∈ Finset.range (q - i + 3),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) := by
  classical
  refine ⟨Real.sqrt (diagonalGridGrowthFactor (E := E) q),
    Real.sqrt_nonneg _, ?_⟩
  intro W
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 3),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : ∀ i, i ≤ q → 0 ≤ (if i = 0 then Cδ ^ 2 else K i ^ 2) := by
    intro i _
    split_ifs with hi
    · positivity
    · positivity
  have hsup : ∀ i, i ≤ q → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C).toSection x) ≤
        (if i = 0 then Cδ ^ 2 else K i ^ 2) := by
    intro i _ x
    split_ifs with hi
    · subst hi
      simpa only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] using h0 x
    · simpa only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad] using hjet i x
  have happ := DifferentialGeometry.Analysis.Sobolev.app_jet_sq_le (I := I) (M := M) g 4 2 q C
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)
    (fun i => if i = 0 then Cδ ^ 2 else K i ^ 2) hB hsup
  have hdata : ∀ i ∈ Finset.range (q + 1),
      (∑ l ∈ Finset.range (q + 1 - i),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (2 + 2) l
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)‖ ^ 2) ≤ J (q - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hq : q + 1 - i = (q - i) + 1 := by omega
    rw [hq]
    exact sum_iteratedCovGrad_comp_sq_le_sum_range (I := I) g 0 2 2 (q - i) W
  have hsplit : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 q := by simp
  have hsq : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 q
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) q *
        (Cδ ^ 2 * J q + ∑ i ∈ Finset.Icc 1 q, K i ^ 2 * J (q - i)) := by
    refine happ.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by
      rw [diagonalGridGrowthFactor]
      positivity)
    rw [hsplit, Finset.sum_insert hnotmem]
    refine add_le_add ?_ ?_
    · have hd := hdata 0 (Finset.mem_range.mpr (by omega))
      have hd' : (∑ l ∈ Finset.range (q + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (2 + 2) l
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)‖ ^ 2) ≤ J q := by
        simpa only [hJ, Nat.sub_zero] using hd
      have hif : (if (0 : ℕ) = 0 then Cδ ^ 2 else K 0 ^ 2) = Cδ ^ 2 := by
        rw [ite_eq_left rfl]
      rw [hif]
      exact mul_le_mul_of_nonneg_left hd' (sq_nonneg Cδ)
    · refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_Icc] at hi
      have hne : i ≠ 0 := by omega
      have hd := hdata i (Finset.mem_range.mpr (by omega))
      rw [ite_eq_right hne]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)
  have hbase_nn : (0 : ℝ) ≤ Cδ * Real.sqrt (J q) :=
    mul_nonneg hCδ (Real.sqrt_nonneg _)
  have hterm_nn : ∀ i, 0 ≤ K i * (1 + Real.sqrt (J i)) * Real.sqrt (J (q - i)) := by
    intro i
    exact mul_nonneg (mul_nonneg (hK i) (by linarith [Real.sqrt_nonneg (J i)]))
      (Real.sqrt_nonneg _)
  have hsum_nn : (0 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 q,
      K i * (1 + Real.sqrt (J i)) * Real.sqrt (J (q - i)) :=
    Finset.sum_nonneg (fun i _ => hterm_nn i)
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by
      rw [diagonalGridGrowthFactor]
      positivity)] at hroot
  refine hroot.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine le_trans (DifferentialGeometry.Analysis.sqrt_add_le_add_sqrt _ _
    (mul_nonneg (sq_nonneg _) (hJ_nn q))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hJ_nn (q - i))))) ?_
  have hbase : Real.sqrt (Cδ ^ 2 * J q) = Cδ * Real.sqrt (J q) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCδ]
  rw [hbase]
  refine add_le_add le_rfl ?_
  refine le_trans (sqrt_sum_le_sum_sqrt_finset (Finset.Icc 1 q)
    (fun i => K i ^ 2 * J (q - i))
    (fun i => mul_nonneg (sq_nonneg _) (hJ_nn (q - i)))) ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h1 : Real.sqrt (K i ^ 2 * J (q - i)) =
      K i * Real.sqrt (J (q - i)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hK i)]
  rw [h1]
  have hone : (1 : ℝ) ≤ 1 + Real.sqrt (J i) := by
    linarith [Real.sqrt_nonneg (J i)]
  have hle : K i ≤ K i * (1 + Real.sqrt (J i)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (hK i)
  calc K i * Real.sqrt (J (q - i))
      ≤ (K i * (1 + Real.sqrt (J i))) * Real.sqrt (J (q - i)) :=
        mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
    _ = K i * (1 + Real.sqrt (J i)) * Real.sqrt (J (q - i)) := rfl

omit [I.Boundaryless] in
theorem iteratedCovGrad_secondOrderAction_sq_bound_of_jet_bound
    (hDim : Module.finrank ℝ E = 3) {g : SmoothRiemannianMetric I M}
    (C : SmoothCcTensor g 4 2) {Cδ : ℝ}
    (h0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (C.toSection x) ≤ Cδ ^ 2)
    (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (q : ℕ) :
    ∀ W : SmoothCcTensor g 0 2,
      (∀ (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C).toSection x) ≤
          K i * (1 + ∑ j ∈ Finset.range (i + 3),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 q
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))‖ ^ 2 ≤
        diagonalGridGrowthFactor (E := E) q *
          (Cδ ^ 2 * (∑ j ∈ Finset.range (q + 3),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2) +
          ∑ i ∈ Finset.Icc 1 q, K i *
            (1 + ∑ j ∈ Finset.range (i + 3),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2) *
            (∑ j ∈ Finset.range (q - i + 3),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) := by
  classical
  intro W hjet
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 3),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : ∀ i, i ≤ q → 0 ≤ (if i = 0 then Cδ ^ 2 else K i * (1 + J i)) := by
    intro i _
    split_ifs with hi
    · positivity
    · exact mul_nonneg (hK i) (by linarith [hJ_nn i])
  have hsup : ∀ i, i ≤ q → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C).toSection x) ≤
        (if i = 0 then Cδ ^ 2 else K i * (1 + J i)) := by
    intro i _ x
    split_ifs with hi
    · subst hi
      simpa only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] using h0 x
    · simpa only [hJ] using hjet i x
  have happ := DifferentialGeometry.Analysis.Sobolev.app_jet_sq_le (I := I) (M := M) g 4 2 q C
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)
    (fun i => if i = 0 then Cδ ^ 2 else K i * (1 + J i)) hB hsup
  have hdata : ∀ i ∈ Finset.range (q + 1),
      (∑ l ∈ Finset.range (q + 1 - i),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (2 + 2) l
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)‖ ^ 2) ≤ J (q - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hq : q + 1 - i = (q - i) + 1 := by omega
    rw [hq]
    exact sum_iteratedCovGrad_comp_sq_le_sum_range (I := I) g 0 2 2 (q - i) W
  have hsplit : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 q := by simp
  refine happ.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by
    rw [diagonalGridGrowthFactor]
    positivity)
  rw [hsplit, Finset.sum_insert hnotmem]
  refine add_le_add ?_ ?_
  · have hd := hdata 0 (Finset.mem_range.mpr (by omega))
    have hd' : (∑ l ∈ Finset.range (q + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (2 + 2) l
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)‖ ^ 2) ≤ J q := by
      simpa only [hJ, Nat.sub_zero] using hd
    have hif : (if (0 : ℕ) = 0 then Cδ ^ 2 else K 0 * (1 + J 0)) = Cδ ^ 2 := by
      rw [ite_eq_left rfl]
    rw [hif]
    exact mul_le_mul_of_nonneg_left hd' (sq_nonneg Cδ)
  · refine Finset.sum_le_sum (fun i hi => ?_)
    rw [Finset.mem_Icc] at hi
    have hne : i ≠ 0 := by omega
    have hd := hdata i (Finset.mem_range.mpr (by omega))
    rw [ite_eq_right hne]
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg (hK i) (by linarith [hJ_nn i]))

omit [I.Boundaryless] in
theorem iteratedCovGrad_secondOrderAction_bound_of_jet_bound
    (hDim : Module.finrank ℝ E = 3) {g : SmoothRiemannianMetric I M}
    (C : SmoothCcTensor g 4 2) {Cδ : ℝ} (hCδ : 0 ≤ Cδ)
    (h0 : ∀ x : M, riemannianFiberNormSq (I := I) (M := M) g 4 2 x
      (C.toSection x) ≤ Cδ ^ 2)
    (K : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (q : ℕ) :
    ∀ W : SmoothCcTensor g 0 2,
      (∀ (i : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
          ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C).toSection x) ≤
          K i ^ 2 * (1 + ∑ j ∈ Finset.range (i + 3),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) →
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 q
        (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))‖ ≤
        Real.sqrt (diagonalGridGrowthFactor (E := E) q) *
          (Cδ * Real.sqrt (∑ j ∈ Finset.range (q + 3),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2) +
          ∑ i ∈ Finset.Icc 1 q, K i *
            (1 + Real.sqrt (∑ j ∈ Finset.range (i + 3),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) *
            Real.sqrt (∑ j ∈ Finset.range (q - i + 3),
              ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2)) := by
  classical
  intro W hjet
  set J : ℕ → ℝ := fun n => ∑ j ∈ Finset.range (n + 3),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j W‖ ^ 2 with hJ
  have hJ_nn : ∀ n, 0 ≤ J n := fun n =>
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : ∀ i, i ≤ q → 0 ≤ (if i = 0 then Cδ ^ 2 else K i ^ 2 * (1 + J i)) := by
    intro i _
    split_ifs with hi
    · positivity
    · exact mul_nonneg (sq_nonneg _) (by linarith [hJ_nn i])
  have hsup : ∀ i, i ≤ q → ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 4 (2 + i) x
        ((DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 4 2 i C).toSection x) ≤
        (if i = 0 then Cδ ^ 2 else K i ^ 2 * (1 + J i)) := by
    intro i _ x
    split_ifs with hi
    · subst hi
      simpa only [DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad_zero] using h0 x
    · simpa only [hJ] using hjet i x
  have happ := DifferentialGeometry.Analysis.Sobolev.app_jet_sq_le (I := I) (M := M) g 4 2 q C
    (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)
    (fun i => if i = 0 then Cδ ^ 2 else K i ^ 2 * (1 + J i)) hB hsup
  have hdata : ∀ i ∈ Finset.range (q + 1),
      (∑ l ∈ Finset.range (q + 1 - i),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (2 + 2) l
          (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)‖ ^ 2) ≤ J (q - i) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hq : q + 1 - i = (q - i) + 1 := by omega
    rw [hq]
    exact sum_iteratedCovGrad_comp_sq_le_sum_range (I := I) g 0 2 2 (q - i) W
  have hsplit : Finset.range (q + 1) = insert 0 (Finset.Icc 1 q) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Icc 1 q := by simp
  have hsq : ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 q
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 4 2 C
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W))‖ ^ 2 ≤
      diagonalGridGrowthFactor (E := E) q *
        (Cδ ^ 2 * J q + ∑ i ∈ Finset.Icc 1 q, K i ^ 2 * (1 + J i) * J (q - i)) := by
    refine happ.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by
      rw [diagonalGridGrowthFactor]
      positivity)
    rw [hsplit, Finset.sum_insert hnotmem]
    refine add_le_add ?_ ?_
    · have hd := hdata 0 (Finset.mem_range.mpr (by omega))
      have hd' : (∑ l ∈ Finset.range (q + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 (2 + 2) l
            (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 2 W)‖ ^ 2) ≤ J q := by
        simpa only [hJ, Nat.sub_zero] using hd
      have hif : (if (0 : ℕ) = 0 then Cδ ^ 2 else K 0 ^ 2 * (1 + J 0)) = Cδ ^ 2 := by
        rw [ite_eq_left rfl]
      rw [hif]
      exact mul_le_mul_of_nonneg_left hd' (sq_nonneg Cδ)
    · refine Finset.sum_le_sum (fun i hi => ?_)
      rw [Finset.mem_Icc] at hi
      have hne : i ≠ 0 := by omega
      have hd := hdata i (Finset.mem_range.mpr (by omega))
      rw [ite_eq_right hne]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hroot := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by
      rw [diagonalGridGrowthFactor]
      positivity)] at hroot
  refine hroot.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine le_trans (DifferentialGeometry.Analysis.sqrt_add_le_add_sqrt _ _
    (mul_nonneg (sq_nonneg _) (hJ_nn q))
    (Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hJ_nn i])) (hJ_nn (q - i))))) ?_
  have hbase : Real.sqrt (Cδ ^ 2 * J q) = Cδ * Real.sqrt (J q) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hCδ]
  rw [hbase]
  refine add_le_add le_rfl ?_
  refine le_trans (sqrt_sum_le_sum_sqrt_finset (Finset.Icc 1 q)
    (fun i => K i ^ 2 * (1 + J i) * J (q - i))
    (fun i => mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hJ_nn i])) (hJ_nn (q - i)))) ?_
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h1 : Real.sqrt (K i ^ 2 * (1 + J i) * J (q - i)) =
      K i * Real.sqrt (1 + J i) * Real.sqrt (J (q - i)) := by
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (by linarith [hJ_nn i])),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hK i)]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (hK i)
  have hnn2 : 0 ≤ 1 + Real.sqrt (J i) := by linarith [Real.sqrt_nonneg (J i)]
  rw [Real.sqrt_le_left hnn2]
  nlinarith [Real.sq_sqrt (hJ_nn i), Real.sqrt_nonneg (J i)]




end DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale

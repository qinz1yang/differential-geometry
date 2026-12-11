module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
public import DifferentialGeometry.Analysis.Normed.FiniteSeminorm
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.PreHilbert
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.HomFieldActionL2JetBound
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.IteratedZero
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative

@[expose] public section

noncomputable section

open Manifold
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable abbrev covariantJetNormSq
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S : SmoothCcTensor g r s) : ℝ :=
  ∑ q ∈ Finset.range (m + 1),
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q S‖ ^ 2

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem covariantJetNormSq_nonneg
    (g : SmoothRiemannianMetric I M) {r s m : ℕ}
    (S : SmoothCcTensor g r s) :
    0 ≤ covariantJetNormSq (I := I) (M := M) g m S :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem iteratedCovGrad_comp_normSq_eq
    (g : SmoothRiemannianMetric I M) (r s l m : ℕ)
    (S : SmoothCcTensor g r s) :
    ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r (s + l) m
        (DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s l S)‖ ^ 2 =
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s (l + m) S‖ ^ 2 := by
  rw [iteratedCovGrad_comp_norm_rs (I := I) (M := M) (r := r) g s l m S]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_smul
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (c • S) =
      c ^ 2 * covariantJetNormSq (I := I) (M := M) g m S := by
  have hsum (T : SmoothCcTensor g r s) :
      covariantJetNormSq (I := I) (M := M) g m T =
        ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖ ^ 2 := by
    rw [covariantJetNormSq, ← Fin.sum_univ_eq_sum_range]
  rw [hsum (c • S), hsum S]
  exact DifferentialGeometry.Analysis.sum_sq_seminorm_smul
    (p := fun (q : Fin (m + 1)) (T : SmoothCcTensor g r s) =>
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖)
    (fun q c T => by
      rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs])
    c S

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_add_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S V : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (S + V) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g m S +
        covariantJetNormSq (I := I) (M := M) g m V) := by
  have hsum (T : SmoothCcTensor g r s) :
      covariantJetNormSq (I := I) (M := M) g m T =
        ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖ ^ 2 := by
    rw [covariantJetNormSq, ← Fin.sum_univ_eq_sum_range]
  rw [hsum (S + V), hsum S, hsum V]
  exact DifferentialGeometry.Analysis.sum_sq_seminorm_add_le
    (p := fun (q : Fin (m + 1)) (T : SmoothCcTensor g r s) =>
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖)
    (fun q T => norm_nonneg _)
    (fun q T U => by
      rw [iteratedCovGrad_add]
      exact norm_add_le _ _)
    S V

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_sub_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S V : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (S - V) ≤
      2 * (covariantJetNormSq (I := I) (M := M) g m S +
        covariantJetNormSq (I := I) (M := M) g m V) := by
  have hsum (T : SmoothCcTensor g r s) :
      covariantJetNormSq (I := I) (M := M) g m T =
        ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖ ^ 2 := by
    rw [covariantJetNormSq, ← Fin.sum_univ_eq_sum_range]
  rw [hsum (S - V), hsum S, hsum V]
  exact DifferentialGeometry.Analysis.sum_sq_seminorm_sub_le
    (p := fun (q : Fin (m + 1)) (T : SmoothCcTensor g r s) =>
      ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖)
    (fun q T => norm_nonneg _)
    (fun q T U => by
      rw [iteratedCovGrad_add]
      exact norm_add_le _ _)
    (fun q c T => by
      rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs])
    S V

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_neg
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m (-S) =
      covariantJetNormSq (I := I) (M := M) g m S := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [iteratedCovGrad_neg, norm_neg]

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem covariantJetNormSq_mono
    (g : SmoothRiemannianMetric I M) {r s m n : ℕ}
    (hmn : m ≤ n) (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m S ≤
      covariantJetNormSq (I := I) (M := M) g n S := by
  unfold covariantJetNormSq
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (Nat.add_le_add_right hmn 1))
    (fun _ _ _ => sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem iteratedCovGrad_l2_window_mono
    (g : SmoothRiemannianMetric I M) {m n : ℕ} (hmn : m ≤ n)
    (T : SmoothCcTensor g 0 2) :
    Real.sqrt (∑ j ∈ Finset.range m,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
      Real.sqrt (∑ j ∈ Finset.range n,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono hmn) (fun _ _ _ => sq_nonneg _))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] in
omit [I.Boundaryless] in
theorem iteratedCovGrad_l2_window_le_l1_window (g : SmoothRiemannianMetric I M) (m : ℕ)
    (T : SmoothCcTensor g 0 2) :
    Real.sqrt (∑ j ∈ Finset.range m,
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ ^ 2) ≤
      ∑ j ∈ Finset.range m, ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖ := by
  exact sqrt_finset_sum_sq_le_sum (Finset.range m)
    (fun j => ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g 0 2 j T‖)
    (fun _ _ => norm_nonneg _)

omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [I.Boundaryless] in
theorem covariantJetNormSq_zero
    (g : SmoothRiemannianMetric I M) {r s m : ℕ} :
    covariantJetNormSq (I := I) (M := M) g m
        (0 : SmoothCcTensor g r s) = 0 := by
  unfold covariantJetNormSq
  apply Finset.sum_eq_zero
  intro q _
  rw [iteratedCovGrad_zero_section, norm_zero, zero_pow (by norm_num)]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem covariantJetNormSq_sum_four_le
    (g : SmoothRiemannianMetric I M) {r s m : ℕ}
    (A B C D : SmoothCcTensor g r s) (X : ℝ)
    (hA : covariantJetNormSq (I := I) (M := M) g m A ≤ X ^ 2)
    (hB : covariantJetNormSq (I := I) (M := M) g m B ≤ X ^ 2)
    (hC : covariantJetNormSq (I := I) (M := M) g m C ≤ X ^ 2)
    (hD : covariantJetNormSq (I := I) (M := M) g m D ≤ X ^ 2) :
    covariantJetNormSq (I := I) (M := M) g m (A + B + C + D) ≤
      (8 * X) ^ 2 := by
  let u : Fin 4 → SmoothCcTensor g r s := ![A, B, C, D]
  have hsum (T : SmoothCcTensor g r s) :
      covariantJetNormSq (I := I) (M := M) g m T =
        ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖ ^ 2 := by
    rw [covariantJetNormSq, ← Fin.sum_univ_eq_sum_range]
  have hu : (∑ j : Fin 4, u j) = A + B + C + D := by
    simp [u, Fin.sum_univ_four]
  have hmain :
      ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (A + B + C + D)‖ ^ 2 ≤
        4 * ∑ j : Fin 4,
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2 := by
    have h := DifferentialGeometry.Analysis.sum_sq_seminorm_sum_le
      (p := fun (q : Fin (m + 1)) (T : SmoothCcTensor g r s) =>
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖)
      (fun q T => norm_nonneg _)
      (fun q T U => by
        rw [iteratedCovGrad_add]
        exact norm_add_le _ _)
      (fun q c T => by
        rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs])
      u
    simpa [hu, Fintype.card_fin] using h
  have hpoint : (∑ j : Fin 4,
      ∑ q : Fin (m + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2) ≤ 4 * X ^ 2 := by
    calc
      (∑ j : Fin 4,
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2) ≤
          ∑ _ : Fin 4, X ^ 2 := by
        refine Finset.sum_le_sum ?_
        intro j _
        fin_cases j <;>
          simp only [u, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            ← hsum] <;>
          assumption
      _ = 4 * X ^ 2 := by norm_num
  have hbound : covariantJetNormSq (I := I) (M := M) g m
      (A + B + C + D) ≤ 4 * (4 * X ^ 2) := by
    calc
      covariantJetNormSq (I := I) (M := M) g m (A + B + C + D) =
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (A + B + C + D)‖ ^ 2 :=
        hsum _
      _ ≤ 4 * (∑ j : Fin 4,
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2) := hmain
      _ ≤ 4 * (4 * X ^ 2) := by nlinarith [hpoint]
  nlinarith [hbound, sq_nonneg X]

omit [CompactSpace M] in
omit [BoundarylessManifold I M] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem covariantJetNormSq_sum_six_le
    (g : SmoothRiemannianMetric I M) {r s : ℕ} (m : ℕ)
    (t1 t2 t3 t4 t5 t6 : SmoothCcTensor g r s) {K : ℝ}
    (h1 : covariantJetNormSq (I := I) (M := M) g m t1 ≤ K)
    (h2 : covariantJetNormSq (I := I) (M := M) g m t2 ≤ K)
    (h3 : covariantJetNormSq (I := I) (M := M) g m t3 ≤ K)
    (h4 : covariantJetNormSq (I := I) (M := M) g m t4 ≤ K)
    (h5 : covariantJetNormSq (I := I) (M := M) g m t5 ≤ K)
    (h6 : covariantJetNormSq (I := I) (M := M) g m t6 ≤ K) :
    covariantJetNormSq (I := I) (M := M) g m
        (t1 + t2 + t3 + t4 + t5 + t6) ≤ 94 * K := by
  let u : Fin 6 → SmoothCcTensor g r s := ![t1, t2, t3, t4, t5, t6]
  have hsum (T : SmoothCcTensor g r s) :
      covariantJetNormSq (I := I) (M := M) g m T =
        ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖ ^ 2 := by
    rw [covariantJetNormSq, ← Fin.sum_univ_eq_sum_range]
  have hu : (∑ j : Fin 6, u j) = t1 + t2 + t3 + t4 + t5 + t6 := by
    simp [u, Fin.sum_univ_six]
  have hmain :
      ∑ q : Fin (m + 1),
          ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q
            (t1 + t2 + t3 + t4 + t5 + t6)‖ ^ 2 ≤
        6 * ∑ j : Fin 6,
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2 := by
    have h := DifferentialGeometry.Analysis.sum_sq_seminorm_sum_le
      (p := fun (q : Fin (m + 1)) (T : SmoothCcTensor g r s) =>
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q T‖)
      (fun q T => norm_nonneg _)
      (fun q T U => by
        rw [iteratedCovGrad_add]
        exact norm_add_le _ _)
      (fun q c T => by
        rw [iteratedCovGrad_smul, norm_smul, Real.norm_eq_abs])
      u
    simpa [hu, Fintype.card_fin] using h
  have hpoint : (∑ j : Fin 6,
      ∑ q : Fin (m + 1),
        ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2) ≤ 6 * K := by
    calc
      (∑ j : Fin 6,
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2) ≤
          ∑ _ : Fin 6, K := by
        refine Finset.sum_le_sum ?_
        intro j _
        fin_cases j <;>
          simp only [u, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            ← hsum] <;>
          assumption
      _ = 6 * K := by norm_num
  have hK : 0 ≤ K := by
    have hnonneg := covariantJetNormSq_nonneg (I := I) (M := M) (m := m) g t1
    linarith
  have hbound : covariantJetNormSq (I := I) (M := M) g m
      (t1 + t2 + t3 + t4 + t5 + t6) ≤ 6 * (6 * K) := by
    calc
      covariantJetNormSq (I := I) (M := M) g m
          (t1 + t2 + t3 + t4 + t5 + t6) =
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q
              (t1 + t2 + t3 + t4 + t5 + t6)‖ ^ 2 :=
        hsum _
      _ ≤ 6 * (∑ j : Fin 6,
          ∑ q : Fin (m + 1),
            ‖DifferentialGeometry.Geometry.Connection.CovariantGradient.iteratedCovGrad (I := I) g r s q (u j)‖ ^ 2) := hmain
      _ ≤ 6 * (6 * K) := by nlinarith [hpoint]
  nlinarith [hbound, hK]

end DifferentialGeometry.Analysis.Sobolev

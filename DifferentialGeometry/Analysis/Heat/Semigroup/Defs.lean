import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import DifferentialGeometry.Analysis.Spectral.Scalar.EigenBasis

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

abbrev EigenIdx (g : SmoothRiemannianMetric I M) :=
  Σ μ : NonzeroResolventEigenvalue (I := I) (M := M) g,
    Fin (Module.finrank ℝ
      (resolventEigenspace (I := I) (M := M) g μ.val))

abbrev EigenIdx.lambda {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) : ℝ :=
  laplacianEigenvalueOf i.1.val

omit [NeZero (Module.finrank ℝ E)] in
lemma lambda_nonneg {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) :
    0 ≤ EigenIdx.lambda (I := I) (M := M) i :=
  laplacianEigenvalueOf_nonneg (I := I) (M := M) i.1

omit [NeZero (Module.finrank ℝ E)] in
theorem heat_coeff_mem_unit_interval {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) {t : ℝ} (ht : 0 ≤ t) :
    0 < Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) ∧
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_le_one_iff]
  have hlam : 0 ≤ EigenIdx.lambda (I := I) (M := M) i :=
    lambda_nonneg (I := I) (M := M) i
  nlinarith

omit [NeZero (Module.finrank ℝ E)] in
private lemma heat_coeff_sq_le_one {g : SmoothRiemannianMetric I M}
    (i : EigenIdx (I := I) (M := M) g) {t : ℝ} (ht : 0 ≤ t) :
    (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t)) ^ 2 ≤ 1 := by
  obtain ⟨h_pos, h_le⟩ := heat_coeff_mem_unit_interval (I := I) (M := M) i ht
  have h_nn : 0 ≤ Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) := h_pos.le
  nlinarith [sq_nonneg (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) - 1)]

lemma summable_basis_coeff_sq
    (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Summable (fun i : EigenIdx (I := I) (M := M) g =>
      (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ) ^ 2) := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_orthFam :
      OrthogonalFamily ℝ (fun _ : EigenIdx (I := I) (M := M) g => ℝ)
        (fun i => LinearIsometry.toSpanSingleton ℝ
          (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (h_orthonormal.1 i)) :=
    h_orthonormal.orthogonalFamily
  have h_summable_smul : Summable
      (fun i : EigenIdx (I := I) (M := M) g =>
        ⟪b i, u⟫_ℝ • b i) := by
    have h_hsum : HasSum (fun i => b.repr u i • b i) u := b.hasSum_repr u
    have h_eq : (fun i => b.repr u i • b i) =
        (fun i => ⟪b i, u⟫_ℝ • b i) := by
      funext i
      rw [b.repr_apply_apply]
    rw [h_eq] at h_hsum
    exact h_hsum.summable
  have h_iff := h_orthFam.summable_iff_norm_sq_summable
    (fun i : EigenIdx (I := I) (M := M) g => ⟪b i, u⟫_ℝ)
  have h_map_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        LinearIsometry.toSpanSingleton ℝ
          (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (h_orthonormal.1 i) (⟪b i, u⟫_ℝ)) =
      (fun i => ⟪b i, u⟫_ℝ • b i) := by
    funext i
    rw [LinearIsometry.toSpanSingleton_apply]
  rw [h_map_eq] at h_iff
  have h_sq_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        ‖⟪b i, u⟫_ℝ‖ ^ 2) =
      (fun i => (⟪b i, u⟫_ℝ) ^ 2) := by
    funext i
    rw [Real.norm_eq_abs, sq_abs]
  rw [h_sq_eq] at h_iff
  exact h_iff.mp h_summable_smul

lemma parseval_norm_sq
    (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∑' i : EigenIdx (I := I) (M := M) g,
      (⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ) ^ 2 = ‖u‖ ^ 2 := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_par := b.tsum_inner_mul_inner u u
  have h_sq : ⟪u, u⟫_ℝ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have h_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        ⟪u, b i⟫_ℝ * ⟪b i, u⟫_ℝ) =
      (fun i => (⟪b i, u⟫_ℝ) ^ 2) := by
    funext i
    rw [show ⟪u, b i⟫_ℝ = ⟪b i, u⟫_ℝ from real_inner_comm _ _, sq]
  rw [h_eq] at h_par
  rw [h_par, h_sq]

lemma summable_heatTerm
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Summable (fun i : EigenIdx (I := I) (M := M) g =>
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ •
        resolventHilbertEigenbasisSigma (I := I) (M := M) g i) := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_orthFam :
      OrthogonalFamily ℝ (fun _ : EigenIdx (I := I) (M := M) g => ℝ)
        (fun i => LinearIsometry.toSpanSingleton ℝ
          (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (h_orthonormal.1 i)) :=
    h_orthonormal.orthogonalFamily
  have h_sq_summable : Summable
      (fun i : EigenIdx (I := I) (M := M) g =>
        (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_basis_coeff_sq
      (I := I) (M := M) g u)
    · intro i; positivity
    · intro i
      have h_sq_le : (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t)) ^ 2 ≤ 1 :=
        heat_coeff_sq_le_one (I := I) (M := M) i ht
      have h_inner_sq_nn : 0 ≤ (⟪b i, u⟫_ℝ) ^ 2 := sq_nonneg _
      calc
        (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
              ⟪b i, u⟫_ℝ) ^ 2
            = (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t)) ^ 2 *
                (⟪b i, u⟫_ℝ) ^ 2 := by ring
        _ ≤ 1 * (⟪b i, u⟫_ℝ) ^ 2 := by
              apply mul_le_mul_of_nonneg_right h_sq_le h_inner_sq_nn
        _ = (⟪b i, u⟫_ℝ) ^ 2 := one_mul _
  have h_iff := h_orthFam.summable_iff_norm_sq_summable
    (fun i : EigenIdx (I := I) (M := M) g =>
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) * ⟪b i, u⟫_ℝ)
  have h_sq_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        ‖Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
            ⟪b i, u⟫_ℝ‖ ^ 2) =
      (fun i => (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ) ^ 2) := by
    funext i
    rw [Real.norm_eq_abs, sq_abs]
  rw [h_sq_eq] at h_iff
  have h_map_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        LinearIsometry.toSpanSingleton ℝ
          (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (h_orthonormal.1 i)
          (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
            ⟪b i, u⟫_ℝ)) =
      (fun i =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, u⟫_ℝ • b i) := by
    funext i
    rw [LinearIsometry.toSpanSingleton_apply]
    rw [mul_smul]
  have h_summable_V : Summable (fun i : EigenIdx (I := I) (M := M) g =>
      LinearIsometry.toSpanSingleton ℝ
        (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
        (h_orthonormal.1 i)
        (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ)) := h_iff.mpr h_sq_summable
  rw [h_map_eq] at h_summable_V
  exact h_summable_V

lemma orthonormal_norm_sq_eq_tsum_sq
    (g : SmoothRiemannianMetric I M)
    (f : EigenIdx (I := I) (M := M) g → ℝ)
    (h_summable : Summable (fun i => (f i) ^ 2)) :
    ‖∑' i : EigenIdx (I := I) (M := M) g, f i •
        resolventHilbertEigenbasisSigma (I := I) (M := M) g i‖ ^ 2 =
      ∑' i, (f i) ^ 2 := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_orthFam :
      OrthogonalFamily ℝ (fun _ : EigenIdx (I := I) (M := M) g => ℝ)
        (fun i => LinearIsometry.toSpanSingleton ℝ
          (Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
          (h_orthonormal.1 i)) :=
    h_orthonormal.orthogonalFamily
  have h_memℓp : Memℓp (fun i : EigenIdx (I := I) (M := M) g => f i) 2 := by
    apply memℓp_gen
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_eq : (fun i : EigenIdx (I := I) (M := M) g =>
          ‖f i‖ ^ (2 : ℝ≥0∞).toReal) =
        (fun i => (f i) ^ 2) := by
      funext i
      rw [hpr, Real.norm_eq_abs, ← sq_abs]
      norm_cast
    rw [h_eq]
    exact h_summable
  set f_lp : lp (fun _ : EigenIdx (I := I) (M := M) g => ℝ) 2 :=
    ⟨fun i => f i, h_memℓp⟩
  have h_iso_norm : ‖h_orthFam.linearIsometry f_lp‖ = ‖f_lp‖ :=
    h_orthFam.linearIsometry.norm_map f_lp
  have h_iso_apply : h_orthFam.linearIsometry f_lp =
      ∑' i : EigenIdx (I := I) (M := M) g, f i • b i := by
    rw [h_orthFam.linearIsometry_apply f_lp]
    apply tsum_congr
    intro i
    rw [LinearIsometry.toSpanSingleton_apply]
  have h_lp_norm_sq : ‖f_lp‖ ^ 2 =
      ∑' i : EigenIdx (I := I) (M := M) g, (f i) ^ 2 := by
    have h_norm_sq := lp.norm_rpow_eq_tsum
      (p := 2) (E := fun _ : EigenIdx (I := I) (M := M) g => ℝ) (by norm_num) f_lp
    have hpr : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [hpr] at h_norm_sq
    have h_lhs : ‖f_lp‖ ^ (2 : ℝ) = ‖f_lp‖ ^ 2 := by norm_cast
    rw [h_lhs] at h_norm_sq
    have h_rhs_eq :
        (∑' i : EigenIdx (I := I) (M := M) g,
          ‖(f_lp : EigenIdx (I := I) (M := M) g → ℝ) i‖ ^ (2 : ℝ)) =
        ∑' i, (f i) ^ 2 := by
      apply tsum_congr
      intro i
      have h_eq_pt : (f_lp : EigenIdx (I := I) (M := M) g → ℝ) i = f i := rfl
      rw [h_eq_pt, Real.norm_eq_abs, ← sq_abs]
      norm_cast
    rw [h_rhs_eq] at h_norm_sq
    exact h_norm_sq
  have h_eq1 : ∑' i : EigenIdx (I := I) (M := M) g, f i • b i =
      h_orthFam.linearIsometry f_lp := h_iso_apply.symm
  rw [h_eq1, h_iso_norm, h_lp_norm_sq]

private lemma norm_sq_heatTerm_sum_le
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ •
          resolventHilbertEigenbasisSigma (I := I) (M := M) g i‖ ^ 2 ≤
      ‖u‖ ^ 2 := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_summand_eq :
      (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, u⟫_ℝ • b i) =
      (fun i =>
        (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ) • b i) := by
    funext i; rw [mul_smul]
  rw [h_summand_eq]
  set f : EigenIdx (I := I) (M := M) g → ℝ := fun i =>
    Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) * ⟪b i, u⟫_ℝ
  have h_f_sq_le : ∀ i, (f i) ^ 2 ≤ (⟪b i, u⟫_ℝ) ^ 2 := by
    intro i
    have h_sq_le : (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t)) ^ 2 ≤ 1 :=
      heat_coeff_sq_le_one (I := I) (M := M) i ht
    have h_inner_sq_nn : 0 ≤ (⟪b i, u⟫_ℝ) ^ 2 := sq_nonneg _
    change (f i) ^ 2 ≤ (⟪b i, u⟫_ℝ) ^ 2
    calc
      (f i) ^ 2
          = (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t)) ^ 2 *
              (⟪b i, u⟫_ℝ) ^ 2 := by
                change (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
                  ⟪b i, u⟫_ℝ) ^ 2 = _
                ring
      _ ≤ 1 * (⟪b i, u⟫_ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right h_sq_le h_inner_sq_nn
      _ = (⟪b i, u⟫_ℝ) ^ 2 := one_mul _
  have h_summable_f_sq : Summable (fun i : EigenIdx (I := I) (M := M) g =>
      (f i) ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (summable_basis_coeff_sq
      (I := I) (M := M) g u)
    · intro i; positivity
    · exact h_f_sq_le
  have h_norm_sq_eq := orthonormal_norm_sq_eq_tsum_sq (I := I) (M := M) g f h_summable_f_sq
  change ‖∑' i, f i • b i‖ ^ 2 ≤ ‖u‖ ^ 2
  rw [h_norm_sq_eq]
  have h_dom : ∑' i : EigenIdx (I := I) (M := M) g, (f i) ^ 2 ≤
      ∑' i, (⟪b i, u⟫_ℝ) ^ 2 :=
    Summable.tsum_le_tsum h_f_sq_le h_summable_f_sq
      (summable_basis_coeff_sq (I := I) (M := M) g u)
  refine le_trans h_dom ?_
  rw [parseval_norm_sq (I := I) (M := M) g u]

private lemma norm_heatTerm_sum_le
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ‖∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ •
          resolventHilbertEigenbasisSigma (I := I) (M := M) g i‖ ≤ ‖u‖ := by
  have h_sq := norm_sq_heatTerm_sum_le (I := I) (M := M) g ht u
  have h_lhs_nn : 0 ≤ ‖∑' i : EigenIdx (I := I) (M := M) g,
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ •
        resolventHilbertEigenbasisSigma (I := I) (M := M) g i‖ := norm_nonneg _
  have h_rhs_nn : 0 ≤ ‖u‖ := norm_nonneg _
  exact (abs_le_of_sq_le_sq' h_sq h_rhs_nn).2

private noncomputable def heatSemigroupFun
    (g : SmoothRiemannianMetric I M) (t : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  ∑' i : EigenIdx (I := I) (M := M) g,
    Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
      ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ •
      resolventHilbertEigenbasisSigma (I := I) (M := M) g i

private lemma heatSemigroupFun_add
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (u v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupFun (I := I) (M := M) g t (u + v) =
      heatSemigroupFun (I := I) (M := M) g t u +
        heatSemigroupFun (I := I) (M := M) g t v := by
  unfold heatSemigroupFun
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_summand_eq : ∀ i : EigenIdx (I := I) (M := M) g,
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪b i, u + v⟫_ℝ • b i =
      (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪b i, u⟫_ℝ • b i) +
      (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪b i, v⟫_ℝ • b i) := by
    intro i
    rw [inner_add_right, add_smul, smul_add]
  have h_sum_eq :
      (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, u + v⟫_ℝ • b i) =
      (fun i =>
        (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, u⟫_ℝ • b i) +
        (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, v⟫_ℝ • b i)) := by
    funext i; exact h_summand_eq i
  rw [h_sum_eq]
  rw [Summable.tsum_add (summable_heatTerm (I := I) (M := M) g ht u)
    (summable_heatTerm (I := I) (M := M) g ht v)]

private lemma heatSemigroupFun_smul
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t) (c : ℝ)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroupFun (I := I) (M := M) g t (c • u) =
      c • heatSemigroupFun (I := I) (M := M) g t u := by
  unfold heatSemigroupFun
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_summand_eq : ∀ i : EigenIdx (I := I) (M := M) g,
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪b i, c • u⟫_ℝ • b i =
      c • (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪b i, u⟫_ℝ • b i) := by
    intro i
    rw [real_inner_smul_right]
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  have h_sum_eq :
      (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, c • u⟫_ℝ • b i) =
      (fun i => c • (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        ⟪b i, u⟫_ℝ • b i)) := by
    funext i; exact h_summand_eq i
  rw [h_sum_eq]
  exact (summable_heatTerm (I := I) (M := M) g ht u).tsum_const_smul c

noncomputable def heatSemigroup
    (g : SmoothRiemannianMetric I M) (t : ℝ) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) := by
  by_cases ht : 0 ≤ t
  · refine LinearMap.mkContinuous
      { toFun := heatSemigroupFun (I := I) (M := M) g t
        map_add' := heatSemigroupFun_add (I := I) (M := M) g ht
        map_smul' := fun c u => heatSemigroupFun_smul (I := I) (M := M) g ht c u } 1 ?_
    intro u
    change ‖heatSemigroupFun (I := I) (M := M) g t u‖ ≤ 1 * ‖u‖
    rw [one_mul]
    exact norm_heatTerm_sum_le (I := I) (M := M) g ht u
  · exact 0

theorem heatSemigroup_apply_of_nonneg
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    heatSemigroup (I := I) (M := M) g t u =
      ∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪resolventHilbertEigenbasisSigma (I := I) (M := M) g i, u⟫_ℝ •
          resolventHilbertEigenbasisSigma (I := I) (M := M) g i := by
  unfold heatSemigroup
  rw [dite_eq_left ht]
  rfl

theorem heatSemigroup_of_neg (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : t < 0) :
    heatSemigroup (I := I) (M := M) g t = 0 := by
  unfold heatSemigroup
  rw [dite_eq_right (not_le.mpr ht)]

theorem heatSemigroup_opNorm_le_one (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖heatSemigroup (I := I) (M := M) g t‖ ≤ 1 := by
  unfold heatSemigroup
  rw [dite_eq_left ht]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem heatSemigroup_apply_basis
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t)
    (i : EigenIdx (I := I) (M := M) g) :
    heatSemigroup (I := I) (M := M) g t
        (resolventEigenbasisSigma (I := I) (M := M) g i) =
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
        resolventEigenbasisSigma (I := I) (M := M) g i := by
  classical
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  rw [heatSemigroup_apply_of_nonneg (I := I) (M := M) g ht]
  rw [show resolventEigenbasisSigma (I := I) (M := M) g i = b i from
    (resolventEigenbasisSigma_eq_resolventEigenbasisVec (I := I) (M := M) g i).trans
      (resolventHilbertEigenbasisSigma_apply (I := I) (M := M) g i).symm]
  have h_orthonormal : Orthonormal ℝ b := b.orthonormal
  have h_inner_eq : ∀ j : EigenIdx (I := I) (M := M) g,
      ⟪b j, b i⟫_ℝ = if j = i then 1 else 0 := by
    intro j
    have h := (orthonormal_iff_ite (𝕜 := ℝ) (v := b)).mp h_orthonormal j i
    exact h
  have h_summand_eq : ∀ j : EigenIdx (I := I) (M := M) g,
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) j) * t) •
        ⟪b j, b i⟫_ℝ • b j =
      if j = i then
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) j) * t) • b j
      else 0 := by
    intro j
    rw [h_inner_eq]
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  have h_sum_eq :
      (fun j : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) j) * t) •
          ⟪b j, b i⟫_ℝ • b j) =
      (fun j =>
        if j = i then
          Real.exp (-(EigenIdx.lambda (I := I) (M := M) j) * t) • b j
        else 0) := by
    funext j; exact h_summand_eq j
  rw [h_sum_eq]
  rw [tsum_ite_eq i]

theorem heatSemigroup_isSelfAdjoint (g : SmoothRiemannianMetric I M)
    {t : ℝ} (ht : 0 ≤ t) :
    IsSelfAdjoint (heatSemigroup (I := I) (M := M) g t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  change ⟪(heatSemigroup (I := I) (M := M) g t) u, v⟫_ℝ =
      ⟪u, (heatSemigroup (I := I) (M := M) g t) v⟫_ℝ
  rw [heatSemigroup_apply_of_nonneg (I := I) (M := M) g ht u,
      heatSemigroup_apply_of_nonneg (I := I) (M := M) g ht v]
  let φv : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ :=
    (innerSL ℝ).flip v
  let φu : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ] ℝ :=
    innerSL ℝ u
  have h_lhs : ⟪∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, u⟫_ℝ • b i, v⟫_ℝ =
      ∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ := by
    have h_summable := summable_heatTerm (I := I) (M := M) g ht u
    have h_hsum := h_summable.hasSum
    have h_inner_hsum := h_hsum.mapL φv
    have h_summand_eq : ∀ i : EigenIdx (I := I) (M := M) g,
        φv (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, u⟫_ℝ • b i) =
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ := by
      intro i
      change ⟪Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, u⟫_ℝ • b i, v⟫_ℝ = _
      rw [real_inner_smul_left, real_inner_smul_left]
      ring
    have h_inner_hsum' : HasSum (fun i =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ)
        (φv (∑' i, Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, u⟫_ℝ • b i)) := by
      convert h_inner_hsum using 1
      funext i; exact (h_summand_eq i).symm
    have h_apply : φv (∑' i : EigenIdx (I := I) (M := M) g,
          Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, u⟫_ℝ • b i) =
        ⟪∑' i, Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, u⟫_ℝ • b i, v⟫_ℝ := rfl
    rw [h_apply] at h_inner_hsum'
    exact h_inner_hsum'.tsum_eq.symm
  have h_rhs : ⟪u, ∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, v⟫_ℝ • b i⟫_ℝ =
      ∑' i : EigenIdx (I := I) (M := M) g,
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ := by
    have h_summable := summable_heatTerm (I := I) (M := M) g ht v
    have h_hsum := h_summable.hasSum
    have h_inner_hsum := h_hsum.mapL φu
    have h_summand_eq : ∀ i : EigenIdx (I := I) (M := M) g,
        φu (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, v⟫_ℝ • b i) =
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ := by
      intro i
      change ⟪u, Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
          ⟪b i, v⟫_ℝ • b i⟫_ℝ = _
      rw [real_inner_smul_right, real_inner_smul_right,
          show ⟪u, b i⟫_ℝ = ⟪b i, u⟫_ℝ from real_inner_comm _ _]
      ring
    have h_inner_hsum' : HasSum (fun i =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
          ⟪b i, u⟫_ℝ * ⟪b i, v⟫_ℝ)
        (φu (∑' i, Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, v⟫_ℝ • b i)) := by
      convert h_inner_hsum using 1
      funext i; exact (h_summand_eq i).symm
    have h_apply : φu (∑' i : EigenIdx (I := I) (M := M) g,
          Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, v⟫_ℝ • b i) =
        ⟪u, ∑' i, Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, v⟫_ℝ • b i⟫_ℝ := rfl
    rw [h_apply] at h_inner_hsum'
    exact h_inner_hsum'.tsum_eq.symm
  rw [h_lhs, h_rhs]

@[simp]
theorem heatSemigroup_zero (g : SmoothRiemannianMetric I M) :
    heatSemigroup (I := I) (M := M) g 0 = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro u
  rw [heatSemigroup_apply_of_nonneg (I := I) (M := M) g (le_refl 0)]
  rw [ContinuousLinearMap.id_apply]
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have h_coeff_one : ∀ i : EigenIdx (I := I) (M := M) g,
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * 0) = 1 := by
    intro i
    have : -(EigenIdx.lambda (I := I) (M := M) i) * 0 = 0 := by ring
    rw [this, Real.exp_zero]
  have h_summand_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * 0) •
          ⟪b i, u⟫_ℝ • b i) =
      (fun i => ⟪b i, u⟫_ℝ • b i) := by
    funext i; rw [h_coeff_one i, one_smul]
  rw [h_summand_eq]
  have h_hsum : HasSum (fun i => b.repr u i • b i) u := b.hasSum_repr u
  have h_eq : (fun i => b.repr u i • b i) = (fun i => ⟪b i, u⟫_ℝ • b i) := by
    funext i; rw [b.repr_apply_apply]
  rw [h_eq] at h_hsum
  exact h_hsum.tsum_eq

theorem heatSemigroup_add (g : SmoothRiemannianMetric I M)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heatSemigroup (I := I) (M := M) g (s + t) =
      (heatSemigroup (I := I) (M := M) g s).comp
        (heatSemigroup (I := I) (M := M) g t) := by
  apply ContinuousLinearMap.ext
  intro u
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  have hst_nn : 0 ≤ s + t := add_nonneg hs ht
  rw [heatSemigroup_apply_of_nonneg (I := I) (M := M) g hst_nn,
      ContinuousLinearMap.comp_apply,
      heatSemigroup_apply_of_nonneg (I := I) (M := M) g ht u]
  have h_summable_t := summable_heatTerm (I := I) (M := M) g ht u
  have h_pull :
      heatSemigroup (I := I) (M := M) g s
          (∑' i : EigenIdx (I := I) (M := M) g,
            Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
              ⟪b i, u⟫_ℝ • b i) =
      ∑' i : EigenIdx (I := I) (M := M) g,
        heatSemigroup (I := I) (M := M) g s
          (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
            ⟪b i, u⟫_ℝ • b i) := by
    have h_hsum := h_summable_t.hasSum
    exact (h_hsum.mapL (heatSemigroup (I := I) (M := M) g s)).tsum_eq.symm
  rw [h_pull]
  apply tsum_congr
  intro i
  rw [(heatSemigroup (I := I) (M := M) g s).map_smul,
      (heatSemigroup (I := I) (M := M) g s).map_smul]
  have h_basis_apply :
      heatSemigroup (I := I) (M := M) g s (b i) =
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * s) • b i := by
    have hh := heatSemigroup_apply_basis (I := I) (M := M) g hs i
    have h_eq : resolventEigenbasisSigma (I := I) (M := M) g i = b i :=
      (resolventEigenbasisSigma_eq_resolventEigenbasisVec (I := I) (M := M) g i).trans
        (resolventHilbertEigenbasisSigma_apply (I := I) (M := M) g i).symm
    rw [h_eq] at hh
    exact hh
  rw [h_basis_apply]
  have h_exp_add : Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * (s + t)) =
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * s) *
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) := by
    rw [show -(EigenIdx.lambda (I := I) (M := M) i) * (s + t) =
        -(EigenIdx.lambda (I := I) (M := M) i) * s +
        -(EigenIdx.lambda (I := I) (M := M) i) * t from by ring,
        Real.exp_add]
  rw [show Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * (s + t)) •
      ⟪b i, u⟫_ℝ • b i =
      (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * (s + t)) *
        ⟪b i, u⟫_ℝ) • b i from by rw [mul_smul]]
  rw [show Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) •
      ⟪b i, u⟫_ℝ •
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * s) • b i =
      (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) *
        (⟪b i, u⟫_ℝ * Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * s))) • b i from by
    rw [mul_smul, mul_smul]]
  congr 1
  rw [h_exp_add]
  ring

theorem heatSemigroup_continuous_at_zero
    (g : SmoothRiemannianMetric I M)
    (u : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Filter.Tendsto (fun t : ℝ => heatSemigroup (I := I) (M := M) g t u)
        (𝓝[≥] (0 : ℝ)) (𝓝 u) := by
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let c : EigenIdx (I := I) (M := M) g → ℝ := fun i => ⟪b i, u⟫_ℝ
  let f : ℝ → EigenIdx (I := I) (M := M) g → ℝ := fun t i =>
    (Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) - 1) * c i
  have h_summable_sq : Summable (fun i => (c i) ^ 2) :=
    summable_basis_coeff_sq (I := I) (M := M) g u
  have h_diff_bound (x : ℝ) (hx : 0 < x) (hx_le : x ≤ 1) :
      (x - 1) ^ 2 ≤ 4 := by
    nlinarith only [hx, hx_le, sq_nonneg (x - 1)]
  have h_f_sq_le (t : ℝ) (ht : 0 ≤ t) (i : EigenIdx (I := I) (M := M) g) :
      (f t i) ^ 2 ≤ 4 * (c i) ^ 2 := by
    obtain ⟨h_pos, h_le⟩ := heat_coeff_mem_unit_interval (I := I) (M := M) i ht
    dsimp only [f]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (h_diff_bound _ h_pos h_le) (sq_nonneg _)
  have h_summable_f_sq (t : ℝ) (ht : 0 ≤ t) : Summable (fun i => (f t i) ^ 2) :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) (h_f_sq_le t ht)
      (h_summable_sq.mul_left 4)
  have h_nonneg : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ), 0 ≤ t := self_mem_nhdsWithin
  have h_each (i : EigenIdx (I := I) (M := M) g) :
      Tendsto (fun t : ℝ => (f t i) ^ 2) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    have h_cont : Continuous (fun t : ℝ => (f t i) ^ 2) := by
      dsimp only [f]
      exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
        continuous_const).mul continuous_const).pow 2
    have h_zero : (f 0 i) ^ 2 = (0 : ℝ) := by
      simp only [f, mul_zero, Real.exp_zero, sub_self, zero_mul,
        zero_pow (by decide : (2 : ℕ) ≠ 0)]
    have h_limit : Tendsto (fun t : ℝ => (f t i) ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 ((f 0 i) ^ 2)) := h_cont.tendsto 0
    rw [h_zero] at h_limit
    exact h_limit.mono_left nhdsWithin_le_nhds
  have h_bound : ∀ᶠ t : ℝ in 𝓝[≥] (0 : ℝ),
      ∀ i : EigenIdx (I := I) (M := M) g, ‖(f t i) ^ 2‖ ≤ 4 * (c i) ^ 2 := by
    filter_upwards [h_nonneg] with t ht i
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h_f_sq_le t ht i
  have h_tsum : Tendsto (fun t : ℝ => ∑' i, (f t i) ^ 2)
      (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
      (h_summable_sq.mul_left 4) h_each h_bound
  have h_norm_sq (t : ℝ) (ht : 0 ≤ t) :
      ‖heatSemigroup (I := I) (M := M) g t u - u‖ ^ 2 = ∑' i, (f t i) ^ 2 := by
    have h_heat : HasSum (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) • c i • b i)
        (heatSemigroup (I := I) (M := M) g t u) := by
      rw [heatSemigroup_apply_of_nonneg (I := I) (M := M) g ht u]
      exact (summable_heatTerm (I := I) (M := M) g ht u).hasSum
    have h_basis : HasSum (fun i : EigenIdx (I := I) (M := M) g => c i • b i) u := by
      simpa only [b.repr_apply_apply] using b.hasSum_repr u
    have h_diff : HasSum (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) • c i • b i - c i • b i)
        (heatSemigroup (I := I) (M := M) g t u - u) := h_heat.sub h_basis
    have h_summand_eq : (fun i : EigenIdx (I := I) (M := M) g =>
        Real.exp (-(EigenIdx.lambda (I := I) (M := M) i) * t) • c i • b i - c i • b i) =
        (fun i => f t i • b i) := by
      funext i
      dsimp only [f]
      rw [mul_smul, sub_smul, one_smul]
    rw [h_summand_eq] at h_diff
    exact (congrArg (fun v : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) =>
      ‖v‖ ^ 2) h_diff.tsum_eq).symm.trans
        (orthonormal_norm_sq_eq_tsum_sq (I := I) (M := M) g (f t) (h_summable_f_sq t ht))
  rw [Metric.tendsto_nhds] at h_tsum ⊢
  intro ε hε
  filter_upwards [h_tsum (ε ^ 2) (sq_pos_of_pos hε), h_nonneg] with t h_sum ht
  rw [dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg fun i => sq_nonneg (f t i))] at h_sum
  rw [dist_eq_norm]
  have h_sq : ‖heatSemigroup (I := I) (M := M) g t u - u‖ ^ 2 < ε ^ 2 := by
    rw [h_norm_sq t ht]
    exact h_sum
  exact (abs_lt_of_sq_lt_sq' h_sq hε.le).2

end HeatEquation
end Analysis
end DifferentialGeometry

end

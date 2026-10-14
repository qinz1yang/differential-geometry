import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.SmoothCoefficientFormula
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.PointwiseBounds.UniformChartCoefficients
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.PointwiseBounds.RiemannianNormCoordinateBound
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_sq_le_fderiv_sq
    {f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (m : Fin (Module.finrank ℝ E)) :
    (euclidPartial (E := E) m f y) ^ 2 ≤ ‖fderiv ℝ f y‖ ^ 2 := by
  classical
  set em : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := EuclideanSpace.single m 1
  have h_norm_em : ‖em‖ = 1 := by simp [em]
  have h_value : euclidPartial (E := E) m f y = fderiv ℝ f y em := rfl
  have h_opNorm : ‖fderiv ℝ f y em‖ ≤ ‖fderiv ℝ f y‖ * ‖em‖ :=
    (fderiv ℝ f y).le_opNorm em
  have h_abs : |euclidPartial (E := E) m f y| ≤ ‖fderiv ℝ f y‖ := by
    rw [h_value]
    change ‖fderiv ℝ f y em‖ ≤ ‖fderiv ℝ f y‖
    simpa only [h_norm_em, mul_one] using h_opNorm
  have h_sq : (euclidPartial (E := E) m f y) ^ 2 =
      |euclidPartial (E := E) m f y| ^ 2 := (sq_abs _).symm
  rw [h_sq]
  exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2

private lemma univ_sum_sq_le_card_mul_sum_sq
    {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
  classical
  simpa using
    (sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset ι)) (f := f))

private lemma univ_sum_abs_sq_le_card_mul_sum_sq
    {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i, |f i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := by
  simpa only [sq_abs] using
    (univ_sum_sq_le_card_mul_sum_sq (fun i => |f i|))

private lemma double_univ_sum_sq_le_cards_mul_sum_sq
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i, ∑ j, f i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        ∑ i, ∑ j, f i j ^ 2 := by
  classical
  have hsum : (∑ i, ∑ j, f i j) = ∑ p : ι × κ, f p.1 p.2 := by
    rw [← Finset.sum_product']
    rfl
  have hsq : (∑ i, ∑ j, f i j ^ 2) = ∑ p : ι × κ, f p.1 p.2 ^ 2 := by
    rw [← Finset.sum_product']
    rfl
  rw [hsum, hsq]
  simpa [Fintype.card_prod] using
    (univ_sum_sq_le_card_mul_sum_sq (fun p : ι × κ => f p.1 p.2))

private lemma double_univ_sum_abs_sq_le_cards_mul_sum_sq
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    (∑ i, ∑ j, |f i j|) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        ∑ i, ∑ j, f i j ^ 2 := by
  classical
  have hsum : (∑ i, ∑ j, |f i j|) = ∑ p : ι × κ, |f p.1 p.2| := by
    rw [← Finset.sum_product']
    rfl
  have hsq : (∑ i, ∑ j, f i j ^ 2) = ∑ p : ι × κ, f p.1 p.2 ^ 2 := by
    rw [← Finset.sum_product']
    rfl
  rw [hsum, hsq]
  simpa [Fintype.card_prod] using
    (univ_sum_abs_sq_le_card_mul_sum_sq (fun p : ι × κ => f p.1 p.2))

private lemma uniform_coeff_double_sum_sq_le_of_abs_le
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f N : ι → κ → ℝ) (B : ℝ)
    (h : ∀ i j, |f i j| ≤ B * N i j) :
    (∑ i, ∑ j, f i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 *
        ∑ i, ∑ j, (N i j) ^ 2 := by
  classical
  have h_abs : |∑ i, ∑ j, f i j| ≤ B * (∑ i, ∑ j, N i j) := by
    calc
      |∑ i, ∑ j, f i j| ≤ ∑ i, |∑ j, f i j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |f i j| :=
        Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, B * N i j :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
      _ = B * (∑ i, ∑ j, N i j) := by
        simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ j, f i j) ^ 2 = |∑ i, ∑ j, f i j| ^ 2 := (sq_abs _).symm
    _ ≤ (B * (∑ i, ∑ j, N i j)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    _ = B ^ 2 * (∑ i, ∑ j, N i j) ^ 2 := mul_pow _ _ 2
    _ ≤ B ^ 2 * ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        ∑ i, ∑ j, (N i j) ^ 2) :=
      mul_le_mul_of_nonneg_left (double_univ_sum_sq_le_cards_mul_sum_sq N)
        (sq_nonneg B)
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 *
        ∑ i, ∑ j, (N i j) ^ 2 := by ring

private lemma uniform_coeff_fin_double_sum_sq_le_const
    {n : ℕ} (f : Fin n → Fin n → ℝ) (B N : ℝ)
    (h : ∀ k l, |f k l| ≤ B * N) :
    (∑ k, ∑ l, f k l) ^ 2 ≤ (n : ℝ) ^ 4 * B ^ 2 * N ^ 2 := by
  classical
  calc
    (∑ k, ∑ l, f k l) ^ 2 ≤
        ((n : ℝ) * (n : ℝ)) * B ^ 2 * ((n : ℝ) * ((n : ℝ) * N ^ 2)) := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using uniform_coeff_double_sum_sq_le_of_abs_le f (fun _ _ => N) B h
    _ = (n : ℝ) ^ 4 * B ^ 2 * N ^ 2 := by ring

private lemma uniform_coeff_triple_sum_sq_le_of_abs_le
    {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (f : ι → κ → ν → ℝ) (N : ι → κ → ℝ) (B : ℝ)
    (h : ∀ i j m, |f i j m| ≤ B * N i j) :
    (∑ i, ∑ j, ∑ m, f i j m) ^ 2 ≤
      (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        (Fintype.card ν : ℝ) ^ 2 * B ^ 2 * ∑ i, ∑ j, (N i j) ^ 2 := by
  classical
  have h_inner : ∀ i j, |∑ m, f i j m| ≤ B * ((Fintype.card ν : ℝ) * N i j) := by
    intro i j
    calc
      |∑ m, f i j m| ≤ ∑ m, |f i j m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : ν, B * N i j := Finset.sum_le_sum (fun m _ => h i j m)
      _ = B * ((Fintype.card ν : ℝ) * N i j) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have h_double := uniform_coeff_double_sum_sq_le_of_abs_le
    (fun i j => ∑ m, f i j m) (fun i j => (Fintype.card ν : ℝ) * N i j) B h_inner
  simp only [mul_pow, ← Finset.mul_sum] at h_double
  calc
    (∑ i, ∑ j, ∑ m, f i j m) ^ 2 ≤
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B ^ 2 *
          ((Fintype.card ν : ℝ) ^ 2 * ∑ i, ∑ j, (N i j) ^ 2) := h_double
    _ = (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) *
        (Fintype.card ν : ℝ) ^ 2 * B ^ 2 * ∑ i, ∑ j, (N i j) ^ 2 := by ring

private lemma uniform_coeff_double_sum_single_le
    {ι κ : Type*} [Fintype ι] [Fintype κ] (H : ι → κ → ℝ)
    (hH : ∀ i j, 0 ≤ H i j) (i : ι) (j : κ) :
    H i j ≤ ∑ i', ∑ j', H i' j' := by
  classical
  exact (Finset.single_le_sum (fun j' _ => hH i j') (Finset.mem_univ j)).trans
    (Finset.single_le_sum
      (fun i' _ => Finset.sum_nonneg (fun j' _ => hH i' j')) (Finset.mem_univ i))

private lemma uniform_coeff_three_blocks_sq_le
    (a b c A B C S : ℝ)
    (ha : a ^ 2 ≤ A * S) (hb : b ^ 2 ≤ B * S) (hc : c ^ 2 ≤ C * S) :
    (a + b + c) ^ 2 ≤ 3 * (A + B + C) * S := by
  have h_sq : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    calc
      (a + b + c) ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2) -
          ((a - b) ^ 2 + (a - c) ^ 2 + (b - c) ^ 2) := by ring
      _ ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) :=
        sub_le_self _ (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  calc
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := h_sq
    _ ≤ 3 * (A * S + B * S + C * S) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) (by norm_num)
    _ = 3 * (A + B + C) * S := by ring

theorem rawTensorConnLap_chartα_coeffs_uniform_bound_on_pouTsupport_T0_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (idx : Fin r → Fin (Module.finrank ℝ E))
    (jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ (b : M),
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            chartLeviCivitaGoodSet (I := I) α →
          (tensorChartComponentRaw (I := I) (M := M) g r s
              (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤
            K * (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
                  ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
                    ((‖iteratedFDeriv ℝ 2
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T₀ α Idx' Jdx'))
                        ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                    (‖fderiv ℝ
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T₀ α Idx' Jdx'))
                        ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                    (chartPushedRaw I α
                       (tensorChartComponentRaw (I := I) (M := M) g r s
                         T₀ α Idx' Jdx')
                       ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  have hn_def : n = Module.finrank ℝ E := rfl
  let cardI : ℕ := Fintype.card (Fin r → Fin (Module.finrank ℝ E))
  have hcardI_def : cardI = Fintype.card (Fin r → Fin (Module.finrank ℝ E)) := rfl
  let cardJ : ℕ := Fintype.card (Fin s → Fin (Module.finrank ℝ E))
  have hcardJ_def : cardJ = Fintype.card (Fin s → Fin (Module.finrank ℝ E)) := rfl
  set K_set : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
    with hK_set_def
  have hK_compact : IsCompact K_set :=
    pouTsupport_image_isCompact (I := I) (M := M) α
  have hK_sub : K_set ⊆ chartTargetEuclid (I := I) (M := M) α :=
    pouTsupport_image_subset_chartTargetEuclid (I := I) (M := M) α
  obtain ⟨C_2, C_1, C_0, hC2_cd, hC1_cd, hC0_cd, hformula⟩ :=
    rawTensorConnLap_chartα_raw_eq_T₀_linear_formula
      (I := I) (M := M) g r s α idx jdx
  have h_each_C2 : ∀ kl : Fin n × Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K_set, |C_2 kl.1 kl.2 y| ≤ C := by
    intro kl
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (hC2_cd kl.1 kl.2)
  choose C2_fn hC2_fn_nn hC2_fn_bd using h_each_C2
  have h_each_C1 : ∀ (q : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) ×
    Fin n),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ K_set, |C_1 q.1 q.2.1 q.2.2 y| ≤ C := by
    intro q
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (hC1_cd q.1 q.2.1 q.2.2)
  choose C1_fn hC1_fn_nn hC1_fn_bd using h_each_C1
  have h_each_C0 : ∀ (p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ K_set, |C_0 p.1 p.2 y| ≤ C := by
    intro p
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (hC0_cd p.1 p.2)
  choose C0_fn hC0_fn_nn hC0_fn_bd using h_each_C0
  set B2 : ℝ :=
    (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty C2_fn
    with hB2_def
  have hB2_nn : 0 ≤ B2 := by
    rcases Finset.univ_nonempty (α := Fin n × Fin n) with ⟨kl₀, _⟩
    exact (hC2_fn_nn kl₀).trans
      (Finset.le_sup'_of_le C2_fn (Finset.mem_univ kl₀) (le_refl _))
  have hB2_bd : ∀ k l : Fin n, ∀ y ∈ K_set, |C_2 k l y| ≤ B2 := by
    intro k l y hy
    have h := hC2_fn_bd ⟨k, l⟩ y hy
    exact h.trans
      (Finset.le_sup'_of_le C2_fn (Finset.mem_univ (⟨k, l⟩ : Fin n × Fin n))
        (le_refl _))
  set B1 : ℝ :=
    ((Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))
      × Fin n))).sup'
      Finset.univ_nonempty C1_fn
    with hB1_def
  have hB1_nn : 0 ≤ B1 := by
    rcases Finset.univ_nonempty
      (α := (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) × Fin n) with
        ⟨q₀, _⟩
    exact (hC1_fn_nn q₀).trans
      (Finset.le_sup'_of_le C1_fn (Finset.mem_univ q₀) (le_refl _))
  have hB1_bd : ∀ (I' : Fin r → Fin (Module.finrank ℝ E)) (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin n),
      ∀ y ∈ K_set, |C_1 I' J' m y| ≤ B1 := by
    intro I' J' m y hy
    have h := hC1_fn_bd ⟨I', J', m⟩ y hy
    exact h.trans
      (Finset.le_sup'_of_le C1_fn
        (Finset.mem_univ (⟨I', J', m⟩ :
          (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) × Fin n))
            (le_refl _))
  set B0 : ℝ :=
    ((Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))))).sup'
      Finset.univ_nonempty C0_fn
    with hB0_def
  have hB0_nn : 0 ≤ B0 := by
    rcases Finset.univ_nonempty
      (α := (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))) with ⟨p₀, _⟩
    exact (hC0_fn_nn p₀).trans
      (Finset.le_sup'_of_le C0_fn (Finset.mem_univ p₀) (le_refl _))
  have hB0_bd : ∀ (I' : Fin r → Fin (Module.finrank ℝ E)) (J' : Fin s → Fin (Module.finrank ℝ E)),
      ∀ y ∈ K_set, |C_0 I' J' y| ≤ B0 := by
    intro I' J' y hy
    have h := hC0_fn_bd ⟨I', J'⟩ y hy
    exact h.trans
      (Finset.le_sup'_of_le C0_fn
        (Finset.mem_univ (⟨I', J'⟩ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))))
        (le_refl _))
  refine ⟨3 * ((n : ℝ) ^ 4 * B2 ^ 2 +
      (cardI : ℝ) * (cardJ : ℝ) * (n : ℝ) ^ 2 * B1 ^ 2 +
      (cardI : ℝ) * (cardJ : ℝ) * B0 ^ 2),
    mul_nonneg (by norm_num)
      (add_nonneg
        (add_nonneg
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (sq_nonneg B2))
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg cardI) (Nat.cast_nonneg cardJ))
              (sq_nonneg (n : ℝ)))
            (sq_nonneg B1)))
        (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg cardI) (Nat.cast_nonneg cardJ))
          (sq_nonneg B0))), ?_⟩
  intro T₀ b hb_inter
  have hidentity := hformula T₀ hb_inter
  set y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (toEuclidean (E := E)) ((extChartAt I α) b) with hy_def
  have hb_tsupp : b ∈ tsupport (fun x : M =>
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) := hb_inter.1
  have hy_K : y ∈ K_set := ⟨b, hb_tsupp, rfl⟩
  have hy_target : y ∈ chartTargetEuclid (I := I) (M := M) α := hK_sub hy_K
  have h_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hy_mem_nhds : (chartTargetEuclid (I := I) (M := M) α) ∈ nhds y :=
    h_open.mem_nhds hy_target
  set lhs : ℝ := tensorChartComponentRaw (I := I) (M := M) g r s
      (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b with hlhs_def
  set Block2 : ℝ := ∑ k : Fin n, ∑ l : Fin n,
      C_2 k l y *
        euclidPartial (E := E) l
          (euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx)))
          y
    with hBlock2_def
  set Block1 : ℝ := ∑ I' : Fin r → Fin (Module.finrank ℝ E), ∑ J' : Fin s → Fin
    (Module.finrank ℝ E), ∑ m : Fin n,
      C_1 I' J' m y *
        euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J'))
          y
    with hBlock1_def
  set Block0 : ℝ := ∑ I' : Fin r → Fin (Module.finrank ℝ E), ∑ J' : Fin s → Fin
    (Module.finrank ℝ E),
      C_0 I' J' y *
        chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y
    with hBlock0_def
  have h_lhs_eq : lhs = Block2 + Block1 + Block0 := by
    simp only [hlhs_def, hBlock2_def, hBlock1_def, hBlock0_def, hy_def]
    exact hidentity
  set N_iter : (Fin r → Fin (Module.finrank ℝ E)) → (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' =>
      ‖iteratedFDeriv ℝ 2
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y‖
    with hN_iter_def
  set N_fd : (Fin r → Fin (Module.finrank ℝ E)) → (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' =>
      ‖fderiv ℝ (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y‖
    with hN_fd_def
  set R0 : (Fin r → Fin (Module.finrank ℝ E)) → (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' => chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J') y
    with hR0_def
  set H : (Fin r → Fin (Module.finrank ℝ E)) → (Fin s → Fin (Module.finrank ℝ E)) → ℝ :=
    fun I' J' => (N_iter I' J') ^ 2 + (N_fd I' J') ^ 2 + (R0 I' J') ^ 2
    with hH_def
  have hH_nn : ∀ I' J', 0 ≤ H I' J' := by
    intro I' J'
    have h1 : 0 ≤ (N_iter I' J') ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (N_fd I' J') ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (R0 I' J') ^ 2 := sq_nonneg _
    have h12 : 0 ≤ (N_iter I' J') ^ 2 + (N_fd I' J') ^ 2 :=
      add_nonneg h1 h2
    exact add_nonneg h12 h3
  set BigSum : ℝ := ∑ I' : Fin r → Fin (Module.finrank ℝ E), ∑ J' : Fin s → Fin
    (Module.finrank ℝ E), H I' J'
    with hBigSum_def
  have hBigSum_nn : 0 ≤ BigSum :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hH_nn _ _))
  have h_chartPushed_cd_at_2 : ∀ (I' : Fin r → Fin (Module.finrank ℝ E))
    (J' : Fin s → Fin (Module.finrank ℝ E)),
      ContDiffAt ℝ 2 (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y := by
    intro I' J'
    have h_inf : ContDiffAt ℝ ∞ (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y :=
      (chartPushedRaw_tensorChartComponentRaw_contDiffOn
        (I := I) (M := M) g r s T₀ α I' J').contDiffAt hy_mem_nhds
    apply h_inf.of_le
    decide
  set f_ij : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx)
    with hf_ij_def
  have h_iter_dom : ‖iteratedFDeriv ℝ 2 f_ij y‖ ^ 2 ≤ BigSum := by
    have h_le_H : (N_iter idx jdx) ^ 2 ≤ H idx jdx :=
      (le_add_of_nonneg_right (sq_nonneg (N_fd idx jdx))).trans
        (le_add_of_nonneg_right (sq_nonneg (R0 idx jdx)))
    exact h_le_H.trans (uniform_coeff_double_sum_single_le H hH_nn idx jdx)
  have h_fd_dom : (∑ I', ∑ J', (N_fd I' J') ^ 2) ≤ BigSum := by
    refine Finset.sum_le_sum (fun I' _ => Finset.sum_le_sum (fun J' _ => ?_))
    exact (le_add_of_nonneg_left (sq_nonneg (N_iter I' J'))).trans
      (le_add_of_nonneg_right (sq_nonneg (R0 I' J')))
  have h_raw_dom : (∑ I', ∑ J', (R0 I' J') ^ 2) ≤ BigSum := by
    refine Finset.sum_le_sum (fun I' _ => Finset.sum_le_sum (fun J' _ => ?_))
    exact le_add_of_nonneg_left
      (add_nonneg (sq_nonneg (N_iter I' J')) (sq_nonneg (N_fd I' J')))
  have h_Block2_BigSum : Block2 ^ 2 ≤ (n : ℝ) ^ 4 * B2 ^ 2 * BigSum := by
    have h_each : ∀ k l : Fin n,
        |C_2 k l y * euclidPartial (E := E) l (euclidPartial (E := E) k f_ij) y| ≤
          B2 * ‖iteratedFDeriv ℝ 2 f_ij y‖ := by
      intro k l
      have h_sq : (euclidPartial (E := E) l (euclidPartial (E := E) k f_ij) y) ^ 2 ≤
          ‖iteratedFDeriv ℝ 2 f_ij y‖ ^ 2 :=
        euclidPartial_sq_le_iteratedFDeriv_two_sq (h_chartPushed_cd_at_2 idx jdx) k l
      have h_abs : |euclidPartial (E := E) l (euclidPartial (E := E) k f_ij) y| ≤
          ‖iteratedFDeriv ℝ 2 f_ij y‖ :=
        (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using h_sq) (norm_nonneg _)).2
      rw [abs_mul]
      exact mul_le_mul (hB2_bd k l y hy_K) h_abs (abs_nonneg _) hB2_nn
    have h_block : Block2 ^ 2 ≤ (n : ℝ) ^ 4 * B2 ^ 2 *
        ‖iteratedFDeriv ℝ 2 f_ij y‖ ^ 2 :=
      uniform_coeff_fin_double_sum_sq_le_const
        (fun k l => C_2 k l y *
          euclidPartial (E := E) l (euclidPartial (E := E) k f_ij) y)
        B2 ‖iteratedFDeriv ℝ 2 f_ij y‖ h_each
    exact h_block.trans (mul_le_mul_of_nonneg_left h_iter_dom
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (sq_nonneg B2)))
  have h_Block1_BigSum : Block1 ^ 2 ≤
      (cardI : ℝ) * (cardJ : ℝ) * (n : ℝ) ^ 2 * B1 ^ 2 * BigSum := by
    have h_each : ∀ (I' : Fin r → Fin (Module.finrank ℝ E))
        (J' : Fin s → Fin (Module.finrank ℝ E)) (m : Fin n),
        |C_1 I' J' m y * euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y| ≤
          B1 * N_fd I' J' := by
      intro I' J' m
      have h_sq : (euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y) ^ 2 ≤
          (N_fd I' J') ^ 2 := euclidPartial_sq_le_fderiv_sq m
      have h_abs : |euclidPartial (E := E) m
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y| ≤
          N_fd I' J' :=
        (abs_le_of_sq_le_sq' (by simpa only [sq_abs] using h_sq) (norm_nonneg _)).2
      rw [abs_mul]
      exact mul_le_mul (hB1_bd I' J' m y hy_K) h_abs (abs_nonneg _) hB1_nn
    have h_block : Block1 ^ 2 ≤
        (cardI : ℝ) * (cardJ : ℝ) * (n : ℝ) ^ 2 * B1 ^ 2 *
          (∑ I', ∑ J', (N_fd I' J') ^ 2) := by
      simpa only [Fintype.card_fin] using
        uniform_coeff_triple_sum_sq_le_of_abs_le
          (fun I' J' m => C_1 I' J' m y * euclidPartial (E := E) m
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y)
          N_fd B1 h_each
    exact h_block.trans (mul_le_mul_of_nonneg_left h_fd_dom
      (mul_nonneg
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg cardI) (Nat.cast_nonneg cardJ))
          (sq_nonneg (n : ℝ))) (sq_nonneg B1)))
  have h_Block0_BigSum : Block0 ^ 2 ≤
      (cardI : ℝ) * (cardJ : ℝ) * B0 ^ 2 * BigSum := by
    have h_each : ∀ (I' : Fin r → Fin (Module.finrank ℝ E))
        (J' : Fin s → Fin (Module.finrank ℝ E)),
        |C_0 I' J' y * R0 I' J'| ≤ B0 * |R0 I' J'| := by
      intro I' J'
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB0_bd I' J' y hy_K) (abs_nonneg _)
    have h_block : Block0 ^ 2 ≤ (cardI : ℝ) * (cardJ : ℝ) * B0 ^ 2 *
        (∑ I', ∑ J', (R0 I' J') ^ 2) := by
      simpa only [sq_abs] using uniform_coeff_double_sum_sq_le_of_abs_le
        (fun I' J' => C_0 I' J' y * R0 I' J') (fun I' J' => |R0 I' J'|) B0 h_each
    exact h_block.trans (mul_le_mul_of_nonneg_left h_raw_dom
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg cardI) (Nat.cast_nonneg cardJ))
        (sq_nonneg B0)))
  have h_final : lhs ^ 2 ≤
      3 * ((n : ℝ) ^ 4 * B2 ^ 2 +
        (cardI : ℝ) * (cardJ : ℝ) * (n : ℝ) ^ 2 * B1 ^ 2 +
        (cardI : ℝ) * (cardJ : ℝ) * B0 ^ 2) * BigSum := by
    rw [h_lhs_eq]
    exact uniform_coeff_three_blocks_sq_le _ _ _ _ _ _ _
      h_Block2_BigSum h_Block1_BigSum h_Block0_BigSum
  exact h_final

end Elliptic
end Analysis
end DifferentialGeometry

end

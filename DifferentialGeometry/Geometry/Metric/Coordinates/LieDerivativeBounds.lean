module

public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Basic
public import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Algebra

@[expose] public section

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Analysis.Calculus.PartialDerivative

namespace DifferentialGeometry.Geometry.Metric

open scoped ContDiff Manifold _root_.Topology BigOperators

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def chartLieComponentMatrix (g : SmoothRiemannianMetric I M)
    (V : Fin (Module.finrank ℝ E) → E → ℝ) (α : M)
    (i j : Fin (Module.finrank ℝ E)) (z : E) : ℝ :=
  (∑ k : Fin (Module.finrank ℝ E),
      V k z * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (Coordinates.chartGramOnE (I := I) g α i j) z)
  + (∑ k : Fin (Module.finrank ℝ E),
      Coordinates.chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) z)
  + (∑ k : Fin (Module.finrank ℝ E),
      Coordinates.chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) z)

private lemma abs_sum2_mul_le {n : ℕ} (A B C D : Fin n → ℝ)
    {CA CB CC CD : ℝ} (hCA : 0 ≤ CA) (hCC : 0 ≤ CC)
    (hA : ∀ k, |A k| ≤ CA) (hB : ∀ k, |B k| ≤ CB)
    (hC : ∀ k, |C k| ≤ CC) (hD : ∀ k, |D k| ≤ CD) :
    |∑ k, (A k * B k + C k * D k)| ≤ (n : ℝ) * (CA * CB + CC * CD) := by
  classical
  calc
    |∑ k, (A k * B k + C k * D k)| ≤
        ∑ k, |A k * B k + C k * D k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (CA * CB + CC * CD) := by
      refine Finset.sum_le_sum fun k _ => ?_
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul (hA k) (hB k) (abs_nonneg _) hCA)
        (mul_le_mul (hC k) (hD k) (abs_nonneg _) hCC)
    _ = (n : ℝ) * (CA * CB + CC * CD) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] in
private lemma gram_diffAt (g : SmoothRiemannianMetric I M) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (Coordinates.chartGramOnE (I := I) g α i j) y := by
  have h := (Coordinates.chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma gramD_diffAt (g : SmoothRiemannianMetric I M) (α : M)
    (d i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (Coordinates.chartGramOnE (I := I) g α i j)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((Coordinates.chartGramOnE_contDiffOn (I := I) g α i j).mono interior_subset) d
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLieComponentMatrix_abs_le_of_component_bounds
    (g : SmoothRiemannianMetric I M) (V : Fin (Module.finrank ℝ E) → E → ℝ)
    (α : M) (i j : Fin (Module.finrank ℝ E)) {y : E}
    {Q₀ Q₁ V₀ DV : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hV₀ : 0 ≤ V₀)
    (hgram : ∀ a c : Fin (Module.finrank ℝ E), |Coordinates.chartGramOnE (I := I) g α a c y| ≤ Q₀)
    (hdgram : ∀ m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (Coordinates.chartGramOnE (I := I) g α a c) y| ≤ Q₁)
    (hV : ∀ k : Fin (Module.finrank ℝ E), |V k y| ≤ V₀)
    (hdV : ∀ m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (V k) y| ≤ DV) :
    |chartLieComponentMatrix (I := I) g V α i j y| ≤
      (Module.finrank ℝ E : ℝ) * (V₀ * Q₁ + 2 * Q₀ * DV) := by
  classical
  have hsum_mul : ∀ {n : ℕ} (A B : Fin n → ℝ) {CA CB : ℝ},
      (0 : ℝ) ≤ CA →
      (∀ k, |A k| ≤ CA) → (∀ k, |B k| ≤ CB) →
      |∑ k, A k * B k| ≤ (n : ℝ) * (CA * CB) := by
    intro n A B CA CB hCA hA hB
    calc
      |∑ k, A k * B k| ≤ ∑ k, |A k * B k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, CA * CB := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hA k) (hB k) (abs_nonneg _) hCA
      _ = (n : ℝ) * (CA * CB) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := hsum_mul
    (fun k => V k y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
      (Coordinates.chartGramOnE (I := I) g α i j) y)
    (CA := V₀) (CB := Q₁) hV₀ hV (fun k => hdgram k i j)
  have h2 := hsum_mul
    (fun k => Coordinates.chartGramOnE (I := I) g α k j y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) y)
    (CA := Q₀) (CB := DV) hQ₀ (fun k => hgram k j) (fun k => hdV i k)
  have h3 := hsum_mul
    (fun k => Coordinates.chartGramOnE (I := I) g α i k y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) y)
    (CA := Q₀) (CB := DV) hQ₀ (fun k => hgram i k) (fun k => hdV j k)
  unfold chartLieComponentMatrix
  calc
    |_ + _ + _| ≤ (|_| + |_|) + |_| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Module.finrank ℝ E : ℝ) * (V₀ * Q₁) +
          (Module.finrank ℝ E : ℝ) * (Q₀ * DV) +
          (Module.finrank ℝ E : ℝ) * (Q₀ * DV) := by
      exact add_le_add (add_le_add h1 h2) h3
    _ = (Module.finrank ℝ E : ℝ) * (V₀ * Q₁ + 2 * Q₀ * DV) := by ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma partialDeriv_chartLieComponentMatrix
    (g : SmoothRiemannianMetric I M) (V : Fin (Module.finrank ℝ E) → E → ℝ)
    (α : M) (d i j : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (hVdiff : ∀ k, DifferentiableAt ℝ (V k) y)
    (hdVdiff : ∀ m k, DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (V k)) y) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (chartLieComponentMatrix (I := I) g V α i j) y =
      (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (V k) y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
              (Coordinates.chartGramOnE (I := I) g α i j) y +
          V k y * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
              (Coordinates.chartGramOnE (I := I) g α i j)) y))
      + (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (Coordinates.chartGramOnE (I := I) g α k j) y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) y +
          Coordinates.chartGramOnE (I := I) g α k j y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k)) y))
      + (∑ k : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (Coordinates.chartGramOnE (I := I) g α i k) y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) y +
          Coordinates.chartGramOnE (I := I) g α i k y *
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k)) y)) := by
  classical
  have hA : ∀ k, DifferentiableAt ℝ
      (fun z => V k z * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (Coordinates.chartGramOnE (I := I) g α i j) z) y := by
    intro k
    exact (hVdiff k).mul (gramD_diffAt (I := I) g α k i j hy)
  have hB : ∀ k, DifferentiableAt ℝ
      (fun z => Coordinates.chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) z) y := by
    intro k
    exact (gram_diffAt (I := I) g α k j hy).mul (hdVdiff i k)
  have hC : ∀ k, DifferentiableAt ℝ
      (fun z => Coordinates.chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) z) y := by
    intro k
    exact (gram_diffAt (I := I) g α i k hy).mul (hdVdiff j k)
  have hAsum : DifferentiableAt ℝ
      (fun z => ∑ k, V k z * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (Coordinates.chartGramOnE (I := I) g α i j) z) y :=
    DifferentiableAt.fun_sum fun k _ => hA k
  have hBsum : DifferentiableAt ℝ
      (fun z => ∑ k, Coordinates.chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) z) y :=
    DifferentiableAt.fun_sum fun k _ => hB k
  have hCsum : DifferentiableAt ℝ
      (fun z => ∑ k, Coordinates.chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) z) y :=
    DifferentiableAt.fun_sum fun k _ => hC k
  unfold chartLieComponentMatrix
  rw [partialDeriv_add (i := d)
      (fun z => (∑ k, V k z * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (Coordinates.chartGramOnE (I := I) g α i j) z) +
        ∑ k, Coordinates.chartGramOnE (I := I) g α k j z *
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) z)
      (fun z => ∑ k, Coordinates.chartGramOnE (I := I) g α i k z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) z)
      (hAsum.add hBsum) hCsum,
    partialDeriv_add (i := d)
      (fun z => ∑ k, V k z * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (Coordinates.chartGramOnE (I := I) g α i j) z)
      (fun z => ∑ k, Coordinates.chartGramOnE (I := I) g α k j z *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) z)
      hAsum hBsum,
    partialDeriv_sum (i := d) Finset.univ _ (fun k _ => hA k),
    partialDeriv_sum (i := d) Finset.univ _ (fun k _ => hB k),
    partialDeriv_sum (i := d) Finset.univ _ (fun k _ => hC k)]
  refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
  · refine congrArg₂ (fun a b : ℝ => a + b) ?_ ?_
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialDeriv_mul (i := d) (V k)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
          (Coordinates.chartGramOnE (I := I) g α i j)) (hVdiff k) (gramD_diffAt (I := I) g α k i j hy)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [partialDeriv_mul (i := d) (Coordinates.chartGramOnE (I := I) g α k j)
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k))
        (gram_diffAt (I := I) g α k j hy) (hdVdiff i k)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_mul (i := d) (Coordinates.chartGramOnE (I := I) g α i k)
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k))
      (gram_diffAt (I := I) g α i k hy) (hdVdiff j k)]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLieComponentMatrix_deriv_abs_le_of_component_bounds
    (g : SmoothRiemannianMetric I M) (V : Fin (Module.finrank ℝ E) → E → ℝ)
    (α : M) {y : E} (hy : y ∈ interior (extChartAt I α).target)
    (d i j : Fin (Module.finrank ℝ E))
    {Q₀ Q₁ Q₂ V₀ DV D2V : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁)
    (hV₀ : 0 ≤ V₀) (hDV : 0 ≤ DV)
    (hgram : ∀ a c, |Coordinates.chartGramOnE (I := I) g α a c y| ≤ Q₀)
    (hdgram : ∀ e a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (Coordinates.chartGramOnE (I := I) g α a c) y| ≤ Q₁)
    (hd2gram : ∀ e r a c, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r
        (Coordinates.chartGramOnE (I := I) g α a c)) y| ≤ Q₂)
    (hV : ∀ k, |V k y| ≤ V₀)
    (hdV : ∀ e k, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e (V k) y| ≤ DV)
    (hd2V : ∀ e r k, |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) r (V k)) y| ≤ D2V)
    (hVdiff : ∀ k, DifferentiableAt ℝ (V k) y)
    (hdVdiff : ∀ m k, DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (V k)) y) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (chartLieComponentMatrix (I := I) g V α i j) y| ≤
      (Module.finrank ℝ E : ℝ) * (3 * DV * Q₁ + V₀ * Q₂ + 2 * Q₀ * D2V) := by
  classical
  rw [partialDeriv_chartLieComponentMatrix (I := I) g V α d i j hy hVdiff hdVdiff]
  have h1 := abs_sum2_mul_le
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (V k) y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
      (Coordinates.chartGramOnE (I := I) g α i j) y)
    (fun k => V k y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k
        (Coordinates.chartGramOnE (I := I) g α i j)) y)
    (CA := DV) (CB := Q₁) (CC := V₀) (CD := Q₂) hDV hV₀
    (fun k => hdV d k) (fun k => hdgram k i j) hV (fun k => hd2gram d k i j)
  have h2 := abs_sum2_mul_le
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (Coordinates.chartGramOnE (I := I) g α k j) y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k) y)
    (fun k => Coordinates.chartGramOnE (I := I) g α k j y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (V k)) y)
    (CA := Q₁) (CB := DV) (CC := Q₀) (CD := D2V) hQ₁ hQ₀
    (fun k => hdgram d k j) (fun k => hdV i k) (fun k => hgram k j) (fun k => hd2V d i k)
  have h3 := abs_sum2_mul_le
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (Coordinates.chartGramOnE (I := I) g α i k) y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k) y)
    (fun k => Coordinates.chartGramOnE (I := I) g α i k y)
    (fun k => DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (V k)) y)
    (CA := Q₁) (CB := DV) (CC := Q₀) (CD := D2V) hQ₁ hQ₀
    (fun k => hdgram d i k) (fun k => hdV j k) (fun k => hgram i k) (fun k => hd2V d j k)
  calc
    |_ + _ + _| ≤ (|_| + |_|) + |_| := by
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (Module.finrank ℝ E : ℝ) * (DV * Q₁ + V₀ * Q₂) +
          (Module.finrank ℝ E : ℝ) * (Q₁ * DV + Q₀ * D2V) +
          (Module.finrank ℝ E : ℝ) * (Q₁ * DV + Q₀ * D2V) :=
      add_le_add (add_le_add h1 h2) h3
    _ = (Module.finrank ℝ E : ℝ) * (3 * DV * Q₁ + V₀ * Q₂ + 2 * Q₀ * D2V) := by ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartCoeffOnE_diffAt (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α W k) y := by
  have h := (DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeffOnE_contDiffOn
    (I := I) α W k).mono interior_subset
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartCoeffOnE_D_diffAt (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (m k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α W k)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeffOnE_contDiffOn (I := I) α W k).mono interior_subset) m
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartLieDerivMetricMatrix_abs_le_of_component_bounds
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    {Q₀ Q₁ Q₂ V₀ DV D2V : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁)
    (hV₀ : 0 ≤ V₀) (hDV : 0 ≤ DV)
    (hgram : ∀ a c : Fin (Module.finrank ℝ E),
      |Coordinates.chartGramOnE (I := I) g α a c y| ≤ Q₀)
    (hdgram : ∀ m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (Coordinates.chartGramOnE (I := I) g α a c) y| ≤ Q₁)
    (hd2gram : ∀ d m a c : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (Coordinates.chartGramOnE (I := I) g α a c)) y| ≤ Q₂)
    (hW : ∀ k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α W k y| ≤ V₀)
    (hdW : ∀ m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α W k) y| ≤ DV)
    (hd2W : ∀ d m k : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m
          (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α W k)) y| ≤ D2V) :
    (∀ i j : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix (I := I) g W α i j
        ((extChartAt I α).symm y)| ≤
        (Module.finrank ℝ E : ℝ) * (V₀ * Q₁ + 2 * Q₀ * DV)) ∧
    (∀ d i j : Fin (Module.finrank ℝ E),
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (fun z => DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix (I := I) g W α i j
          ((extChartAt I α).symm z)) y| ≤
        (Module.finrank ℝ E : ℝ) * (3 * DV * Q₁ + V₀ * Q₂ + 2 * Q₀ * D2V)) := by
  classical
  let V : Fin (Module.finrank ℝ E) → E → ℝ :=
    fun k => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α W k
  have hF : ∀ i j : Fin (Module.finrank ℝ E),
      (fun z => DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix (I := I) g W α i j
        ((extChartAt I α).symm z)) =ᶠ[𝓝 y] chartLieComponentMatrix (I := I) g V α i j := by
    intro i j
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    have hz_target : z ∈ (extChartAt I α).target := interior_subset hz
    simp only [DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix_def,
      chartLieComponentMatrix, V, DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE,
      Coordinates.chartGramOnE_def, (extChartAt I α).right_inv hz_target]
  constructor
  · intro i j
    have hpt : DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix (I := I) g W α i j
        ((extChartAt I α).symm y) = chartLieComponentMatrix (I := I) g V α i j y := by
      have hz_target : y ∈ (extChartAt I α).target := interior_subset hy
      simp only [DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix_def,
        chartLieComponentMatrix, V, DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE,
        Coordinates.chartGramOnE_def, (extChartAt I α).right_inv hz_target]
    rw [hpt]
    exact chartLieComponentMatrix_abs_le_of_component_bounds (I := I) g V α i j hQ₀ hV₀
      hgram hdgram hW hdW
  · intro d i j
    change |fderiv ℝ (fun z => DifferentialGeometry.Geometry.Metric.LieDerivative.chartLieDerivMetricMatrix (I := I) g W α i j
      ((extChartAt I α).symm z)) y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) d)| ≤ _
    rw [(hF i j).fderiv_eq]
    exact chartLieComponentMatrix_deriv_abs_le_of_component_bounds (I := I) g V α hy d i j
      hQ₀ hQ₁ hV₀ hDV hgram hdgram hd2gram hW hdW hd2W
      (fun k => chartCoeffOnE_diffAt (I := I) W α k hy)
      (fun m k => chartCoeffOnE_D_diffAt (I := I) W α m k hy)

end DifferentialGeometry.Geometry.Metric

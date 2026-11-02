import DifferentialGeometry.Analysis.Calculus.PartialDerivative.Iterated
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.InverseGram
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Christoffel.Perturbation
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.InverseGram.SecondDerivative
import DifferentialGeometry.Geometry.Connection.ChartBridge.Connection.ChristoffelSecondDerivative

open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open scoped ContDiff Manifold Topology BigOperators
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.RicciFlow.DeTurck.RicciLinearization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketSecondDeriv_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) (y : E) {Q : ℝ}
    (hQ : ∀ d m c a b, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) c (chartGramOnE (I := I) g α a b))) y| ≤ Q)
    (d m i j l : Fin (Module.finrank ℝ E)) :
    |chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y| ≤ 3 * Q := by
  exact DifferentialGeometry.Geometry.Connection.chartChristoffelBracketSecondDeriv_abs_le
    (I := I) (M := M) g α y hQ d m i j l

omit [NeZero (Module.finrank ℝ E)] in
theorem chartChristoffelBracketSecondDeriv_sub_abs_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (d m i j l : Fin (Module.finrank ℝ E)) :
    |chartChristoffelBracketSecondDeriv (I := I) g₁ α d m i j l y -
        chartChristoffelBracketSecondDeriv (I := I) g₂ α d m i j l y| ≤
      3 * DifferentialGeometry.Tensor.Coordinates.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  exact DifferentialGeometry.Geometry.Connection.chartChristoffelBracketSecondDeriv_sub_abs_le
    (I := I) (M := M) g₁ g₂ α y d m i j l

lemma abs_mul_sub_mul_le
    {a₁ a₂ b₁ b₂ A B Cₐ Cb J : ℝ}
    (hA_nn : 0 ≤ A) (hCa_nn : 0 ≤ Cₐ) (hJ_nn : 0 ≤ J)
    (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ B)
    (ha : |a₁ - a₂| ≤ Cₐ * J) (hb : |b₁ - b₂| ≤ Cb * J) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Cₐ * B + A * Cb) * J := by
  exact DifferentialGeometry.Analysis.Calculus.abs_mul_sub_mul_le hA_nn hCa_nn hJ_nn ha₂ hb₁ ha hb

omit [NeZero (Module.finrank ℝ E)] in
private lemma invD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma inv_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartInvGramOnE (I := I) g α a b) y := by
  have h := (chartInvGramOnE_contDiffOn (I := I) g α a b).mono interior_subset
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
lemma differentiableAt_partialDeriv_chartGramOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    (m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a b)) y := by
  have h := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  exact (h.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma gramD2_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m a b : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g α a b))) y := by
  have h1 := partialDeriv_contDiffOn_of_isOpen isOpen_interior
    ((chartGramOnE_contDiffOn (I := I) g α a b).mono interior_subset) m
  have h2 := partialDeriv_contDiffOn_of_isOpen isOpen_interior h1 d
  exact (h2.contDiffAt (isOpen_interior.mem_nhds hy)).differentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] in
private lemma bracketD_diffAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentiableAt ℝ (chartChristoffelBracketDeriv (I := I) g α m i j l) y := by
  exact ((gramD2_diffAt (I := I) g α m i l j hy).add
    (gramD2_diffAt (I := I) g α m j l i hy)).sub
      (gramD2_diffAt (I := I) g α m l i j hy)

omit [NeZero (Module.finrank ℝ E)] in
lemma partial_chartChristoffelBracketDeriv
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m i j l : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartChristoffelBracketDeriv (I := I) g α m i j l) y =
      chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y := by
  exact DifferentialGeometry.Geometry.Connection.partial_chartChristoffelBracketDeriv
    (I := I) (M := M) g α d m i j l hy

omit [NeZero (Module.finrank ℝ E)] in
theorem partial2_christ_eq
    (g : SmoothRiemannianMetric I M) (α : M)
    (d m i j k : Fin (Module.finrank ℝ E)) {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α i j k)) y =
      (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l)) y *
            chartChristoffelBracket (I := I) g α i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α d i j l y +
          DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d (chartInvGramOnE (I := I) g α k l) y *
            chartChristoffelBracketDeriv (I := I) g α m i j l y +
          chartInvGramOnE (I := I) g α k l y *
            chartChristoffelBracketSecondDeriv (I := I) g α d m i j l y) := by
  exact DifferentialGeometry.Geometry.Connection.partialDeriv2_chartChristoffel_eq
    (I := I) (M := M) g α d m i j k hy

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_sub_le
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m i j k : Fin (Module.finrank ℝ E))
    {M_b D T Q₁ Q₂ Q₃ Cinv CD CT : ℝ}
    (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hCinv_nn : 0 ≤ Cinv) (hCD_nn : 0 ≤ CD) (hCT_nn : 0 ≤ CT)
    (hMb₂ : ∀ a c, |chartInvGramOnE (I := I) g₂ α a c y| ≤ M_b)
    (hD₂ : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g₂ α a c) y| ≤ D)
    (hT₂ : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤ T)
    (hQ₁ : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartGramOnE (I := I) g₁ α a c) y| ≤ Q₁)
    (hQ₂ : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartGramOnE (I := I) g₁ α a c)) y| ≤ Q₂)
    (hQ₃ : ∀ e r s a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) s (chartGramOnE (I := I) g₁ α a c))) y| ≤ Q₃)
    (hInv : ∀ a c, |chartInvGramOnE (I := I) g₁ α a c y -
      chartInvGramOnE (I := I) g₂ α a c y| ≤
        Cinv * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD : ∀ e a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) g₁ α a c) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e (chartInvGramOnE (I := I) g₂ α a c) y| ≤
        CD * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y)
    (hInvD2 : ∀ e r a c, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₁ α a c)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g₂ α a c)) y| ≤
        CT * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₁ α i j k)) y -
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g₂ α i j k)) y| ≤
      (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
        ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
          (Cinv * (3 * Q₃) + 3 * M_b)) *
        DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  exact chartChristoffel_second_derivative_sub_abs_le (I := I) (M := M) g₁ g₂ α hy d m i j k hMb_nn hD_nn hT_nn hCinv_nn hCD_nn hCT_nn hMb₂ hD₂ hT₂ hQ₁ hQ₂ hQ₃ hInv hInvD hInvD2

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_abs_le
    (g : SmoothRiemannianMetric I M) (α : M) {y : E}
    (hy : y ∈ interior (extChartAt I α).target)
    (d m i j k : Fin (Module.finrank ℝ E))
    {M_b D T P R U : ℝ} (hMb_nn : 0 ≤ M_b) (hD_nn : 0 ≤ D) (hT_nn : 0 ≤ T)
    (hMb : ∀ l, |chartInvGramOnE (I := I) g α k l y| ≤ M_b)
    (hD : ∀ e l, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (chartInvGramOnE (I := I) g α k l) y| ≤ D)
    (hT : ∀ e r l, |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r (chartInvGramOnE (I := I) g α k l)) y| ≤ T)
    (hP : ∀ l, |chartChristoffelBracket (I := I) g α i j l y| ≤ P)
    (hR : ∀ e l, |chartChristoffelBracketDeriv (I := I) g α e i j l y| ≤ R)
    (hU : ∀ e r l, |chartChristoffelBracketSecondDeriv (I := I) g α e r i j l y| ≤ U) :
    |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
      (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartChristoffel (I := I) g α i j k)) y| ≤
        (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
          (T * P + 2 * D * R + M_b * U) := by
  exact chartChristoffel_second_derivative_abs_le (I := I) (M := M) g α hy d m i j k hMb_nn hD_nn hT_nn hMb hD hT hP hR hU

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_pou_bnd
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ Q₃ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m i j l : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartChristoffel (I := I) (gSeq k) α i j l)) (extChartAt I α b)| ≤ C := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q₁
  let T : ℝ := 2 * (Module.finrank ℝ E : ℝ) ^ 4 * (M_b ^ 3 * Q₁ ^ 2) +
    (Module.finrank ℝ E : ℝ) ^ 2 * (M_b ^ 2 * Q₂)
  let P : ℝ := 3 * Q₁
  let R : ℝ := 3 * Q₂
  let U : ℝ := 3 * Q₃
  let C : ℝ := (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
    (T * P + 2 * D * R + M_b * U)
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have hC_nn : 0 ≤ C := by dsimp [C, T, D, P, R, U]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro α hα k b hb d m i j l
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMbOnE : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k b hb a c
  have hDOnE : ∀ e a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    exact invGramD_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hMbOnE
      (hQ₁ α hα k b hb) e a c
  have hTOnE : ∀ e r a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    exact invGramD2_abs_le (I := I) (M := M) (gSeq k) α hy hM_b.le hQ₁_nn
      hMbOnE (hQ₁ α hα k b hb) (hQ₂ α hα k b hb) e r a c
  have hPOnE : ∀ r,
      |chartChristoffelBracket (I := I) (gSeq k) α i j r (extChartAt I α b)| ≤ P := by
    intro r
    exact chartChristoffelBracket_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₁ α hα k b hb) i j r
  have hROnE : ∀ e r,
      |chartChristoffelBracketDeriv (I := I) (gSeq k) α e i j r (extChartAt I α b)| ≤ R := by
    intro e r
    exact chartChristoffelBracketDeriv_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₂ α hα k b hb) e i j r
  have hUOnE : ∀ e r a,
      |chartChristoffelBracketSecondDeriv (I := I) (gSeq k) α e r i j a (extChartAt I α b)| ≤ U := by
    intro e r a
    exact chartChristoffelBracketSecondDeriv_abs_le (I := I) (M := M) (gSeq k) α (extChartAt I α b)
      (hQ₃ α hα k b hb) e r i j a
  exact christD2_abs_le (I := I) (M := M) (gSeq k) α hy d m i j l hM_b.le hD_nn hT_nn
    (fun a => hMbOnE l a) (fun e a => hDOnE e l a) (fun e r a => hTOnE e r l a)
    hPOnE hROnE hUOnE

omit [NeZero (Module.finrank ℝ E)] in
theorem christD2_pou_lip
    [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v)
    (Q₁ Q₂ Q₃ : ℝ) (hQ₁_nn : 0 ≤ Q₁) (hQ₂_nn : 0 ≤ Q₂) (hQ₃_nn : 0 ≤ Q₃)
    (hQ₁ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) (gSeq k) α a c)
              (extChartAt I α b)| ≤ Q₁)
    (hQ₂ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
              (chartGramOnE (I := I) (gSeq k) α a c)) (extChartAt I α b)| ≤ Q₂)
    (hQ₃ : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ e d m a c : Fin (Module.finrank ℝ E),
          |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
            (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
              (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                (chartGramOnE (I := I) (gSeq k) α a c))) (extChartAt I α b)| ≤ Q₃) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ d m i j l : Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                  (chartChristoffel (I := I) (gSeq k₁) α i j l)) (extChartAt I α b) -
              DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
                (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) m
                  (chartChristoffel (I := I) (gSeq k₂) α i j l)) (extChartAt I α b)| ≤
              C * DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum (I := I) (M := M)
                (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
  classical
  obtain ⟨M_b, hM_b, hMb⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.chartInvGram_pou_bnd
      (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨Cinv, hCinv, hInvLip⟩ :=
    chartInvGram_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨CD, hCD, hInvDLip⟩ :=
    invGramD_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv Q₁ hQ₁_nn hQ₁
  obtain ⟨T, hT_nn, hT⟩ :=
    invGramD2_pou_bnd (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  obtain ⟨CT, hCT, hInvD2Lip⟩ :=
    invGramD2_pou_lip (I := I) (M := M) gBase gSeq Λ hΛ hequiv
      Q₁ Q₂ hQ₁_nn hQ₂_nn hQ₁ hQ₂
  let D : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * M_b ^ 2 * Q₁
  let C₀ : ℝ := (1 / 2 : ℝ) * (Module.finrank ℝ E : ℝ) *
    ((CT * (3 * Q₁) + 3 * T) + 2 * (CD * (3 * Q₂) + 3 * D) +
      (Cinv * (3 * Q₃) + 3 * M_b))
  let C : ℝ := C₀ + 1
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  have hC_pos : 0 < C := by
    dsimp [C, C₀, D]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k₁ k₂ b hb d m i j l
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.pouTsupport_subset_baseSet
      (I := I) (M := M) α hb
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I),
      ← trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hb_base
  have hy : extChartAt I α b ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hb_source)
  have hleft : (extChartAt I α).symm (extChartAt I α b) = b :=
    (extChartAt I α).left_inv hb_source
  have hMb₂ : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤ M_b := by
    intro a c
    rw [chartInvGramOnE_def, hleft]
    exact hMb α hα k₂ b hb a c
  have hD₂ : ∀ e a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤ D := by
    intro e a c
    exact invGramD_abs_le (I := I) (M := M) (gSeq k₂) α hy hM_b.le hMb₂
      (hQ₁ α hα k₂ b hb) e a c
  have hT₂ : ∀ e r a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
        (DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) r
          (chartInvGramOnE (I := I) (gSeq k₂) α a c)) (extChartAt I α b)| ≤ T := by
    intro e r a c
    exact hT α hα k₂ b hb e r a c
  have hInv : ∀ a c,
      |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro a c
    have hpt : |chartInvGramOnE (I := I) (gSeq k₁) α a c (extChartAt I α b) -
        chartInvGramOnE (I := I) (gSeq k₂) α a c (extChartAt I α b)| ≤
          Cinv * DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α b := by
      rw [chartInvGramOnE_def, chartInvGramOnE_def, hleft]
      exact hInvLip α hα k₁ k₂ b hb a c
    have hle := (DifferentialGeometry.Tensor.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)).trans
        (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b))
    rw [hleft] at hle
    exact hpt.trans (mul_le_mul_of_nonneg_left hle hCinv.le)
  have hInvD : ∀ e a c,
      |DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₁) α a c) (extChartAt I α b) -
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) e
          (chartInvGramOnE (I := I) (gSeq k₂) α a c) (extChartAt I α b)| ≤
          CD * DifferentialGeometry.Tensor.Coordinates.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) := by
    intro e a c
    exact (hInvDLip α hα k₁ k₂ b hb e a c).trans
      (mul_le_mul_of_nonneg_left
        (DifferentialGeometry.Tensor.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M)
          (gSeq k₁) (gSeq k₂) α (extChartAt I α b)) hCD.le)
  have hpoint := christD2_sub_le
    (I := I) (M := M) (gSeq k₁) (gSeq k₂) α hy d m i j l
      hM_b.le hD_nn hT_nn hCinv.le hCD.le hCT.le hMb₂ hD₂ hT₂
      (hQ₁ α hα k₁ b hb) (hQ₂ α hα k₁ b hb) (hQ₃ α hα k₁ b hb)
      hInv hInvD (hInvD2Lip α hα k₁ k₂ b hb)
  exact hpoint.trans (mul_le_mul_of_nonneg_right (by dsimp [C, C₀]; linarith)
    (DifferentialGeometry.Tensor.Coordinates.chartMetricJet3DiffSum_nonneg (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b)))

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

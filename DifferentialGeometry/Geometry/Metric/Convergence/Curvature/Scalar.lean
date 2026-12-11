module

public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.CoordinateBounds
public import DifferentialGeometry.Geometry.Curvature.Bounds.Supremum
public import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction
public import DifferentialGeometry.Geometry.Neck.StandardCap.DerivativeBounds
public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature

section JetBounds

open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Connection
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
variable [T2Space M'] [BoundarylessManifold I M']

omit [T2Space M'] [BoundarylessManifold I M'] in
private theorem exists_orthoFrame_finrank (g : SmoothRiemannianMetric I M') (z : M') :
    ∃ B : Fin (Module.finrank ℝ E) → TangentSpace I z,
      ∀ i j : Fin (Module.finrank ℝ E),
        g.inner z (B i) (B j) = if i = j then (1 : ℝ) else 0 := by
  classical
  obtain ⟨b0, hb0⟩ := exists_orthonormal_basis (I := I) g z
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (TangentSpace I z) := rfl
  refine ⟨fun i => b0 (Fin.cast hdim i), fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa only [ite_eq_left rfl] using hb0 (Fin.cast hdim i) (Fin.cast hdim i)
  · have hcast : Fin.cast hdim i ≠ Fin.cast hdim j := by
      intro hh
      apply hij
      apply Fin.ext
      exact congrArg Fin.val hh
    simpa only [ite_eq_right hij, ite_eq_right hcast] using hb0 (Fin.cast hdim i) (Fin.cast hdim j)

theorem abs_ricciTensor_le_of_riemannOp_le
    (g : SmoothRiemannianMetric I M') {z : M'} {Kr : ℝ}
    (hKr : ∀ a b c : TangentSpace I z,
      Real.sqrt (g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z a b c)
          (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z a b c)) ≤
        Kr * Real.sqrt (g.inner z a a) * Real.sqrt (g.inner z b b) *
          Real.sqrt (g.inner z c c))
    (v w : TangentSpace I z) :
    |Curvature.ricciTensor (I := I) g z v w| ≤
      (Module.finrank ℝ E : ℝ) * Kr * Real.sqrt (g.inner z v v) *
        Real.sqrt (g.inner z w w) := by
  classical
  obtain ⟨B, hB⟩ := exists_orthoFrame_finrank (I := I) g z
  have hBii : ∀ i, g.inner z (B i) (B i) = 1 := by
    intro i
    rw [hB i i, ite_eq_left rfl]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      |g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w) (B i)| ≤
        Kr * Real.sqrt (g.inner z v v) * Real.sqrt (g.inner z w w) := by
    intro i
    have hbnd := hKr (B i) v w
    rw [hBii i, Real.sqrt_one, mul_one] at hbnd
    calc |g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w) (B i)|
        ≤ Real.sqrt (g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w)
              (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w)) *
            Real.sqrt (g.inner z (B i) (B i)) :=
          SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic (I := I) g z _ _
      _ = Real.sqrt (g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w)
              (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w)) := by
          rw [hBii i, Real.sqrt_one, mul_one]
      _ ≤ Kr * Real.sqrt (g.inner z v v) * Real.sqrt (g.inner z w w) := hbnd
  rw [Curvature.ricciTensor_eq_orthonormal_trace (I := I) g z v w B hB]
  calc |∑ i : Fin (Module.finrank ℝ E),
          g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w) (B i)|
      ≤ ∑ i : Fin (Module.finrank ℝ E),
          |g.inner z (Curvature.riemannOp (cov := leviCivitaConnection (I := I) g) (hcov := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g) z (B i) v w) (B i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
          Kr * Real.sqrt (g.inner z v v) * Real.sqrt (g.inner z w w) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Module.finrank ℝ E : ℝ) * Kr * Real.sqrt (g.inner z v v) *
          Real.sqrt (g.inner z w w) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem abs_metricScalarAt_sub_le_of_jetBounds
    {K : Set M'} (g₂ g₁ : SmoothRiemannianMetric I M') {Λ Λ' Λ'' Kb : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) K g₂ g₁ Λ)
    (hJet1 : MetricCovDerivOrderBoundOn (I := I) K 1 g₁ g₂ Λ')
    (hJet2 : MetricCovDerivOrderBoundOn (I := I) K 2 g₁ g₂ Λ'')
    {z : M'} (hz : z ∈ K)
    (hKb : ∀ v w : TangentSpace I z,
      |Curvature.ricciTensor (I := I) g₂ z v w| ≤
        Kb * Real.sqrt (g₂.inner z v v) * Real.sqrt (g₂.inner z w w)) :
    |Curvature.metricScalarAt (I := I) g₁ z - Curvature.metricScalarAt (I := I) g₂ z| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * Λ * Curvature.Bounds.riemannDiffC Λ Λ' Λ'' +
        (Module.finrank ℝ E : ℝ) * (Λ - 1) * Kb := by
  classical
  have hL1 : (1 : ℝ) ≤ Λ := hEq.1
  have hL0 : (0 : ℝ) < Λ := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨μ, basis, hginv, hhinv, hμ0, hμΛ⟩ :=
    Convergence.CovariantDerivative.exists_diagInv_of_metricUniformEquivalentOn (I := I) (K := K) (g := g₂) (h := g₁)
      (C := Λ) hEq hz
  have hginvGen : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₂ z basis
      (diagonalInvMetric
        (fun _ : Fin (Module.finrank ℝ (TangentSpace I z)) => (1 : ℝ))) := hginv
  have hhinvGen : TensorInner.Cotangent.MetricInverseInBasis (I := I) g₁ z basis
      (diagonalInvMetric μ) := hhinv
  have hON2 : ∀ i j : Fin (Module.finrank ℝ (TangentSpace I z)),
      g₂.inner z (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hh := (hginvGen i j).1
    rw [Geometry.Curvature.sum_diagonalInvMetric_mul] at hh
    simpa using hh
  have hONd : ∀ i j : Fin (Module.finrank ℝ (TangentSpace I z)),
      μ i * g₁.inner z (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    have hh := (hhinvGen i j).1
    rw [Geometry.Curvature.sum_diagonalInvMetric_mul] at hh
    exact hh
  have hBii : ∀ i, g₂.inner z (basis i) (basis i) = 1 := by
    intro i
    rw [hON2 i i, ite_eq_left rfl]
  have hμlow : ∀ i, Λ⁻¹ ≤ μ i := by
    intro i
    have h1 := hONd i i
    rw [ite_eq_left rfl] at h1
    have h2 := (hEq.2 z hz (basis i)).2
    rw [hBii i, mul_one] at h2
    have h3 : 1 ≤ μ i * Λ := by nlinarith [hμ0 i]
    rw [inv_le_iff_one_le_mul₀ hL0]
    linarith
  have hμabs : ∀ i, |μ i - 1| ≤ Λ - 1 := by
    intro i
    have hlow := hμlow i
    have hhigh := hμΛ i
    have hmul : 1 ≤ μ i * Λ := by
      have := mul_le_mul_of_nonneg_right hlow hL0.le
      rw [inv_mul_cancel₀ (ne_of_gt hL0)] at this
      exact this
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (Λ - 1)]
    · linarith
  have hs2 : Curvature.metricScalarAt (I := I) g₂ z =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I z)),
        Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i) :=
    Curvature.metricScalarAt_eq_sum_ricciTensor_orthonormal (I := I) g₂ basis hON2
  have hs1 : Curvature.metricScalarAt (I := I) g₁ z =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I z)),
        μ i * Curvature.ricciTensor (I := I) g₁ z (basis i) (basis i) :=
    Curvature.metricScalarAt_eq_sum_ricciTensor_diagonal (I := I) g₁ basis μ hhinvGen
  have hdiff : Curvature.metricScalarAt (I := I) g₁ z - Curvature.metricScalarAt (I := I) g₂ z =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I z)),
        (μ i * (Curvature.ricciTensor (I := I) g₁ z (basis i) (basis i) -
            Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)) +
          (μ i - 1) * Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)) := by
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hterm : ∀ i : Fin (Module.finrank ℝ (TangentSpace I z)),
      |μ i * (Curvature.ricciTensor (I := I) g₁ z (basis i) (basis i) -
          Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)) +
        (μ i - 1) * Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)| ≤
        Λ * ((Module.finrank ℝ E : ℝ) * Curvature.Bounds.riemannDiffC Λ Λ' Λ'') + (Λ - 1) * Kb := by
    intro i
    have hRic := Neck.StandardCap.ricciTensor_sub_le_of_jetBounds (I := I) g₂ g₁ hEq hJet1 hJet2 hz
      (basis i) (basis i)
    rw [hBii i, Real.sqrt_one, mul_one, mul_one] at hRic
    have hRic2 := hKb (basis i) (basis i)
    rw [hBii i, Real.sqrt_one, mul_one, mul_one] at hRic2
    have hKb0 : 0 ≤ Kb := le_trans (abs_nonneg _) hRic2
    have h1 : |μ i * (Curvature.ricciTensor (I := I) g₁ z (basis i) (basis i) -
        Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i))| ≤
        Λ * ((Module.finrank ℝ E : ℝ) * Curvature.Bounds.riemannDiffC Λ Λ' Λ'') := by
      rw [abs_mul, abs_of_nonneg (hμ0 i)]
      exact mul_le_mul (hμΛ i) hRic (abs_nonneg _) hL0.le
    have h2 : |(μ i - 1) * Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)| ≤
        (Λ - 1) * Kb := by
      rw [abs_mul]
      exact mul_le_mul (hμabs i) hRic2 (abs_nonneg _) (by linarith [hL1])
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  rw [hdiff]
  calc |∑ i : Fin (Module.finrank ℝ (TangentSpace I z)),
          (μ i * (Curvature.ricciTensor (I := I) g₁ z (basis i) (basis i) -
              Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)) +
            (μ i - 1) * Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i))|
      ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I z)),
          |μ i * (Curvature.ricciTensor (I := I) g₁ z (basis i) (basis i) -
              Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)) +
            (μ i - 1) * Curvature.ricciTensor (I := I) g₂ z (basis i) (basis i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I z)),
          (Λ * ((Module.finrank ℝ E : ℝ) * Curvature.Bounds.riemannDiffC Λ Λ' Λ'') + (Λ - 1) * Kb) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = (Module.finrank ℝ E : ℝ) ^ 2 * Λ * Curvature.Bounds.riemannDiffC Λ Λ' Λ'' +
          (Module.finrank ℝ E : ℝ) * (Λ - 1) * Kb := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hn : (Module.finrank ℝ (TangentSpace I z) : ℝ) = (Module.finrank ℝ E : ℝ) := rfl
        rw [hn]
        ring


end JetBounds

open scoped _root_.Manifold ContDiff _root_.Topology BigOperators _root_.Matrix

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds Geometry.Operator Geometry.Connection DifferentialGeometry.Geometry.Metric.Convergence.Coordinates
open DifferentialGeometry.Geometry.Metric.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]

private theorem abs_metricScalarAt_sub_bound_on_chart
    (gRef : SmoothRiemannianMetric I M) (α : M)
    {K : Set M} (hK : IsCompact K)
    (hKchart : K ⊆ (chartAt H α).source)
    (lam B : Real) (hlam : 0 < lam) :
    ∃ C : Real, 0 < C ∧ ∀ u u' : SmoothRiemannianMetric I M,
      (∀ y ∈ K, ∀ ξ : TangentSpace I y,
        lam * gRef.inner y ξ ξ ≤ u.inner y ξ ξ) →
      (∀ y ∈ K, ∀ ξ : TangentSpace I y,
        lam * gRef.inner y ξ ξ ≤ u'.inner y ξ ξ) →
      (∀ y ∈ K, ∀ a : ℕ, a ≤ 2 →
        metricCovDerivNorm (I := I) a u gRef y ≤ B) →
      (∀ y ∈ K, ∀ a : ℕ, a ≤ 2 →
        metricCovDerivNorm (I := I) a u' gRef y ≤ B) →
      ∀ y ∈ K,
        |Curvature.metricScalarAt (I := I) u y - Curvature.metricScalarAt (I := I) u' y| ≤
          C * ∑ q ∈ Finset.range 3, metricDerivNorm (I := I) q u u' gRef y := by
  classical
  obtain ⟨Cric, hCric0, hCric⟩ :=
    exists_abs_chartRicciTensor_sub_le (I := I) gRef α hK hKchart lam B hlam
  obtain ⟨Cari, hCari0, hCari⟩ :=
    exists_abs_chartRicciTensor_le (I := I) gRef α hK hKchart lam B hlam
  obtain ⟨Minv, hMinv0, hMinv⟩ :=
    exists_abs_chartInvGramMatrix_le_of_lower_bound (I := I) gRef α hK
      (by rwa [trivializationAt_baseSet_eq_chartAt_source]) lam hlam
  obtain ⟨CJ, hCJ0, hCJ⟩ := exists_chartMetricJet2DiffSum_le (I := I) gRef α hK hKchart
  set nR : Real := (Module.finrank Real E : Real) with hnR
  have hnR0 : 0 ≤ nR := Nat.cast_nonneg _
  set Cinv : Real := nR ^ 2 * Minv ^ 2 with hCinv
  have hCinv0 : 0 ≤ Cinv := by rw [hCinv]; positivity
  set Ci : Real := Cinv * CJ with hCi
  have hCi0 : 0 ≤ Ci := by rw [hCi]; positivity
  set Ct : Real := Ci * Cari + Minv * Cric with hCt
  have hCt0 : 0 ≤ Ct := by rw [hCt]; positivity
  refine ⟨nR ^ 2 * Ct + 1, by positivity, ?_⟩
  intro u u' hlowu hlowu' hcovu hcovu' y hy
  set z : E := extChartAt I α y with hz
  set S : Real := ∑ q ∈ Finset.range 3, metricDerivNorm (I := I) q u u' gRef y with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hψ : (extChartAt I α).symm z = y := by
    rw [hz]
    exact (extChartAt I α).left_inv (by rw [extChartAt_source]; exact hKchart hy)
  have hybase : y ∈ (trivializationAt E (TangentSpace I : M → Type _) α).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    exact hKchart hy
  have hyg : y ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source]
    exact hKchart hy
  have hMinvu' : ∀ i j : Fin (Module.finrank Real E),
      |chartInvGramOnE (I := I) u' α i j z| ≤ Minv := by
    intro i j
    rw [chartInvGramOnE_def, hψ]
    exact hMinv y hy u' (hlowu' y hy) i j
  have hInv : ∀ i j : Fin (Module.finrank Real E),
      |chartInvGramOnE (I := I) u α i j z - chartInvGramOnE (I := I) u' α i j z| ≤
        Ci * S := by
    intro i j
    have hmatrix := chartInvGramMatrix_entry_sub_abs_le_chartGramDiffSum (I := I) (M := M)
      u u' α hybase
      (fun p q => hMinv y hy u (hlowu y hy) p q)
      (fun p q => hMinv y hy u' (hlowu' y hy) p q) i j
    have hgram : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) u u' α y ≤
        DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) u u' α z := by
      rw [← hψ]
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramDiffSum_le_chartMetricJet1DiffSum (I := I) (M := M) u u' α z).trans
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet1DiffSum_le_chartMetricJet2DiffSum (I := I) (M := M) u u' α z)
    have hjet : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) u u' α z ≤ CJ * S := by
      rw [hz, hS]
      exact hCJ u u' y hy
    rw [chartInvGramOnE_def, chartInvGramOnE_def, hψ]
    calc
      |chartInvGramMatrix (I := I) u α y i j - chartInvGramMatrix (I := I) u' α y i j|
          ≤ Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartGramDiffSum (I := I) (M := M) u u' α y := by
            rw [hCinv, hnR]
            exact hmatrix
      _ ≤ Cinv * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) u u' α z :=
        mul_le_mul_of_nonneg_left hgram hCinv0
      _ ≤ Cinv * (CJ * S) := mul_le_mul_of_nonneg_left hjet hCinv0
      _ = Ci * S := by rw [hCi]; ring
  have hscalar (w : SmoothRiemannianMetric I M) :
      Curvature.metricScalarAt (I := I) w y =
        ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) w α i j z * Curvature.chartRicciTensor (I := I) w α i j z := by
    rw [DifferentialGeometry.Geometry.Curvature.metricScalar_chartTrace_eq (I := I) w α hyg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ricciTensor_chartBasisVec_alpha_eq (I := I) w α i j hyg, hz]
  rw [hscalar u, hscalar u']
  have hdiff :
      (∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) u α i j z * Curvature.chartRicciTensor (I := I) u α i j z) -
        (∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) u' α i j z * Curvature.chartRicciTensor (I := I) u' α i j z) =
      ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
        ((chartInvGramOnE (I := I) u α i j z - chartInvGramOnE (I := I) u' α i j z) *
            Curvature.chartRicciTensor (I := I) u α i j z +
          chartInvGramOnE (I := I) u' α i j z *
            (Curvature.chartRicciTensor (I := I) u α i j z - Curvature.chartRicciTensor (I := I) u' α i j z)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff]
  have hterm : ∀ i j : Fin (Module.finrank Real E),
      |(chartInvGramOnE (I := I) u α i j z - chartInvGramOnE (I := I) u' α i j z) *
          Curvature.chartRicciTensor (I := I) u α i j z +
        chartInvGramOnE (I := I) u' α i j z *
          (Curvature.chartRicciTensor (I := I) u α i j z - Curvature.chartRicciTensor (I := I) u' α i j z)| ≤
        Ct * S := by
    intro i j
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hA := hCari u hlowu hcovu y hy i j
    have hR := hCric u u' hlowu hlowu' hcovu hcovu' y hy i j
    have h1 := mul_le_mul (hInv i j) hA (abs_nonneg _) (mul_nonneg hCi0 hS0)
    have h2 := mul_le_mul (hMinvu' i j) hR (abs_nonneg _) hMinv0
    rw [hCt]
    nlinarith
  calc
    |∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
        ((chartInvGramOnE (I := I) u α i j z - chartInvGramOnE (I := I) u' α i j z) *
            Curvature.chartRicciTensor (I := I) u α i j z +
          chartInvGramOnE (I := I) u' α i j z *
            (Curvature.chartRicciTensor (I := I) u α i j z - Curvature.chartRicciTensor (I := I) u' α i j z))|
        ≤ ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E), Ct * S := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun j _ => hterm i j
    _ = nR ^ 2 * Ct * S := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hnR]
      ring
    _ ≤ (nR ^ 2 * Ct + 1) * S := by nlinarith

theorem exists_abs_metricScalarAt_sub_le
    (gRef : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K)
    (lam B : Real) (hlam : 0 < lam) :
    ∃ C : Real, 0 < C ∧ ∀ u u' : SmoothRiemannianMetric I M,
      (∀ y ∈ K, ∀ ξ : TangentSpace I y,
        lam * gRef.inner y ξ ξ ≤ u.inner y ξ ξ) →
      (∀ y ∈ K, ∀ ξ : TangentSpace I y,
        lam * gRef.inner y ξ ξ ≤ u'.inner y ξ ξ) →
      (∀ y ∈ K, ∀ a : ℕ, a ≤ 2 →
        metricCovDerivNorm (I := I) a u gRef y ≤ B) →
      (∀ y ∈ K, ∀ a : ℕ, a ≤ 2 →
        metricCovDerivNorm (I := I) a u' gRef y ≤ B) →
      ∀ y ∈ K,
        |Curvature.metricScalarAt (I := I) u y - Curvature.metricScalarAt (I := I) u' y| ≤
          C * ∑ q ∈ Finset.range 3, metricDerivNorm (I := I) q u u' gRef y := by
  classical
  let ρ := chartAtlasPOU I M
  have hKα : ∀ α : M, IsCompact
      (K ∩ tsupport (fun y : M => (ρ α : M → Real) y)) := fun α =>
    hK.inter_right (isClosed_tsupport (fun y : M => (ρ α : M → Real) y))
  have hKchart : ∀ α : M,
      K ∩ tsupport (fun y : M => (ρ α : M → Real) y) ⊆ (chartAt H α).source := by
    intro α y hy
    exact (chartAtlasPOU_isSubordinate I M) α hy.2
  choose Cα hCα0 hCα using fun α : M =>
    abs_metricScalarAt_sub_bound_on_chart (I := I) gRef α (hKα α) (hKchart α) lam B hlam
  let A : Set M := {α : M | (Function.support (fun y : M => (ρ α : M → Real) y) ∩ K).Nonempty}
  have hA : A.Finite := by
    dsimp [A]
    exact ρ.locallyFinite.finite_nonempty_inter_compact hK
  let active : Finset M := hA.toFinset
  have hactive (α : M) : α ∈ active ↔
      (Function.support (fun y : M => (ρ α : M → Real) y) ∩ K).Nonempty := by
    change α ∈ hA.toFinset ↔
      (Function.support (fun y : M => (ρ α : M → Real) y) ∩ K).Nonempty
    rw [Set.Finite.mem_toFinset]
    rfl
  have hsum0 : 0 ≤ ∑ α ∈ active, Cα α :=
    Finset.sum_nonneg fun α _ => (hCα0 α).le
  refine ⟨(∑ α ∈ active, Cα α) + 1, by linarith, ?_⟩
  intro u u' hlowu hlowu' hcovu hcovu' y hy
  obtain ⟨α, hαpos⟩ := ρ.exists_pos_of_mem (Set.mem_univ y)
  have hysupp : y ∈ Function.support (fun z : M => (ρ α : M → Real) z) := ne_of_gt hαpos
  have hαS : α ∈ active := hactive α |>.2 ⟨y, hysupp, hy⟩
  have hyKα : y ∈ K ∩ tsupport (fun z : M => (ρ α : M → Real) z) :=
    ⟨hy, subset_closure hysupp⟩
  have hloc := hCα α u u'
    (fun z hz ξ => hlowu z hz.1 ξ)
    (fun z hz ξ => hlowu' z hz.1 ξ)
    (fun z hz a ha => hcovu z hz.1 a ha)
    (fun z hz a ha => hcovu' z hz.1 a ha)
    y hyKα
  have hCαle : Cα α ≤ ∑ β ∈ active, Cα β :=
    Finset.single_le_sum (fun β _ => (hCα0 β).le) hαS
  have hD0 : 0 ≤ ∑ q ∈ Finset.range 3,
      metricDerivNorm (I := I) q u u' gRef y :=
    Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  exact hloc.trans <| mul_le_mul_of_nonneg_right
    (hCαle.trans (le_add_of_nonneg_right zero_le_one)) hD0

end DifferentialGeometry.Geometry.Metric.Convergence.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence.Curvature

open _root_.Bundle Filter
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

private theorem compactScalar_trace_diagonal {Idx : Type*} [Fintype Idx]
    [DecidableEq Idx] (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx ℝ (TangentSpace I x)) (mu : Idx → ℝ)
    (hi : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x b (diagonalInvMetric mu)) :
    metricScalarAt (I := I) g x = ∑ i, mu i * ricciTensor (I := I) g x (b i) (b i) := by
  rw [metricScalarAt_def,
    metricTracePair0SAt_eq_sum_basis (I := I) g b (diagonalInvMetric mu) hi
      (metricRicciAt (I := I) g x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [metricRicciAt_apply_eq_ricciTensor]
  exact sum_diagonalInvMetric_mul mu i (fun j => ricciTensor (I := I) g x (b i) (b j))

omit [BoundarylessManifold I M] in
theorem metricUniformEquivalentOn_singleton_two_of_metricDerivNorm_le
    (g h : SmoothRiemannianMetric I M) (x : M) {delta : ℝ}
    (hsmall : (Module.finrank ℝ E : ℝ) * delta ≤ 1 / 2)
    (hzero : metricDerivNorm (I := I) 0 h g g x ≤ delta) :
    MetricUniformEquivalentOn (I := I) {x} g h 2 := by
  have hquad (v : TangentSpace I x) :
      |h.inner x v v - g.inner x v v| ≤ (1 / 2 : ℝ) * g.inner x v v := by
    have ht := metricQuadFormDiff_le_metricDerivNorm (I := I) h g g x v
    have hc : (Module.finrank ℝ E : ℝ) * metricDerivNorm (I := I) 0 h g g x ≤
        1 / 2 :=
      (mul_le_mul_of_nonneg_left hzero (Nat.cast_nonneg _)).trans hsmall
    exact ht.trans (mul_le_mul_of_nonneg_right hc
      (DifferentialGeometry.metric_inner_self_nonneg g x v))
  have ht := metricUniformEquivalentOn_of_quadFormDiff (I := I)
    (K := {x}) (g := g) (h := h) (δ := 1 / 2) (by norm_num) (by norm_num)
    (fun y hy v => by
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact hquad v)
  norm_num at ht
  exact ht

omit [BoundarylessManifold I M] in
theorem metricDerivNorm_succ_eq_metricCovDerivNorm
    (g h : SmoothRiemannianMetric I M) (x : M) (a : ℕ) :
    metricDerivNorm (I := I) (a + 1) h g g x =
      metricCovDerivNorm (I := I) (a + 1) h g x := by
  unfold metricDerivNorm metricDiffCovDerivAt
  rw [Convergence.CovariantDerivative.covDeriv_self_succ]
  change Real.sqrt (TensorInner.FiberMetric.normSq0S (I := I) g x (a + 1 + 2)
    (Convergence.CovariantDerivative.metricCovDeriv (I := I) h g (a + 1) x - 0)) = _
  rw [sub_zero]
  rfl

private theorem compactScalar_ricci_unit_difference
    (g h : SmoothRiemannianMetric I M) (x : M) {delta : ℝ}
    (heq : MetricUniformEquivalentOn (I := I) {x} g h 2)
    (hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm (I := I) a h g g x ≤ delta)
    (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    |ricciTensor (I := I) h x v v - ricciTensor (I := I) g x v v| ≤
      (Module.finrank ℝ E : ℝ) * (48 * delta + 384 * delta ^ 2) := by
  classical
  let _ : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  let _ : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) h) ∞ := leviCivitaConnection_contMDiffCovariantDerivative (I := I) h
  obtain ⟨b, hb⟩ := exists_orthonormal_basis (I := I) g x
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have h1 : metricCovDerivNorm (I := I) 1 h g x ≤ delta := by
    rw [← metricDerivNorm_succ_eq_metricCovDerivNorm g h x 0]
    exact hjet 1 (by norm_num)
  have h2 : metricCovDerivNorm (I := I) 2 h g x ≤ delta := by
    rw [← metricDerivNorm_succ_eq_metricCovDerivNorm g h x 1]
    exact hjet 2 (by norm_num)
  have hsplit : ricciTensor (I := I) h x v v - ricciTensor (I := I) g x v v =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        g.inner x ((ricciEndo (I := I) h x v v - ricciEndo (I := I) g x v v) (b i))
          (b i) := by
    with_unfolding_all
      rw [ricciTensor_apply, ricciTensor_apply,
        ← map_sub (LinearMap.trace ℝ (TangentSpace I x)),
        trace_eq_ortho_sum (I := I) g x _ b hb]
      rfl
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      |g.inner x ((ricciEndo (I := I) h x v v - ricciEndo (I := I) g x v v) (b i))
        (b i)| ≤ 48 * delta + 384 * delta ^ 2 := by
    have hbi : g.inner x (b i) (b i) = 1 := by simpa only [ite_true] using hb i i
    have hr := riemannOp_difference_le_metric_jets heq h1 h2 (b i) v v
    simp only [hbi, hv, Real.sqrt_one, mul_one] at hr
    have hc := DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt g x
      ((ricciEndo (I := I) h x v v - ricciEndo (I := I) g x v v) (b i)) (b i)
    rw [hbi, Real.sqrt_one, mul_one] at hc
    change |g.inner x
      (riemannOp (cov := leviCivitaConnection (I := I) h) x (b i) v v -
        riemannOp (cov := leviCivitaConnection (I := I) g) x (b i) v v) (b i)| ≤ _ at hc
    exact hc.trans hr
  rw [hsplit]
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        |g.inner x ((ricciEndo (I := I) h x v v - ricciEndo (I := I) g x v v)
          (b i)) (b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
        (48 * delta + 384 * delta ^ 2) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by
      simp [hdim]
      ring

theorem metricScalar_difference_le_relative_two_jets
    (g h : SmoothRiemannianMetric I M) (x : M) {delta Kb : ℝ}
    (hdelta0 : 0 ≤ delta) (hdelta1 : delta ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) * delta ≤ 1 / 2)
    (hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm (I := I) a h g g x ≤ delta)
    (hKb : ∀ v : TangentSpace I x,
      |ricciTensor (I := I) g x v v| ≤ Kb * g.inner x v v) :
    |metricScalarAt (I := I) h x - metricScalarAt (I := I) g x| ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (864 + 2 * Kb) * delta := by
  classical
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have heq := metricUniformEquivalentOn_singleton_two_of_metricDerivNorm_le g h x hsmall (hjet 0 (by norm_num))
  obtain ⟨mu, b, hginv, hhinv, hmu0, hmu2⟩ :=
    Convergence.CovariantDerivative.exists_diagInv_of_metricUniformEquivalentOn (I := I) heq (Set.mem_singleton x)
  have hgi : TensorInner.Cotangent.MetricInverseInBasis (I := I) g x b
      (diagonalInvMetric (fun _ => (1 : ℝ))) := hginv
  have hhi : TensorInner.Cotangent.MetricInverseInBasis (I := I) h x b (diagonalInvMetric mu) := hhinv
  have hb (i j : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g.inner x (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    have ht := (hgi i j).1
    rw [sum_diagonalInvMetric_mul] at ht
    simpa using ht
  have hbii (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      g.inner x (b i) (b i) = 1 := by
    simpa only [ite_true] using hb i i
  have hmu (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      mu i * h.inner x (b i) (b i) = 1 := by
    have ht := (hhi i i).1
    rw [sum_diagonalInvMetric_mul] at ht
    simpa using ht
  have hmuerr (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      |mu i - 1| ≤ 2 * n * delta := by
    have hq := metricQuadFormDiff_le_metricDerivNorm (I := I) h g g x (b i)
    rw [hbii, mul_one] at hq
    conv at hq => rhs; rw [hdim]
    have hqd : |h.inner x (b i) (b i) - 1| ≤ n * delta :=
      hq.trans (mul_le_mul_of_nonneg_left (hjet 0 (by norm_num)) hn)
    calc
      |mu i - 1| = |mu i * (1 - h.inner x (b i) (b i))| := by
        congr 1
        nlinarith [hmu i]
      _ = mu i * |h.inner x (b i) (b i) - 1| := by
        rw [abs_mul, abs_of_nonneg (hmu0 i), abs_sub_comm]
      _ ≤ 2 * (n * delta) :=
        mul_le_mul (hmu2 i) hqd (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hsG := compactScalar_trace_diagonal g b (fun _ => (1 : ℝ)) hgi
  have hsH := compactScalar_trace_diagonal h b mu hhi
  have hsplit : metricScalarAt (I := I) h x - metricScalarAt (I := I) g x =
      ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        (mu i * (ricciTensor (I := I) h x (b i) (b i) -
          ricciTensor (I := I) g x (b i) (b i)) +
        (mu i - 1) * ricciTensor (I := I) g x (b i) (b i)) := by
    rw [hsH, hsG, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdd : delta ^ 2 ≤ delta := by nlinarith
  have hterm (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
      |mu i * (ricciTensor (I := I) h x (b i) (b i) -
        ricciTensor (I := I) g x (b i) (b i)) +
        (mu i - 1) * ricciTensor (I := I) g x (b i) (b i)| ≤
      n * (864 + 2 * Kb) * delta := by
    have hr := compactScalar_ricci_unit_difference g h x heq hjet (b i) (hbii i)
    have hg := hKb (b i)
    rw [hbii, mul_one] at hg
    have hfirst : |mu i * (ricciTensor (I := I) h x (b i) (b i) -
        ricciTensor (I := I) g x (b i) (b i))| ≤
        2 * (n * (48 * delta + 384 * delta ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (hmu0 i)]
      exact mul_le_mul (hmu2 i) hr (abs_nonneg _) (by norm_num)
    have hsecond : |(mu i - 1) * ricciTensor (I := I) g x (b i) (b i)| ≤
        (2 * n * delta) * Kb := by
      rw [abs_mul]
      exact mul_le_mul (hmuerr i) hg (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
    have hc : 48 * delta + 384 * delta ^ 2 ≤ 432 * delta := by linarith
    have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hn)
    nlinarith
  rw [hsplit]
  calc
    _ ≤ ∑ i : Fin (Module.finrank ℝ (TangentSpace I x)),
        |mu i * (ricciTensor (I := I) h x (b i) (b i) -
          ricciTensor (I := I) g x (b i) (b i)) +
          (mu i - 1) * ricciTensor (I := I) g x (b i) (b i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)), n * (864 + 2 * Kb) * delta :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp [n, hdim]; ring

theorem metricScalar_uniform_convergence_of_relative_two_jets [CompactSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I M)
    (hconv : ∀ eps : ℝ, 0 < eps → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∀ a : ℕ, a ≤ 2 → ∀ x : M,
        metricDerivNorm (I := I) a (gSeq k) g g x < eps) :
    ∀ eps : ℝ, 0 < eps → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ x : M,
      |metricScalarAt (I := I) (gSeq k) x - metricScalarAt (I := I) g x| < eps := by
  obtain ⟨Kb, hKb0, hKb⟩ := exists_ricci_bound (I := I) g
  let n : ℝ := Module.finrank ℝ E
  let C : ℝ := n ^ 2 * (864 + 2 * Kb)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  intro eps heps
  let delta : ℝ := min 1 (min (1 / (2 * (n + 1))) (eps / (C + 1)))
  have hd0 : 0 < delta := by dsimp only [delta]; positivity
  have hd1 : delta ≤ 1 := min_le_left _ _
  have hdn : delta ≤ 1 / (2 * (n + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hde : delta ≤ eps / (C + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : n * delta ≤ 1 / 2 := by
    have hden : 0 < 2 * (n + 1) := by positivity
    have ht := (le_div_iff₀ hden).mp hdn
    nlinarith [hd0.le]
  obtain ⟨k0, hk0⟩ := hconv delta hd0
  refine ⟨k0, fun k hk x => ?_⟩
  have ht := metricScalar_difference_le_relative_two_jets g (gSeq k) x hd0.le hd1
    hsmall (fun a ha => (hk0 k hk a ha x).le) (hKb x)
  have hfrac : C * (eps / (C + 1)) < eps := by
    have hden : 0 < C + 1 := by positivity
    have hid : (eps / (C + 1)) * (C + 1) = eps := div_mul_cancel₀ eps hden.ne'
    have hpos : 0 < eps / (C + 1) := by positivity
    nlinarith
  exact ht.trans_lt ((mul_le_mul_of_nonneg_left hde hC).trans_lt hfrac)

theorem metricScalar_uniform_convergence_of_metricCInf [CompactSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) gSeq g g) :
    ∀ eps : ℝ, 0 < eps → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ x : M,
      |metricScalarAt (I := I) (gSeq k) x - metricScalarAt (I := I) g x| < eps := by
  apply metricScalar_uniform_convergence_of_relative_two_jets gSeq g
  intro eps heps
  obtain ⟨k0, hk0⟩ := hconv Set.univ isCompact_univ 2 eps heps
  refine ⟨k0, fun k hk a ha x => ?_⟩
  exact (Convergence.CovariantDerivative.derivNorm_le_sup (I := I) isCompact_univ ha (gSeq k) g g
    (Set.mem_univ x)).trans_lt (hk0 k hk)

theorem metricScalar_joint_continuous_onePoint [CompactSpace M]
    (gSeq : ℕ → SmoothRiemannianMetric I M) (g : SmoothRiemannianMetric I M)
    (hconv : MetricCInfConvergenceOnCompacts (I := I) gSeq g g) :
    Continuous (fun p : OnePoint ℕ × M =>
      metricScalarAt (I := I) (p.1.elim g gSeq) p.2) := by
  let Rseq : ℕ → C(M, ℝ) := fun k =>
    ⟨fun x => metricScalarAt (I := I) (gSeq k) x, (metricScalar_smooth (gSeq k)).continuous⟩
  let Rinf : C(M, ℝ) :=
    ⟨fun x => metricScalarAt (I := I) g x, (metricScalar_smooth g).continuous⟩
  have hR : Tendsto Rseq atTop (𝓝 Rinf) := by
    rw [Metric.tendsto_atTop]
    intro eps heps
    obtain ⟨k0, hk0⟩ := metricScalar_uniform_convergence_of_metricCInf gSeq g hconv
      (eps / 2) (half_pos heps)
    refine ⟨k0, fun k hk => ?_⟩
    have hb : dist (Rseq k) Rinf ≤ eps / 2 := by
      apply (ContinuousMap.dist_le (half_pos heps).le).mpr
      intro x
      rw [Real.dist_eq]
      exact (hk0 k hk x).le
    exact hb.trans_lt (half_lt_self heps)
  let R : C(OnePoint ℕ, C(M, ℝ)) := OnePoint.continuousMapMkNat Rseq Rinf hR
  have hc := ContinuousMap.continuous_uncurry_of_continuous R
  refine hc.congr ?_
  intro p
  obtain ⟨t, x⟩ := p
  induction t using OnePoint.rec with
  | infty => rfl
  | coe k => rfl



section JetConvergence

variable [SigmaCompactSpace M]

theorem tendsto_ricciTensor_of_jetConvergence [I.Boundaryless]
    [NeZero (Module.finrank Real E)]
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (gSeq : Nat -> SmoothRiemannianMetric I M) (gInf : SmoothRiemannianMetric I M)
    (lam B : Real) (hlam : 0 < lam) (hB : 0 <= B)
    (hlowSeq : forall k : Nat, forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= (gSeq k).inner x ξ ξ)
    (hlowInf : forall ξ : TangentSpace I x,
      lam * gRef.inner x ξ ξ <= gInf.inner x ξ ξ)
    (hbddSeq : forall k : Nat, forall a : Nat, a <= 2 ->
      metricCovDerivNorm (I := I) a (gSeq k) gRef x <= B)
    (hbddInf : forall a : Nat, a <= 2 ->
      metricCovDerivNorm (I := I) a gInf gRef x <= B)
    (hconv : forall ε : Real, 0 < ε -> exists k0 : Nat, forall k : Nat, k0 <= k ->
      forall a : Nat, a <= 2 -> metricDerivNorm (I := I) a (gSeq k) gInf gRef x < ε)
    (v w : TangentSpace I x) :
    Tendsto (fun k : Nat => ricciTensor (I := I) (gSeq k) x v w) atTop
      (nhds (ricciTensor (I := I) gInf x v w)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hconv' : forall δ : Real, 0 < δ -> exists k0 : Nat,
      forall k : Nat, k0 <= k -> forall s : Real, s ∈ Set.Icc (0 : Real) 0 ->
        forall a : Nat, a <= 2 ->
          metricDerivNorm (I := I) a ((fun k _ => gSeq k) k s) ((fun _ => gInf) s) gRef x < δ := by
    intro δ hδ
    obtain ⟨k0, hk0⟩ := hconv δ hδ
    exact ⟨k0, fun k hk s _ a ha => hk0 k hk a ha⟩
  obtain ⟨k0, hk0⟩ :=
    ricciConvergence_of_dnConvergence (I := I) gRef x (fun k _ => gSeq k) (fun _ => gInf)
      (0 : Real) (0 : Real) lam B hlam hB
      (fun k _ _ => hlowSeq k) (fun _ _ => hlowInf)
      (fun k _ _ => hbddSeq k) (fun _ _ => hbddInf)
      hconv' v w ε hε
  refine ⟨k0, fun k hk => ?_⟩
  simpa [Real.dist_eq] using hk0 k hk (0 : Real) ⟨le_rfl, le_rfl⟩

end JetConvergence

end DifferentialGeometry.Geometry.Metric.Convergence.Curvature

end

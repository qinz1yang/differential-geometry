module

public import DifferentialGeometry.Analysis.Matrix.Entrywise
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative
public import DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.Defs

public section

noncomputable section

open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.Metric.Coordinates (chartGramOnE)

namespace DifferentialGeometry.Geometry.Metric.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

lemma chartGramDiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α x : M) :
    0 ≤ JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α x :=
  Matrix.entrywiseL1_nonneg _

lemma chartGramMatrix_sub_entry_abs_le_chartGramDiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α x : M)
    (p q : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₁ α x p q - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₂ α x p q| ≤
      JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α x := by
  have h := Matrix.abs_entry_le_entrywiseL1
    (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₁ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₂ α x) p q
  rwa [Matrix.sub_apply] at h

section

attribute [local instance] Fintype.ofFinite Classical.propDecidable

lemma chartGramPartialDiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ JetDifference.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma partialDeriv_chartGramOnE_sub_abs_le_chartGramPartialDiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (a l b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₁ α l b) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₂ α l b) y| ≤
      JetDifference.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  have h := Finset.single_le_sum
    (f := JetDifference.chartGramPartialAbsDiffEntry (I := I) (M := M) g₁ g₂ α y)
    (fun p _ => abs_nonneg _) (Finset.mem_univ (l, a, b))
  exact h

lemma chartGramPartial2DiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ JetDifference.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

lemma partialDeriv2_chartGramOnE_sub_abs_le_chartGramPartial2DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (c a l b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₁ α l b)) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) a (chartGramOnE (I := I) g₂ α l b)) y| ≤
      JetDifference.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  have h := Finset.single_le_sum
    (f := JetDifference.chartGramPartial2AbsDiffEntry (I := I) (M := M) g₁ g₂ α y)
    (fun p _ => abs_nonneg _) (Finset.mem_univ (c, a, l, b))
  exact h

lemma chartMetricJet1DiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
  add_nonneg (chartGramDiffSum_nonneg _ _ _ _)
    (chartGramPartialDiffSum_nonneg _ _ _ _)

lemma chartMetricJet2DiffSum_nonneg (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  add_nonneg (chartMetricJet1DiffSum_nonneg _ _ _ _)
    (chartGramPartial2DiffSum_nonneg _ _ _ _)

lemma chartGramDiffSum_le_chartMetricJet1DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    JetDifference.chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y) ≤
      JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_right (chartGramPartialDiffSum_nonneg _ _ _ _)

lemma chartGramPartialDiffSum_le_chartMetricJet1DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    JetDifference.chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y ≤
      JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_left (chartGramDiffSum_nonneg _ _ _ _)

lemma chartMetricJet1DiffSum_le_chartMetricJet2DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    JetDifference.chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_right (chartGramPartial2DiffSum_nonneg _ _ _ _)

lemma chartGramPartial2DiffSum_le_chartMetricJet2DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    JetDifference.chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_left (chartMetricJet1DiffSum_nonneg _ _ _ _)

end

section

variable [NeZero (Module.finrank ℝ E)]

local notation "D3Idx" =>
  Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
    Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E)

omit [NeZero (Module.finrank ℝ E)] in
theorem partialDeriv3_chartGramOnE_sub_abs_le_chartGramPartial3DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (d c m a b : Fin (Module.finrank ℝ E)) :
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₁ α a b))) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) c
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) m (chartGramOnE (I := I) g₂ α a b))) y| ≤
      JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  classical
  let p : D3Idx := (d, (c, (m, (a, b))))
  have h := Finset.single_le_sum
    (f := fun q : D3Idx =>
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q.1
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q.2.1
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q.2.2.1
              (chartGramOnE (I := I) g₁ α q.2.2.2.1 q.2.2.2.2))) y -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q.1
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q.2.1
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) q.2.2.1
              (chartGramOnE (I := I) g₂ α q.2.2.2.1 q.2.2.2.2))) y|)
    (fun q _ => abs_nonneg _) (Finset.mem_univ p)
  simpa only [JetDifference.chartGramPartial3DiffSum, p] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramPartial3DiffSum_nonneg
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y := by
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [NeZero (Module.finrank ℝ E)] in
theorem chartMetricJet3DiffSum_nonneg
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    0 ≤ JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y :=
  add_nonneg (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _)
    (chartGramPartial3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartMetricJet2DiffSum_le_chartMetricJet3DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_right (chartGramPartial3DiffSum_nonneg (I := I) (M := M) g₁ g₂ α y)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartGramPartial3DiffSum_le_chartMetricJet3DiffSum
    (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) :
    JetDifference.chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y ≤
      JetDifference.chartMetricJet3DiffSum (I := I) (M := M) g₁ g₂ α y :=
  le_add_of_nonneg_left (DifferentialGeometry.Geometry.Metric.Coordinates.chartMetricJet2DiffSum_nonneg _ _ _ _)

end

end DifferentialGeometry.Geometry.Metric.Coordinates

module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.Geodesic.Chart.TransitionMap
public import DifferentialGeometry.Geometry.Geodesic.Naturality.GramPullback

public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry.Geometry.Geodesic.Chart




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartTransitionJacobianEntry_mul_sum [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β)
    (c i : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E),
        Naturality.chartTransitionAtEntry (I := I) α β y a i *
        Naturality.chartTransitionAtEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) c a =
      (if c = i then (1 : ℝ) else 0) := by
  classical
  have hcomp := chartTransitionAt_comp_chartTransitionAt (I := I) α β hy
  have happly :
      (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y))
          (chartTransitionAt (I := I) α β y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i := by
    have := congrArg (fun L : E →L[ℝ] E => L ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) hcomp
    simpa using this
  have hexpand :
      chartTransitionAt (I := I) α β y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
        ∑ a : Fin (Module.finrank ℝ E),
          Naturality.chartTransitionAtEntry (I := I) α β y a i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a := by
    conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr
      (chartTransitionAt (I := I) α β y ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))]
    rfl
  rw [hexpand, map_sum] at happly
  have hcoord : (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (∑ a, chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
          (Naturality.chartTransitionAtEntry (I := I) α β y a i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a)) c =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) c :=
    congrArg (fun w => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w c) happly
  have hlhs :
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (∑ a, chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
            (Naturality.chartTransitionAtEntry (I := I) α β y a i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) a)) c =
      ∑ a, Naturality.chartTransitionAtEntry (I := I) α β y a i *
        Naturality.chartTransitionAtEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) c a := by
    rw [map_sum]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [map_smul, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, Naturality.chartTransitionAtEntry_def]
  rw [hlhs] at hcoord
  rw [hcoord]
  have hrepr : (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) c =
      (if c = i then (1 : ℝ) else 0) := by
    rw [(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self i, Finsupp.single_apply]
    by_cases h : c = i
    · subst h; simp
    · rw [ite_eq_right (fun hh : i = c => h hh.symm), ite_eq_right h]
  exact hrepr

theorem chartTransitionJacobianEntry_reverse_mul_sum [I.Boundaryless]
    (α β : M) {y : E} (hy : y ∈ chartTransitionSource (I := I) α β)
    (b i : Fin (Module.finrank ℝ E)) :
    ∑ m : Fin (Module.finrank ℝ E),
        Naturality.chartTransitionAtEntry (I := I) α β y b m *
        Naturality.chartTransitionAtEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) m i =
      (if b = i then (1 : ℝ) else 0) := by
  classical
  have hcomp := chartTransitionAt_reverse_comp (I := I) α β hy
  have happly :
      (chartTransitionAt (I := I) α β y)
          (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i := by
    have := congrArg (fun L : E →L[ℝ] E => L ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i)) hcomp
    simpa using this
  have hexpand :
      chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) =
        ∑ m : Fin (Module.finrank ℝ E),
          Naturality.chartTransitionAtEntry (I := I) β α
            (chartTransitionMap (I := I) α β y) m i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m := by
    conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr
      (chartTransitionAt (I := I) β α (chartTransitionMap (I := I) α β y)
        ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i))]
    rfl
  rw [hexpand, map_sum] at happly
  have hcoord : (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
      (∑ m, chartTransitionAt (I := I) α β y
          (Naturality.chartTransitionAtEntry (I := I) β α
            (chartTransitionMap (I := I) α β y) m i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m)) b =
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) i) b :=
    congrArg (fun w => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w b) happly
  have hlhs :
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr
        (∑ m, chartTransitionAt (I := I) α β y
            (Naturality.chartTransitionAtEntry (I := I) β α
              (chartTransitionMap (I := I) α β y) m i • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) m)) b =
      ∑ m, Naturality.chartTransitionAtEntry (I := I) α β y b m *
        Naturality.chartTransitionAtEntry (I := I) β α
          (chartTransitionMap (I := I) α β y) m i := by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [map_smul, map_smul]
    simp only [Finsupp.smul_apply, smul_eq_mul, Naturality.chartTransitionAtEntry_def]
    ring
  rw [hlhs] at hcoord
  rw [hcoord]
  rw [(DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self i, Finsupp.single_apply]
  by_cases h : b = i
  · subst h; simp
  · rw [ite_eq_right (fun hh : i = b => h hh.symm), ite_eq_right h]

lemma chartTransitionJacobianEntry_forward_reverse_collapse [I.Boundaryless]
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (a d : Fin (Module.finrank ℝ E)) :
    ∑ l : Fin (Module.finrank ℝ E),
        Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a l *
        Naturality.chartTransitionAtEntry (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p)) l d =
      (if a = d then (1 : ℝ) else 0) := by
  have hx_source : extChartAt I α p ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  exact chartTransitionJacobianEntry_reverse_mul_sum (I := I) α β hx_source a d

lemma chartTransitionJacobianEntry_reverse_forward_collapse [I.Boundaryless]
    (α β : M) {p : M}
    (hp_α : p ∈ (chartAt H α).source) (hp_β : p ∈ (chartAt H β).source)
    (c i : Fin (Module.finrank ℝ E)) :
    ∑ a : Fin (Module.finrank ℝ E),
        Naturality.chartTransitionAtEntry (I := I) α β (extChartAt I α p) a i *
        Naturality.chartTransitionAtEntry (I := I) β α
          (chartTransitionMap (I := I) α β (extChartAt I α p)) c a =
      (if c = i then (1 : ℝ) else 0) := by
  have hx_source : extChartAt I α p ∈ chartTransitionSource (I := I) α β :=
    extChartAt_mem_chartTransitionSource (I := I) α β hp_α hp_β
  exact chartTransitionJacobianEntry_mul_sum (I := I) α β hx_source c i




end DifferentialGeometry.Geometry.Geodesic.Chart

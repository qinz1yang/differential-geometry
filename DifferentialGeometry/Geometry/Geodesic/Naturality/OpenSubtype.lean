module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Bundle.TangentOpenRestriction
public import DifferentialGeometry.Geometry.Geodesic.Equation.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.OpenRestriction
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

public section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Geodesic.Naturality




open _root_.Bundle Manifold Set TopologicalSpace
open scoped Manifold _root_.Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [NeZero (Module.finrank Real E)]
    in
private theorem chartGramOnE_open [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (a : U)
    (i j : Fin (Module.finrank Real E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a i j
        =ᶠ[nhds (extChartAt I a a)]
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) i j := by
  let : Nonempty U := ⟨a⟩
  filter_upwards [extChartAt_target_mem_nhds (I := I) a] with y hy
  change DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g.restrictOpen (I := I) U) a
      ((extChartAt I a).symm y) i j =
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g (a : M)
      ((extChartAt I (a : M)).symm y) i j
  have hzU : (extChartAt I a).symm y ∈ (extChartAt I a).source :=
    (extChartAt I a).map_target hy
  have hzM : (((extChartAt I a).symm y : U) : M) ∈
      (chartAt H (a : M)).source := by
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source] at hzU
    exact hzU
  have hval : (((extChartAt I a).symm y : U) : M) =
      (extChartAt I (a : M)).symm y := by
    have hyTarget : I.symm y ∈ (chartAt H a).target := by
      have hy' : (∃ z, I z = y) ∧ I.symm y ∈ (chartAt H a).target := by
        simpa [extChartAt] using hy
      exact hy'.2
    change ((chartAt H a).symm (I.symm y) : U) =
      (chartAt H (a : M)).symm (I.symm y)
    rw [TopologicalSpace.Opens.chartAt_eq] at hyTarget ⊢
    exact OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hyTarget
  rw [← hval]
  exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_restrictOpen (I := I) g U a ((extChartAt I a).symm y) hzM i j

omit [NeZero (Module.finrank ℝ E)] in
theorem christoffel_open [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (a : U)
    (i j k : Fin (Module.finrank Real E)) :
    Connection.ChartBridge.Christoffel.chartChristoffel (I := I) (g.restrictOpen (I := I) U) a i j k
        (extChartAt I a a) =
      Connection.ChartBridge.Christoffel.chartChristoffel (I := I) g (a : M) i j k
        (extChartAt I (a : M) (a : M)) := by
  classical
  let : Nonempty U := ⟨a⟩
  set y₀ : E := extChartAt I a a with hy₀
  have hy_eq : extChartAt I a a = extChartAt I (a : M) (a : M) := rfl
  rw [show extChartAt I (a : M) (a : M) = y₀ from hy_eq.symm.trans hy₀]
  rw [Connection.ChartBridge.chartChristoffel_def, Connection.ChartBridge.chartChristoffel_def]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  have hsymmU : (extChartAt I a).symm y₀ = a := by
    rw [hy₀]
    exact (extChartAt I a).left_inv (mem_extChartAt_source a)
  have hsymmM : (extChartAt I (a : M)).symm y₀ = (a : M) := by
    rw [hy₀, hy_eq]
    exact (extChartAt I (a : M)).left_inv (mem_extChartAt_source (a : M))
  rw [hsymmU, hsymmM]
  have hGramMatEq :
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g.restrictOpen (I := I) U) a a =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g (a : M) (a : M) := by
    ext p q
    exact DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_restrictOpen (I := I) g U a a (mem_chart_source H (a : M)) p q
  have hInvGramEq :
      chartInvGramMatrix (I := I) (g.restrictOpen (I := I) U) a a k l =
        chartInvGramMatrix (I := I) g (a : M) (a : M) k l := by
    change (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g.restrictOpen (I := I) U) a a)⁻¹ k l =
      (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g (a : M) (a : M))⁻¹ k l
    rw [hGramMatEq]
  rw [hInvGramEq]
  congr 1
  have hP_ij_lj :
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a l j) y₀ =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) l j) y₀ := by
    change fderiv Real
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a l j) y₀
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i) =
      fderiv Real (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) l j) y₀
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E i)
    rw [(chartGramOnE_open (I := I) g U a l j).fderiv_eq]
  have hP_ji_li :
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a l i) y₀ =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) l i) y₀ := by
    change fderiv Real
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a l i) y₀
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j) =
      fderiv Real (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) l i) y₀
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E j)
    rw [(chartGramOnE_open (I := I) g U a l i).fderiv_eq]
  have hP_lij :
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a i j) y₀ =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) l (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) i j) y₀ := by
    change fderiv Real
        (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (g.restrictOpen (I := I) U) a i j) y₀
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E l) =
      fderiv Real (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g (a : M) i j) y₀
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E l)
    rw [(chartGramOnE_open (I := I) g U a i j).fderiv_eq]
  rw [hP_ij_lj, hP_ji_li, hP_lij]

omit [NeZero (Module.finrank ℝ E)] in
theorem contr_open [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (a : U) (v w : E) :
    Equation.chartChristoffelContraction (I := I) (g.restrictOpen (I := I) U) a v w
        (extChartAt I a a) =
      Equation.chartChristoffelContraction (I := I) g (a : M) v w
        (extChartAt I (a : M) (a : M)) := by
  classical
  rw [Equation.chartChristoffelContraction_def, Equation.chartChristoffelContraction_def]
  refine Finset.sum_congr rfl ?_
  intro k _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [christoffel_open (I := I) g U a i j k]

omit [NeZero (Module.finrank ℝ E)] in
private theorem geodesicEq_open_iff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (gamma : Real → U) (t : Real) :
    Equation.HasGeodesicEquationAt (I := I) (g.restrictOpen (I := I) U) gamma t ↔
      Equation.HasGeodesicEquationAt (I := I) g (fun s => (gamma s : M)) t := by
  have hcurve : (fun s => extChartAt I (gamma t) (gamma s)) =
      (fun s => extChartAt I (gamma t : M) (gamma s : M)) := rfl
  unfold Equation.HasGeodesicEquationAt Equation.chartLocalCurve
  rw [hcurve]
  constructor
  · rintro ⟨hcont, v, a, hv, hev, ha, hid⟩
    refine ⟨continuous_subtype_val.continuousAt.comp hcont, v, a,
      by simpa using hv, by simpa using hev, by simpa using ha, ?_⟩
    calc
      a + Equation.chartChristoffelContraction (I := I) g (gamma t : M) v v
            (extChartAt I (gamma t : M) (gamma t : M)) =
          a + Equation.chartChristoffelContraction (I := I)
            (g.restrictOpen (I := I) U) (gamma t) v v
              (extChartAt I (gamma t) (gamma t)) :=
        congrArg (fun z => a + z)
          (contr_open (I := I) g U (gamma t) v v).symm
      _ = 0 := hid
  · rintro ⟨hcont, v, a, hv, hev, ha, hid⟩
    refine ⟨(Topology.IsInducing.subtypeVal.continuousAt_iff (f := gamma)).mpr hcont,
      v, a, by simpa using hv, by simpa using hev, by simpa using ha, ?_⟩
    calc
      a + Equation.chartChristoffelContraction (I := I)
            (g.restrictOpen (I := I) U) (gamma t) v v
              (extChartAt I (gamma t) (gamma t)) =
          a + Equation.chartChristoffelContraction (I := I) g (gamma t : M) v v
            (extChartAt I (gamma t : M) (gamma t : M)) :=
        congrArg (fun z => a + z) (contr_open (I := I) g U (gamma t) v v)
      _ = 0 := hid

omit [NeZero (Module.finrank ℝ E)] in
theorem geodesicOn_open_iff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (gamma : Real → U) (s : Set Real) :
    Equation.IsGeodesicOn (I := I) (g.restrictOpen (I := I) U) gamma s ↔
      Equation.IsGeodesicOn (I := I) g (fun t => (gamma t : M)) s := by
  constructor
  · intro hgamma t ht
    exact (geodesicEq_open_iff (I := I) g U gamma t).mp (hgamma t ht)
  · intro hgamma t ht
    exact (geodesicEq_open_iff (I := I) g U gamma t).mpr (hgamma t ht)

omit [NeZero (Module.finrank ℝ E)] in
theorem geodesic_open_iff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    [T2Space U] (gamma : Real → U) :
    Equation.IsGeodesic (I := I) (g.restrictOpen (I := I) U) gamma ↔
      Equation.IsGeodesic (I := I) g (fun t => (gamma t : M)) := by
  constructor
  · intro hgamma t
    exact (geodesicEq_open_iff (I := I) g U gamma t).mp (hgamma t)
  · intro hgamma t
    exact (geodesicEq_open_iff (I := I) g U gamma t).mpr (hgamma t)




end DifferentialGeometry.Geometry.Geodesic.Naturality

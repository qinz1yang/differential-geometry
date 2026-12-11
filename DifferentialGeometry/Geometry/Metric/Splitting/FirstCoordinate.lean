module

public import DifferentialGeometry.Geometry.Metric.Splitting.CoordinateLines
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

public section

set_option autoImplicit false

noncomputable section

open Bundle Set WithLp
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Splitting

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem fst_eq_affine_of_line {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MetricSpace Y] (a u : F) (hu : ‖u‖ = 1) (y : Y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (toLp 2 (a + s • u, y) : WithLp 2 (F × Y)).fst =
      (toLp 2 (a + (0 : ℝ) • u, y) : WithLp 2 (F × Y)).fst +
        ((s - 0) / (1 - 0)) • ((toLp 2 (a + (1 : ℝ) • u, y) : WithLp 2 (F × Y)).fst -
          (toLp 2 (a + (0 : ℝ) • u, y) : WithLp 2 (F × Y)).fst) := by
  refine DifferentialGeometry.Geometry.Metric.fst_eq_affine_of_dist_eq_mul (c := fun s => toLp 2 (a + s • u, y))
    (lam := 1) one_pos (fun s _ s' _ => ?_) hs
  have h := (WithLp.isometry_prodMk_right (E := F) y).dist_eq (a + s • u) (a + s' • u)
  rw [h, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu, mul_one,
    Real.norm_eq_abs, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] {r : ℕ∞} {Y : Type*} [MetricSpace Y]

theorem splitting_regularZero_input {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NeZero (Module.finrank ℝ E)]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (F × Y)) :
    ContMDiff I 𝓘(ℝ, F) ((r : ℕ∞ω) + 2) (fun x => (e x).fst) ∧
      ∀ x, (e x).fst = 0 → Function.Surjective (mvfderiv I (fun x => (e x).fst) x) :=
  ⟨contMDiff_splitting_fst g hr hnorm e,
    fun x _ => mvfderiv_splitting_fst_surjective g hr hnorm e x⟩

theorem contMDiff_real_splitting_fst
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (e : M ≃ᵢ WithLp 2 (ℝ × Y)) :
    ContMDiff I 𝓘(ℝ, ℝ) ((r : ℕ∞ω) + 2) (fun x => (e x).fst) :=
  contMDiff_splitting_fst g hr hnorm e

end DifferentialGeometry.Geometry.Metric.Splitting

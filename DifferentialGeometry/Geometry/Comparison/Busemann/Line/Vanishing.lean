module

public import DifferentialGeometry.Geometry.Comparison.Busemann.Line.Basic
public import DifferentialGeometry.Geometry.Comparison.Busemann.Line.Laplacian
public import DifferentialGeometry.Geometry.Comparison.Busemann.Line.Sobolev
public import DifferentialGeometry.Analysis.Elliptic.Barrier.StrongMinimum

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Line

open DifferentialGeometry.Geometry.Comparison.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem _root_.DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.IsMinimizingLine.busemann_add_reverse_eq_zero
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} {γ : ℝ → M}
    (hγ : Geodesic.Minimizing.Line.IsMinimizingLine (I := I) g γ)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (hd : 2 < Module.finrank ℝ E)
    (hRic : RicciBoundedBelow (I := I) g 0) (x : M) :
    busemann (I := I) γ x +
      busemann (I := I) (fun t : ℝ ↦ γ (-t)) x = 0 := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let u : M → ℝ := fun y ↦
    busemann (I := I) γ y +
      busemann (I := I) (fun t : ℝ ↦ γ (-t)) y
  have hu_cont : Continuous u := by
    dsimp only [u]
    exact (continuous_busemann (I := I) hγ.positive_ray).add
      (continuous_busemann (I := I) hγ.negative_ray)
  have hu_nonneg (y : M) : 0 ≤ u y := by
    simpa only [u] using hγ.busemann_add_reverse_nonneg (I := I) y
  have hloc : ∀ α : M, ∃ r : ℝ, 0 < r ∧
      DeGiorgi.MemW1p 2
        (Analysis.Integration.Measure.Chart.chartPushedRaw (I := I) (M := M) α u)
        (Metric.ball (toEuclidean (E := E) (extChartAt I α α)) r) := by
    intro α
    simpa only [u] using
      hγ.exists_busemann_add_reverse_chartPushedRaw_memW1p_on_ball
        (I := I) (p := 2) hEnorm α
  have hd_lap : 0 < Module.finrank ℝ E - 1 := by omega
  have hu_lap : Analysis.Elliptic.WeakLaplacian.IsLaplacianLEDistributionalOn (I := I) g u (fun _ : M ↦ 0) univ := by
    simpa only [u] using
      hγ.busemann_add_reverse_isLaplacianLEDistributionalOn
        (I := I) hEnorm hd_lap hRic
  have hu_zero : u (γ 0) = 0 := by
    simpa only [u] using hγ.busemann_add_reverse_at_zero (I := I)
  simpa only [u] using
    Analysis.Elliptic.Barrier.eq_zero_of_isLaplacianLE_of_nonneg_of_eq_zero
      (I := I) g hd hu_cont hu_nonneg hloc hu_lap (γ 0) hu_zero x

end DifferentialGeometry.Geometry.Comparison.Busemann.Line

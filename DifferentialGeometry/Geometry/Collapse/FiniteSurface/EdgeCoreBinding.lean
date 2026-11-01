import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeCoreLevelKernels
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.EdgeCoreSmoothDisk
import DifferentialGeometry.Geometry.Collapse.FiniteSurface.LevelSetDiskTopology

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Function Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Surface
open DifferentialGeometry.Geometry.FiniteSoul

local notation "E2" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {Z : Type*} [MetricSpace Z] [ChartedSpace E2 Z] [IsManifold (𝓡 2) ∞ Z]
  [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z]

omit [RiemannianBundle (fun x : Z => TangentSpace (𝓡 2) x)] [IsRiemannianManifold (𝓡 2) Z]
  [CompleteSpace Z] [ConnectedSpace Z] in
theorem one_half_lt_mvfderiv_of_gradient {r : ℕ∞}
    (k : ContMDiffRiemannianMetric (𝓡 2) ((r : ℕ∞ω) + 1) E2 (TangentSpace (𝓡 2) : Z → Type _))
    {F : Z → ℝ} {y : Z} {v V : TangentSpace (𝓡 2) y} {ε : ℝ} (hε : ε ≤ 1)
    (hgrad : |mvfderiv (𝓡 2) F y V + k.inner y v V| ≤ ε / 25 * Real.sqrt (k.inner y V V))
    (hVR : k.inner y V V < 2 ^ 2) (hVv : k.inner y V v < -(3 / 4)) :
    1 / 2 < mvfderiv (𝓡 2) F y V := by
  have h3 : k.inner y v V = k.inner y V v := k.symm y v V
  have h4 : Real.sqrt (k.inner y V V) < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (k.inner_self_nonneg' y V) hVR
  have h5 := abs_le.1 hgrad
  rw [h3] at h5
  have h6 : ε / 25 * Real.sqrt (k.inner y V V) ≤ 1 / 25 * 2 := by
    have h7 : 0 ≤ Real.sqrt (k.inner y V V) := Real.sqrt_nonneg _
    have h8 : ε / 25 ≤ 1 / 25 := by linarith
    nlinarith
  linarith [h5.1]

end DifferentialGeometry.Geometry.Collapse

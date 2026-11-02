import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
import DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution
import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.Curvature
import DifferentialGeometry.Analysis.Multilinear.Coordinates.ModelBasis
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.SectionalLimit

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ContDiff
open DifferentialGeometry.Analysis
open DifferentialGeometry.CheegerGromovCompactness (MapCPConvergenceOn
  tendstoUniformlyOn_of_cPConvergence)

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem nonneg_coefficientRm04_of_eventual_sectional_lower_bound {U D : Set E}
    (hU : IsOpen U) (hDU : D ⊆ U) {B : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {b : E → E →L[ℝ] E →L[ℝ] ℝ} (hB : ∀ i, ContDiffOn ℝ 2 (B i) U)
    (hb : ContDiffOn ℝ 2 b U) (hconv : MapCPConvergenceOn D 2 B b)
    (hpos : ∀ w ∈ D, ∀ v : E, v ≠ 0 → 0 < b w v v) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hlow : ∀ᶠ i in atTop, ∀ w ∈ D, ∀ v u : E,
      -ε i * (B i w v v * B i w u u - (B i w v u) ^ 2) ≤ coefficientRm04 (B i) w v u u v) :
    ∀ w ∈ D, ∀ v u : E, 0 ≤ coefficientRm04 b w v u u v := by
  apply DifferentialGeometry.Geometry.Metric.nonneg_coefficientRm04_of_tendsto_jet2
    hU hDU hB hb
  · intro w hw
    exact tendsto_jet2_of_mapCPConvergenceOn hU hDU hB hb hconv hw
  · exact hpos
  · exact hε
  · exact hlow

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end DifferentialGeometry.Analysis

import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SliceDefectQuad_S45
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.RmSurvivor_S56

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem scalar_le_neg_of_quad_defect_S56 {P : OrientedThreeStage.{u}} (g : P.Metric)
    (q : P.Carrier) {c η : ℝ} (hc : 0 < c)
    (hdef : ∀ V : TangentSpace ThreeModel q,
      |2 * c * ricciTensor g q V V + g.inner q V V| ≤ η * g.inner q V V) :
    metricScalarAt g q ≤ -(3 / (2 * c)) * (1 - η) := by
  have hdim : Module.finrank ℝ (TangentSpace ThreeModel q) = 3 := by
    change Module.finrank ℝ ThreeSpace = 3
    simp [ThreeSpace]
  obtain ⟨basis, horth⟩ := exists_orthonormalBasisAt g q hdim
  have hON : ∀ i j, g.inner q (basis i) (basis j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [horth i j]
    rfl
  rw [metricScalarAt_eq_orthonormal_trace g q basis hON]
  have hi : ∀ i : Fin 3, ricciTensor g q (basis i) (basis i) ≤ -(1 - η) / (2 * c) := by
    intro i
    have h1 := hdef (basis i)
    have h2 : g.inner q (basis i) (basis i) = 1 := by rw [hON i i]; simp
    rw [h2, mul_one] at h1
    have h3 := (abs_le.mp h1).2
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  calc ∑ i : Fin 3, ricciTensor g q (basis i) (basis i)
      ≤ ∑ _i : Fin 3, -(1 - η) / (2 * c) := Finset.sum_le_sum fun i _ => hi i
    _ = -(3 / (2 * c)) * (1 - η) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

theorem scalar_nonpos_of_quad_defect_S56 {P : OrientedThreeStage.{u}} (g : P.Metric)
    (q : P.Carrier) {c η : ℝ} (hc : 0 < c) (hη : η ≤ 1)
    (hdef : ∀ V : TangentSpace ThreeModel q,
      |2 * c * ricciTensor g q V V + g.inner q V V| ≤ η * g.inner q V V) :
    metricScalarAt g q ≤ 0 := by
  refine (scalar_le_neg_of_quad_defect_S56 g q hc hdef).trans ?_
  have : 0 ≤ 3 / (2 * c) * (1 - η) := mul_nonneg (by positivity) (by linarith)
  linarith

theorem scalar_nonpos_of_slice_defect_S56 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {T : ObservationTower P g} (s : RegularSlice T) (q : s.stage.Carrier)
    (hD : NormalizedRicciDefect_S13 s q ≤ 1) : metricScalarAt s.metric q ≤ 0 :=
  scalar_nonpos_of_quad_defect_S56 s.metric q s.positive hD (slice_defect_quad_S45 s q)

end DifferentialGeometry.RicciFlow.LongTime

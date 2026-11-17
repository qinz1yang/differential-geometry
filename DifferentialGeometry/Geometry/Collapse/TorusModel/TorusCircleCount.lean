module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.CircleCentres

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

section Count

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (N : ℕ)
  (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R)

include hL0 hL1 in
theorem torCentres_ncard_le (hR : 0 < R) (x : DifferentialGeometry.FlatTorus.Tor Λ) :
    (DifferentialGeometry.FlatTorus.torCentres Λ R N ∩ {j | dist x j < 200 * R}).ncard ≤ 401 * 401 := by
  have h := DifferentialGeometry.FlatTorus.TorusPeriods.ncard_le
    (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) hR N hL0 hL1 x
  dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods, DifferentialGeometry.FlatTorus.TorusPeriods.centres,
    DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h ⊢
  rw [DifferentialGeometry.FlatTorus.torCentres_eq_image Λ R N] at h
  change (DifferentialGeometry.FlatTorus.torCentres Λ R N ∩ {j | dist x j < 200 * R}).ncard ≤ 401 ^ 2 at h
  simpa only [pow_two] using h

end Count

end DifferentialGeometry.Geometry.Collapse

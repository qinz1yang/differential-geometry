module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspBoundaryBandUpperDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem CuspEmbedding.image_subset_ball_flat {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) (hδ : -1 < δ) {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    {r : ℝ} (hr : 0 < r) :
    e.toFun '' {p' : CuspHalfSpace | p' ∈ cuspDomain ∧ (p.2.val 0 - p'.2.val 0) ^ 2 +
        (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2 <
          (r / Real.sqrt (1 + δ)) ^ 2} ⊆
      {y | riemannianEDistOf g (e.toFun p) y < ENNReal.ofReal r} := by
  rintro _ ⟨p', ⟨hp'd, hQ⟩, rfl⟩
  have hlam : 0 < Real.sqrt (1 + δ) := Real.sqrt_pos.mpr (by linarith)
  refine lt_of_le_of_lt (e.riemannianEDistOf_le_flat hp hp'd) ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hr]
  have hsq : Real.sqrt ((p.2.val 0 - p'.2.val 0) ^ 2 +
      (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2) < r / Real.sqrt (1 + δ) :=
    (Real.sqrt_lt' (by positivity)).mpr hQ
  calc Real.sqrt (1 + δ) * Real.sqrt ((p.2.val 0 - p'.2.val 0) ^ 2 +
        (riemannianEDistOf e.cusp.torusMetric p.1 p'.1).toReal ^ 2)
      < Real.sqrt (1 + δ) * (r / Real.sqrt (1 + δ)) := mul_lt_mul_of_pos_left hsq hlam
    _ = r := by field_simp

end DifferentialGeometry.Geometry.Collapse

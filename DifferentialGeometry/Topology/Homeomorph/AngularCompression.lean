module

public import DifferentialGeometry.Topology.Homeomorph.AffinePeriodicCompression
public import DifferentialGeometry.Topology.LoopSpace.AffineLift
public import DifferentialGeometry.Topology.LoopSpace.RadialHomeomorphism
public import DifferentialGeometry.Topology.LoopSpace.RadialHomeomorphism.Plane

@[expose] public section

section

noncomputable section
open Set
open scoped NNReal

namespace DifferentialGeometry.Topology
open DifferentialGeometry.Analysis

theorem exists_radial_homeomorph_compressing_circle_arc
    {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∃ e : ℂ ≃ₜ ℂ, e 0 = 0 ∧ (∀ z, ‖e z‖ = ‖z‖) ∧
      ∀ t ∈ Icc (0 : ℝ) (3 / 4), ∀ r : ℝ, 0 < r →
        e (r • (AddCircle.toCircle (t : loopCircle) : ℂ)) =
          r • (AddCircle.toCircle ((q * t : ℝ) : loopCircle) : ℂ) := by
  obtain ⟨F, L, hFp, hF, hFi, hFt⟩ := exists_affinePeriodic_homeomorph_eq_mul_on_Icc hq hq1
  let κ := affineCircleHomeomorph F hFp
  obtain ⟨hκ, hκi⟩ := affineCircleHomeomorph_lipschitz F hFp hF hFi
  obtain ⟨K, hK⟩ := geometricCircleHomeomorph_lipschitz κ hκ
  obtain ⟨L', hL'⟩ := geometricCircleHomeomorph_lipschitz κ.symm hκi
  rw [← geometricCircleHomeomorph_symm] at hL'
  let e := radialHomeomorph (geometricCircleHomeomorph κ) hK hL'
  refine ⟨e, radialExtension_zero _, radialHomeomorph_norm _ _ _, ?_⟩
  intro t ht r hr
  change radialExtension (geometricCircleHomeomorph κ)
    (r • (AddCircle.toCircle (t : loopCircle) : ℂ)) = _
  rw [radialExtension, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
    radialDirection_pos_smul hr, geometricCircleHomeomorph_boundary]
  change r • (AddCircle.toCircle (affineCircleHomeomorph F hFp (t : loopCircle)) : ℂ) = _
  rw [show affineCircleHomeomorph F hFp (t : loopCircle) = (F t : loopCircle) from rfl,
    hFt t ht]


end DifferentialGeometry.Topology

end

end

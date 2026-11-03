module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ThinRegions

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.ProjectiveOrthogonalGroup

theorem locallyFinite_thinRegion_three (Γ : Subgroup (PO 3 1))
    (hΓ : IsDiscrete (SetLike.coe Γ)) (r : ℝ) :
    LocallyFinite (OrbifoldThinRegions.thinRegion (by norm_num : 1 ≤ 3) Γ r) :=
  OrbifoldThinRegions.locallyFinite_thinRegion (by norm_num) Γ hΓ r

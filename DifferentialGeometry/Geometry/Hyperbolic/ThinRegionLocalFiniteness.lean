module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ThinRegions

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal

theorem locallyFinite_thinRegion_three (Γ : Subgroup (PO 3 1))
    (hΓ : IsDiscrete (SetLike.coe Γ)) (r : ℝ) :
    LocallyFinite (DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.thinRegion (by norm_num : 1 ≤ 3) Γ r) :=
  DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.locallyFinite_thinRegion (by norm_num) Γ hΓ r

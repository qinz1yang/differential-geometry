module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRestrictionBack

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem smallParabolicCurvature_iff_traced
    {H : ObservedHistory.{u}} {t : Icc (0 : ℝ) H.horizon} {p : (H.stageAt t).Carrier} {r : ℝ} :
    hasSmallParabolicCurvature H t p r ↔
      H.isTracedRegion t p r (r ^ 2) ((Real.sqrt 3 * r) ^ 2)⁻¹ := by
  constructor
  · rintro ⟨hr, a, hat, ha, htrace⟩
    refine ⟨hr, sq_pos_of_pos hr, a, hat, ha, ?_⟩
    intro x hx
    obtain ⟨A, hA⟩ := htrace x hx
    exact ⟨A, (A.isRmControlled_iff_isRmBoundedBy (by positivity)).mp hA⟩
  · rintro ⟨hr, -, a, hat, ha, htrace⟩
    refine ⟨hr, a, hat, ha, ?_⟩
    intro x hx
    obtain ⟨A, hA⟩ := htrace x hx
    exact ⟨A, (A.isRmControlled_iff_isRmBoundedBy (by positivity)).mpr hA⟩

theorem small_parabolic_curvature_restrict_iff
    {H : ObservedHistory.{u}} {cut : Icc (0 : ℝ) H.horizon}
    {t : Icc (0 : ℝ) (H.restrict cut).horizon} {p : ((H.restrict cut).stageAt t).Carrier}
    {r : ℝ} :
    hasSmallParabolicCurvature (H.restrict cut) t p r ↔
      hasSmallParabolicCurvature H (LongTime.restrictTime H cut t)
        (LongTime.restrictPoint H cut t p) r := by
  rw [smallParabolicCurvature_iff_traced, smallParabolicCurvature_iff_traced]
  exact LongTime.isTracedRegion_restrict_iff_of_observedHistory H cut t p r (r ^ 2) ((Real.sqrt 3 * r) ^ 2)⁻¹

end DifferentialGeometry.RicciFlow.LongTime

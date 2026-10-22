import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.TraceRestrictionBack_CX2

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem smallParabolicCurvature_iff_traced_CXSP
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

theorem smallParabolicCurvature_restrict_iff_CXSP
    {H : ObservedHistory.{u}} {cut : Icc (0 : ℝ) H.horizon}
    {t : Icc (0 : ℝ) (H.restrict cut).horizon} {p : ((H.restrict cut).stageAt t).Carrier}
    {r : ℝ} :
    hasSmallParabolicCurvature (H.restrict cut) t p r ↔
      hasSmallParabolicCurvature H (LongTime.restrictTime_CX2 H cut t)
        (LongTime.restrictPoint_CX2 H cut t p) r := by
  rw [smallParabolicCurvature_iff_traced_CXSP, smallParabolicCurvature_iff_traced_CXSP]
  exact LongTime.isTracedRegion_restrict_iff_CX2 H cut t p r (r ^ 2) ((Real.sqrt 3 * r) ^ 2)⁻¹

end DifferentialGeometry.RicciFlow.LongTime

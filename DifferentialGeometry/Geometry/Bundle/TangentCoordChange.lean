module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

noncomputable section

open Set
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

omit [IsManifold IM ∞ M] in
theorem fderiv_chartChange_eq_tangentCoordChange_at [IsManifold IM 1 M] {x₀ x z : M}
    (hz : z ∈ (extChartAt IM x).source ∩ (extChartAt IM x₀).source)
    (hzi : ModelWithCorners.IsInteriorPoint IM z) :
    fderiv ℝ ((extChartAt IM x₀) ∘ (extChartAt IM x).symm) ((extChartAt IM x) z) =
      tangentCoordChange IM x x₀ z := by
  have hw : HasFDerivWithinAt ((extChartAt IM x₀) ∘ (extChartAt IM x).symm)
      (tangentCoordChange IM x x₀ z) (range IM) ((extChartAt IM x) z) := by
    simpa using hasFDerivWithinAt_tangentCoordChange (I := IM) (x := x) (y := x₀) (z := z) hz
  have hmem : (extChartAt IM x) z ∈ interior (range IM) := by
    have htarget : (extChartAt IM x) z ∈ interior ((extChartAt IM x).target) :=
      (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := IM) (n := 1)
        (e := (chartAt HM x)) (hn := by norm_num)
        (he := chart_mem_atlas (H := HM) x)
        (hx := by simpa [extChartAt_source] using hz.1)).1 hzi
    exact interior_mono (by intro y hy; rw [extChartAt_target] at hy; exact hy.2) htarget
  exact (hw.hasFDerivAt (mem_interior_iff_mem_nhds.mp hmem)).fderiv

theorem fderiv_chartChange_eq_tangentCoordChange {x₀ x : M}
    (hx : x ∈ (extChartAt IM x₀).source) (hxi : ModelWithCorners.IsInteriorPoint IM x) :
    fderiv ℝ ((extChartAt IM x₀) ∘ (extChartAt IM x).symm) ((extChartAt IM x) x) =
      tangentCoordChange IM x x₀ x :=
  fderiv_chartChange_eq_tangentCoordChange_at ⟨by simp, hx⟩ hxi

theorem fderiv_chartChange_rev_eq_tangentCoordChange {x₀ x : M}
    (hx : x ∈ (extChartAt IM x₀).source) (hxi : ModelWithCorners.IsInteriorPoint IM x) :
    fderiv ℝ ((extChartAt IM x) ∘ (extChartAt IM x₀).symm) ((extChartAt IM x₀) x) =
      tangentCoordChange IM x₀ x x :=
  fderiv_chartChange_eq_tangentCoordChange_at (x₀ := x) (x := x₀) (z := x)
    ⟨hx, by simp⟩ hxi

omit [IsManifold IM ∞ M] in
theorem continuousLinearMapAt_comp_symmL_eq_tangentCoordChange [IsManifold IM 1 M]
    {p q z : M} (hp : z ∈ (extChartAt IM p).source) (hq : z ∈ (extChartAt IM q).source) :
    (trivializationAt EM (TangentSpace IM) q).continuousLinearMapAt ℝ z ∘L
        (trivializationAt EM (TangentSpace IM) p).symmL ℝ z =
      tangentCoordChange IM p q z := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (by simpa
    [extChartAt_source] using hq),
    TangentBundle.symmL_trivializationAt_eq_core (by simpa [extChartAt_source] using hp)]
  apply ContinuousLinearMap.ext
  intro v
  have hz : z ∈ (extChartAt IM p).source ∩ (extChartAt IM z).source ∩
      (extChartAt IM q).source := ⟨⟨hp, by simp⟩, hq⟩
  change tangentCoordChange IM z q z (tangentCoordChange IM p z z v) =
    tangentCoordChange IM p q z v
  exact tangentCoordChange_comp (w := p) (x := z) (y := q) (z := z) hz

omit [IsManifold IM ∞ M] in
theorem symmL_coordChange [IsManifold IM 1 M] {p q x : M}
    (hp : x ∈ (extChartAt IM p).source) (hq : x ∈ (extChartAt IM q).source)
    (v : EM) :
    (trivializationAt EM (TangentSpace IM) q).symmL ℝ x
        (tangentCoordChange IM p q x v) =
      (trivializationAt EM (TangentSpace IM) p).symmL ℝ x v := by
  rw [← continuousLinearMapAt_comp_symmL_eq_tangentCoordChange (p := p) (q := q) hp hq]
  exact Bundle.Trivialization.symmL_continuousLinearMapAt (R := ℝ)
    (trivializationAt EM (TangentSpace IM) q)
    (by simpa [extChartAt_source] using hq)
    ((trivializationAt EM (TangentSpace IM) p).symmL ℝ x v)

end DifferentialGeometry

end

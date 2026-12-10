module

public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem eq_of_chartGramMatrix_eq
    (g h : SmoothRiemannianMetric I M)
    (hgram : ∀ (x : M) (i j : Fin (Module.finrank Real E)),
      DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g x x i j =
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) h x x i j) :
    g = h := by
  have hinner : g.inner = h.inner := by
    funext x
    have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
    let basis := DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) x hx
    have hb (i j : Fin (Module.finrank Real E)) :
        g.inner x (basis i) (basis j) = h.inner x (basis i) (basis j) := by
      simpa only [basis, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply] using
        hgram x i j
    have hcoe : (g.inner x).toLinearMap = (h.inner x).toLinearMap := by
      apply Module.Basis.ext basis
      intro i
      have hrow : ((g.inner x) (basis i)).toLinearMap =
          ((h.inner x) (basis i)).toLinearMap := by
        apply Module.Basis.ext basis
        intro j
        exact hb i j
      ext z
      exact LinearMap.congr_fun hrow z
    ext v w
    have hv := LinearMap.congr_fun hcoe v
    exact congrArg (fun eta => eta w) hv
  cases g with
  | mk gi gsymm gpos gvon gcont =>
    cases h with
    | mk hi hsymm hpos hvon hcont =>
      cases hinner
      rfl

end DifferentialGeometry.Geometry.Metric

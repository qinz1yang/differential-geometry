module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Projection
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Ramps
public import DifferentialGeometry.Analysis.Integration.LipschitzIntegralBound

public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.CurveShortening

open DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

end DifferentialGeometry.Geometry.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

private theorem deriv_add_period_real {F : ℝ → ℝ} (hF : ∀ z, F (z + 1) = F z) (x : ℝ) :
    deriv F (x + 1) = deriv F x := by
  have hfun : (fun z => F (z + 1)) = F := funext hF
  rw [← deriv_comp_add_const (f := F) (a := 1) (x := x), hfun]

namespace CurveMap

omit [CompleteSpace E] in
theorem curvatureSq_add_period (g : ℝ → SmoothRiemannianMetric I Q)
    (c : CurveMap Q) (J : Set ℝ) (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    c.curvatureSq g (x + 1) t = c.curvatureSq g x t := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun y => c.lift y t) (x + 1) :=
    (contMDiffOn_univ.mp (c.space_slice_contMDiffOn (I := I) J hc t ht)).mdifferentiableAt
      (by simp)
  have hsp : c.speed g (x + 1) t = c.speed g x t := c.speed_add_period g t x hγ
  have hper : c.curvatureSq g (x + 1) t * c.speed g (x + 1) t =
      c.curvatureSq g x t * c.speed g x t :=
    CurveMap.curvatureSq_speed_periodic g c J hc hi t ht x
  rw [hsp] at hper
  have hpos : c.speed g x t ≠ 0 := by
    rw [CurveMap.speed]
    exact ne_of_gt (Real.sqrt_pos.mpr ((g t).pos (c.lift x t) (c.X x t) (hi x t ht)))
  exact mul_right_cancel₀ hpos hper

end CurveMap

namespace ProductCurve

variable (c : ProductCurve Q) (g : ℝ → SmoothRiemannianMetric I Q) (lambda : ℝ)

theorem curvatureSq_add_period [SigmaCompactSpace Q] [T2Space Q] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (x : ℝ) :
    c.curvatureSq g lambda (x + 1) t = c.curvatureSq g lambda x t := by
  have hsp : ∀ z, c.speed g lambda (z + 1) t = c.speed g lambda z t :=
    speed_add_period c g lambda hc.smooth t ht
  have hang : ∀ z, c.angle g lambda (z + 1) t = c.angle g lambda z t :=
    angle_add_period c g lambda hc.smooth t ht
  have hpe : ∀ z, c.horizontalSpeedFraction g lambda (z + 1) t =
      c.horizontalSpeedFraction g lambda z t :=
    fun z => by simp only [horizontalSpeedFraction, hang z]
  have hdpe : deriv (fun z => c.horizontalSpeedFraction g lambda z t) (x + 1) =
      deriv (fun z => c.horizontalSpeedFraction g lambda z t) x :=
    deriv_add_period_real hpe x
  rw [curvatureSq_eq c g lambda hlambda hc hi (x + 1) t ht,
    curvatureSq_eq c g lambda hlambda hc hi x t ht]
  set F : ℝ → ℝ := fun z => (c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z with hFdef
  have hFper : ∀ z, F (z + 1) = F z := by
    intro z
    simp only [hFdef, hsp z, deriv_y_add_period c t z]
  have hFd : deriv F (x + 1) = deriv F x := deriv_add_period_real hFper x
  have hproj := CurveMap.curvatureSq_add_period g c.projection J hc.smooth.1 hi t ht x
  rw [hsp x, hpe x, hdpe, hFd, hproj]

theorem sliceRegularity [SigmaCompactSpace Q] [T2Space Q] [I.Boundaryless]
    (hlambda : 0 < lambda) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (hi : c.projection.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) :
    ProductCurve.SliceRegularity c g lambda t where
  speed_continuous := (speed_contDiff c g lambda hc.smooth hi t ht).continuous
  curvatureSq_continuous := curvatureSq_continuous c g lambda hlambda hc hi t ht
  curvatureSq_speed_periodic := fun x => by
    change c.curvatureSq g lambda (x + 1) t * c.speed g lambda (x + 1) t =
      c.curvatureSq g lambda x t * c.speed g lambda x t
    rw [curvatureSq_add_period c g lambda hlambda hc hi t ht x,
      speed_add_period c g lambda hc.smooth t ht x]

end ProductCurve

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

namespace DifferentialGeometry.RicciFlow.Extinction.Families

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [SigmaCompactSpace Q] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [hConnected : ConnectedSpace Q] [hBoundary : I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}

include hT2 hCompact hConnected hBoundary

end DifferentialGeometry.RicciFlow.Extinction.Families

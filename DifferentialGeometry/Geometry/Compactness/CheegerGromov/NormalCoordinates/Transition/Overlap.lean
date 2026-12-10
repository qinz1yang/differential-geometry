module

public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Basic
public import DifferentialGeometry.Geometry.Comparison.NormalCoordinates.Smoothness

@[expose] public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition


open _root_.Bundle
open scoped _root_.Manifold ContDiff _root_.Bundle
open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Geometry.Exponential

universe u uE uH

section Raw

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def NormalOverlapOn
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) (U : Set E) : Prop :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  ∀ z : E, z ∈ U →
    z ∈ (Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x).source ∧
      Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z ∈
        (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).source

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTransition_contDiffOn
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M) {U : Set E}
    (hUx :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z) U
        ((fun v : E =>
          (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) ''
            Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (NormalCoordinates.Metric.normalTransition (I := I) Y x y) U := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [← contMDiffOn_iff_contDiffOn]
  have hexp : ContMDiffOn 𝓘(ℝ, E) I ∞
      (fun z => Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z) U :=
    (NormalCoordinates.Metric.exp_map_diffeo_cont_mdiff_on_exp_ball (I := I) Y x).mono hUx
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y)
      ((fun v : E =>
        (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) ''
          Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y)) :=
    Comparison.NormalCoordinates.normal_chart_at_cont_mdiff_on_infty (I := I) Y.metric y
  exact hchart.comp hexp hmaps

omit [NeZero (Module.finrank Real E)] in
theorem normalOverlap_of_map
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M)
    {U V : Set E}
    (hUx :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric x))
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z) U
        ((fun v : E =>
          (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) '' V)) :
    NormalOverlapOn (I := I) Y x y U := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  have hzx : z ∈ (Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x (by
      simpa only [Metric.mem_ball, dist_zero_right] using hUx hz)
  refine ⟨hzx, ?_⟩
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  change (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M) =
    Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z at hvz
  have hvy : v ∈ (Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric y).source :=
    mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric y (by
      simpa only [Metric.mem_ball, dist_zero_right] using hVy hv)
  rw [Comparison.NormalCoordinates.normalChartAt_source_eq]
  rw [← hvz, ← Comparison.NormalCoordinates.expMapDiffeo_apply_eq (I := I) Y.metric y hvy]
  exact (Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric y).map_source hvy

omit [NeZero (Module.finrank Real E)] in
theorem normalTransition_mapsTo
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M)
    {U V : Set E}
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (expMapC2Radius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z) U
        ((fun v : E =>
          (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M)) '' V)) :
    Set.MapsTo (NormalCoordinates.Metric.normalTransition (I := I) Y x y) U V := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  change (expMap (I := I) Y.metric y (show TangentSpace I y from v) : Y.M) =
    Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z at hvz
  have hvy : v ∈ (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).target :=
    ball_subset_normalChartAt_target (I := I) Y.metric y (by
      simpa only [Metric.mem_ball, dist_zero_right] using hVy hv)
  change Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y
      (Comparison.NormalCoordinates.expMapDiffeo (I := I) Y.metric x z) ∈ V
  rw [← hvz, ← Comparison.NormalCoordinates.normalChartAt_symm_apply (I := I) Y.metric y hvy]
  rw [Comparison.NormalCoordinates.normalChartAt_right_inv (I := I) Y.metric y hvy]
  exact hv

omit [NeZero (Module.finrank Real E)] in
theorem NormalOverlapOn.decode
    {Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {x y : Y.M}
    {U : Set E} (h : NormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).symm
        (NormalCoordinates.Metric.normalTransition (I := I) Y x y z) =
      (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨_hzx, hzy⟩ := h z hz
  change (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z ∈
    (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).source at hzy
  change (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).symm
      (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y
        ((Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z)) =
    (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z
  exact Comparison.NormalCoordinates.normalChartAt_left_inv (I := I) Y.metric y hzy

omit [NeZero (Module.finrank Real E)] in
theorem NormalOverlapOn.cancel
    {Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {x y : Y.M}
    {U : Set E} (h : NormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    NormalCoordinates.Metric.normalTransition (I := I) Y y x
        (NormalCoordinates.Metric.normalTransition (I := I) Y x y z) = z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨hzx, hzy⟩ := h z hz
  change (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z ∈
    (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).source at hzy
  have hzt : z ∈ (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).target := by
    rwa [Comparison.NormalCoordinates.normalChartAt_target_eq]
  change Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x
      ((Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y).symm
        (Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric y
          ((Comparison.NormalCoordinates.normalChartAt (I := I) Y.metric x).symm z))) = z
  rw [Comparison.NormalCoordinates.normalChartAt_left_inv (I := I) Y.metric y hzy]
  exact Comparison.NormalCoordinates.normalChartAt_right_inv (I := I) Y.metric x hzt

end Raw

section Framed

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def FramedNormalOverlapOn
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) (U : Set E) : Prop :=
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  ∀ z : E, z ∈ U →
    z ∈ (framedExpDiffeo (I := I) Y.metric x).source ∧
      framedExpDiffeo (I := I) Y.metric x z ∈
        (framedChartAt (I := I) Y.metric y).source

private theorem mem_framed_source
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x : Y.M) {z : E}
    (hz :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      z ∈ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric x)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    z ∈ (framedExpDiffeo (I := I) Y.metric x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [framedExp_source]
  apply mem_expMapDiffeo_source_of_norm_lt_radius (I := I) Y.metric x
  apply norm_lt_expMapC2Radius_of_sqrt_inner_lt (I := I) Y.metric x
  calc
    Real.sqrt
        (Y.metric.inner x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (normalFrame (I := I) Y.metric x z))
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (normalFrame (I := I) Y.metric x z))) =
      Real.sqrt
        (Y.metric.inner x (normalFrame (I := I) Y.metric x z)
          (normalFrame (I := I) Y.metric x z)) := by
            rfl
    _ = ‖z‖ := normalFrame_sqrt (I := I) Y.metric x z
    _ < metricCoerciveExpRadius (I := I) Y.metric x := hz

theorem framedOverlap_of_map
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) {U V : Set E}
    (hUx :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric x))
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => framedExpDiffeo (I := I) Y.metric x z) U
        (framedExpMap (I := I) Y.metric y '' V)) :
    FramedNormalOverlapOn (I := I) Y x y U := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  have hzx : z ∈ (framedExpDiffeo (I := I) Y.metric x).source :=
    mem_framed_source (I := I) Y x (hUx hz)
  refine ⟨hzx, ?_⟩
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  have hvy : v ∈ (framedExpDiffeo (I := I) Y.metric y).source :=
    mem_framed_source (I := I) Y y (hVy hv)
  have heq : framedExpDiffeo (I := I) Y.metric y v =
      framedExpDiffeo (I := I) Y.metric x z :=
    (framedExp_eq_expMap (I := I) Y.metric y hvy).trans hvz
  rw [← heq]
  exact (framedExpDiffeo (I := I) Y.metric y).map_source hvy

theorem framedTransition_mapsTo
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (x y : Y.M) {U V : Set E}
    (hVy :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      V ⊆ Metric.ball (0 : E) (metricCoerciveExpRadius (I := I) Y.metric y))
    (hmaps :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      Set.MapsTo (fun z => framedExpDiffeo (I := I) Y.metric x z) U
        (framedExpMap (I := I) Y.metric y '' V)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Set.MapsTo (framedTransition (I := I) Y.metric x y) U V := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro z hz
  obtain ⟨v, hv, hvz⟩ := hmaps hz
  have hvy : v ∈ (framedExpDiffeo (I := I) Y.metric y).source :=
    mem_framed_source (I := I) Y y (hVy hv)
  have hvTarget : v ∈ (framedChartAt (I := I) Y.metric y).target := by
    change v ∈ (framedExpDiffeo (I := I) Y.metric y).source
    exact hvy
  have heq : framedExpDiffeo (I := I) Y.metric y v =
      framedExpDiffeo (I := I) Y.metric x z :=
    (framedExp_eq_expMap (I := I) Y.metric y hvy).trans hvz
  rw [framedTrans_apply]
  rw [← heq]
  change framedChartAt (I := I) Y.metric y
      ((framedChartAt (I := I) Y.metric y).symm v) ∈ V
  exact (framedChartAt (I := I) Y.metric y).right_inv hvTarget |>.symm ▸ hv

omit [NeZero (Module.finrank Real E)] in
theorem FramedNormalOverlapOn.decode
    {Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {x y : Y.M} {U : Set E}
    (h : FramedNormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (framedChartAt (I := I) Y.metric y).symm
        (framedTransition (I := I) Y.metric x y z) =
      (framedChartAt (I := I) Y.metric x).symm z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨_hzx, hzy⟩ := h z hz
  change (framedChartAt (I := I) Y.metric y).symm
      (framedChartAt (I := I) Y.metric y
        ((framedChartAt (I := I) Y.metric x).symm z)) =
    (framedChartAt (I := I) Y.metric x).symm z
  exact (framedChartAt (I := I) Y.metric y).left_inv hzy

omit [NeZero (Module.finrank Real E)] in
theorem FramedNormalOverlapOn.cancel
    {Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)}
    {x y : Y.M} {U : Set E}
    (h : FramedNormalOverlapOn (I := I) Y x y U)
    {z : E} (hz : z ∈ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    framedTransition (I := I) Y.metric y x
        (framedTransition (I := I) Y.metric x y z) = z := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  obtain ⟨hzx, hzy⟩ := h z hz
  have hzt : z ∈ (framedChartAt (I := I) Y.metric x).target := by
    change z ∈ (framedExpDiffeo (I := I) Y.metric x).source
    exact hzx
  rw [framedTrans_apply]
  change framedChartAt (I := I) Y.metric x
      ((framedChartAt (I := I) Y.metric y).symm
        (framedTransition (I := I) Y.metric x y z)) = z
  rw [h.decode hz]
  have hxInv := (framedChartAt (I := I) Y.metric x).right_inv hzt
  exact hxInv

end Framed


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Transition

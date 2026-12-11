module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeStatic
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section HamiltonIvey

variable {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [T2Space X]

theorem inFixedHamiltonIveyRegion_scaleMetric_inv_iff
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X} {μ : ℝ} (hμ : 0 < μ) {a : ℝ} {x : X} :
    Surgery.Topology.InFixedHamiltonIveyRegion (scaleMetric μ⁻¹ (inv_pos.mpr hμ) g) a x ↔
      Surgery.Topology.InFixedHamiltonIveyRegion g (μ * a) x := by
  rw [Surgery.Topology.inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion,
    Surgery.Topology.inFixedHamiltonIveyRegion_iff_mem_fixedHamiltonIveyRegion, metricScalarAt_scaleMetric,
    DifferentialGeometry.Geometry.Curvature.leastCurvatureOperatorEigenvalueAt_scaleMetric]
  have h := mem_fixedHamiltonIveyRegion_scale_iff (inv_pos.mpr hμ) (μ * a) (metricScalarAt g x)
    (2 * leastCurvatureOperatorEigenvalueAt g x (metricAlgebraicCurvatureTensorAt g x))
  rw [inv_mul_cancel_left₀ hμ.ne'] at h
  rw [← h]
  have hp : ((μ⁻¹)⁻¹ * metricScalarAt g x, 2 * (leastCurvatureOperatorEigenvalueAt g x
      (metricAlgebraicCurvatureTensorAt g x) / μ⁻¹)) =
      (metricScalarAt g x / μ⁻¹, 2 * leastCurvatureOperatorEigenvalueAt g x
        (metricAlgebraicCurvatureTensorAt g x) / μ⁻¹) := by
    refine Prod.ext ?_ ?_
    · change (μ⁻¹)⁻¹ * metricScalarAt g x = metricScalarAt g x / μ⁻¹
      rw [div_eq_mul_inv, mul_comm]
    · change 2 * (leastCurvatureOperatorEigenvalueAt g x
        (metricAlgebraicCurvatureTensorAt g x) / μ⁻¹) = 2 * leastCurvatureOperatorEigenvalueAt g x
          (metricAlgebraicCurvatureTensorAt g x) / μ⁻¹
      rw [mul_div_assoc]
  rw [hp]

end HamiltonIvey

namespace OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

private local instance _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.stageSecondCountable : SecondCountableTopology P.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_preserves_unbounded_curvature (G : P.IncomingSlab a s) (μ : ℝ) (hμ : 0 < μ)
    (hG : G.SingularEndpoint) : (G.rescale μ hμ).SingularEndpoint := by
  intro L hL d hd
  have hd1 : a ≤ d * μ := (div_le_iff₀ hμ).mp hd.1
  have hd2 : d * μ < s := (lt_div_iff₀ hμ).mp hd.2
  have hd' : μ * d ∈ Ico a s := ⟨by linarith, by linarith⟩
  have hsing := hG (L / μ) (div_pos hL hμ) (μ * d) hd'
  obtain ⟨t, ht, x, hx⟩ := hsing
  refine ⟨t / μ, ⟨?_, div_lt_div_of_pos_right ht.2 hμ⟩, x, ?_⟩
  · rw [lt_div_iff₀ hμ]
    linarith [ht.1]
  · rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_riemannNorm, mul_div_cancel₀ t hμ.ne']
    have hx' := (div_lt_iff₀ hμ).mp hx
    linarith

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.rescale_mem_terminalRegularOpen {G : P.IncomingSlab a s} (μ : ℝ) (hμ : 0 < μ)
    {y : P.Carrier} : y ∈ (G.rescale μ hμ).terminalRegularOpen ↔ y ∈ G.terminalRegularOpen := by
  rw [G.rescale_terminalRegularOpen μ hμ]

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.metricScalarAt_cast {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hg : HEq g g') (x : V) (hx : x.1 ∈ U) :
    metricScalarAt g' x = metricScalarAt g ⟨x.1, hx⟩ := by
  subst hUV
  obtain rfl := eq_of_heq hg
  rfl

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.inFixedHamiltonIveyRegion_cast {U V : TopologicalSpace.Opens P.Carrier}
    (hUV : U = V) {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V} (hg : HEq g g') {c : ℝ} {x : V} (hx : x.1 ∈ U) :
    Surgery.Topology.InFixedHamiltonIveyRegion g' c x ↔ Surgery.Topology.InFixedHamiltonIveyRegion g c ⟨x.1, hx⟩ := by
  subst hUV
  obtain rfl := eq_of_heq hg
  rfl

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_sphereMark {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hg : HEq g g') {δ : ℝ} {k : ℕ} (N : StaticCap.NormalizedNeck g δ k) :
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck h hg N).sphereMark = N.sphereMark := by
  subst h
  obtain rfl := eq_of_heq hg
  rfl

variable {G : P.IncomingSlab a s}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescale_metricScalarAt (L : G.TerminalLimitMetric) (μ : ℝ)
    (hμ : 0 < μ) (x : (G.rescale μ hμ).terminalRegularOpen) (hx : x.1 ∈ G.terminalRegularOpen) :
    metricScalarAt (L.rescale μ hμ).metric x = μ * metricScalarAt L.metric ⟨x.1, hx⟩ := by
  rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.metricScalarAt_cast (G.rescale_terminalRegularOpen μ hμ).symm
    (L.rescale_metric_heq μ hμ).symm x hx, metricScalarAt_scaleMetric, inv_inv]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescale_inFixedHamiltonIveyRegion_iff
    {L : G.TerminalLimitMetric} {μ : ℝ} {hμ : 0 < μ} {c : ℝ}
    {x : (G.rescale μ hμ).terminalRegularOpen} (hx : x.1 ∈ G.terminalRegularOpen) :
    Surgery.Topology.InFixedHamiltonIveyRegion (L.rescale μ hμ).metric c x ↔
      Surgery.Topology.InFixedHamiltonIveyRegion L.metric (μ * c) ⟨x.1, hx⟩ :=
  (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.inFixedHamiltonIveyRegion_cast (G.rescale_terminalRegularOpen μ hμ).symm
    (L.rescale_metric_heq μ hμ).symm hx).trans
    (inFixedHamiltonIveyRegion_scaleMetric_inv_iff hμ)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.rescaleNeck_sphereMark (L : G.TerminalLimitMetric) {δ : ℝ}
    {k : ℕ} (N : StaticCap.NormalizedNeck L.metric δ k) (μ : ℝ) (hμ : 0 < μ) :
    (L.rescaleNeck N μ hμ).sphereMark = N.sphereMark :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.castNeck_sphereMark _ _ (N.rescale μ hμ)

end OrientedThreeStage.IncomingSlab

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.protected_le {μ S S' ρ ρ' : ℝ} (hμ : 0 < μ) (h1 : S' = μ * S)
    (hp : ρ' = ρ / Real.sqrt μ) (h : S' ≤ (ρ' ^ 2)⁻¹) : S ≤ (ρ ^ 2)⁻¹ := by
  rw [h1, hp, div_pow, Real.sq_sqrt hμ.le, inv_div, div_eq_mul_inv] at h
  exact le_of_mul_le_mul_left h hμ

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.le_protected {μ S S' ρ ρ' : ℝ} (hμ : 0 < μ) (h1 : S' = μ * S)
    (hp : ρ' = ρ / Real.sqrt μ) (h : S ≤ (ρ ^ 2)⁻¹) : S' ≤ (ρ' ^ 2)⁻¹ := by
  rw [h1, hp, div_pow, Real.sq_sqrt hμ.le, inv_div, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left h hμ.le

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.div_le_iff_mul {μ L Y : ℝ} (hμ : 0 < μ) : L / μ ≤ Y ↔ L ≤ μ * Y := by
  rw [div_le_iff₀ hμ, mul_comm]

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.le_scaleMetric {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel X) {μ L : ℝ}
    (hμ : 0 < μ) (x : X) (h : L / μ ≤ metricScalarAt g x) :
    L ≤ metricScalarAt (scaleMetric μ⁻¹ (inv_pos.mpr hμ) g) x := by
  rw [metricScalarAt_scaleMetric, inv_inv]
  exact (Surgery.Topology.GeometricCutoffRecord.div_le_iff_mul hμ).mp h

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.rescale (R : Surgery.Topology.GeometricCutoffRecord H i p) (μ : ℝ) (hμ : 0 < μ) :
    Surgery.Topology.GeometricCutoffRecord (H.rescale μ hμ) i (p.rescale μ hμ) where
  singular := (H.event i).incoming.rescale_preserves_unbounded_curvature μ hμ R.singular
  nominalRadius h := R.nominalRadius h / Real.sqrt μ
  nominal_pos h := div_pos (R.nominal_pos h) (Real.sqrt_pos.mpr hμ)
  nominal_small h := DifferentialGeometry.Geometry.adapter_age_nominal_small hμ (R.nominal_small h)
    (p.rescale_eval μ hμ (H.time i.succ)).1 (p.rescale_eval μ hμ (H.time i.succ)).2.1
  nominal_time h := DifferentialGeometry.Geometry.adapter_age_nominal_time hμ (R.nominal_time h)
  delta := R.delta
  delta_pos := R.delta_pos
  delta_le α := (R.delta_le α).trans_eq (p.rescale_eval μ hμ (H.time i.succ)).1.symm
  order := R.order
  order_lower := R.order_lower
  neck α := (H.event i).terminal.rescaleNeck (R.neck α) μ hμ
  scale_eq α := DifferentialGeometry.Geometry.adapter_age_scale_eq hμ
    ((H.event i).terminal.rescaleNeck_scale (R.neck α) μ hμ) (R.scale_eq α)
  buffer_disjoint := fun α β hαβ => Set.disjoint_left.mpr (by
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    refine Set.disjoint_left.mp (R.buffer_disjoint hαβ) ⟨x, rfl⟩ ⟨y, Subtype.ext ?_⟩
    exact ((H.event i).terminal.rescaleNeck_chart_val (R.neck β) μ hμ y).symm.trans
      ((congrArg Subtype.val hy).trans
        ((H.event i).terminal.rescaleNeck_chart_val (R.neck α) μ hμ x)))
  tube_eq α x hx := (R.tube_eq α x hx).trans
    ((H.event i).terminal.rescaleNeck_chart_val (R.neck α) μ hμ _).symm
  tube_in_buffer := R.tube_in_buffer
  backward α := EventData.ObservedHistory.IncomingBackwardNeck.rescale (R.backward α) μ hμ
  retained_terminal x hx := by
    have h := R.retained_terminal x hx
    rw [← (H.event i).incoming.rescale_terminalRegularRegion μ hμ] at h
    exact h
  protected_interior x hx := by
    have hx0 : x.1 ∈ (H.event i).incoming.terminalRegularOpen :=
      (rescale_mem_terminalRegularOpen (G := (H.event i).incoming) μ hμ).mp x.2
    exact R.protected_interior ⟨x.1, hx0⟩ (Surgery.Topology.GeometricCutoffRecord.protected_le hμ
      ((H.event i).terminal.rescale_metricScalarAt μ hμ x hx0)
      (p.rescale_eval μ hμ (H.time i.succ)).2.2 hx)
  retained_meets_protected c hc := by
    have hR := R.retained_meets_protected c hc
    obtain ⟨x, hx, hcx, hle⟩ := hR
    have hx1 : x.1 ∈ ((H.event i).incoming.rescale μ hμ).terminalRegularOpen :=
      (rescale_mem_terminalRegularOpen (G := (H.event i).incoming) μ hμ).mpr x.2
    exact ⟨⟨x.1, hx1⟩, hx, hcx, Surgery.Topology.GeometricCutoffRecord.le_protected hμ
      ((H.event i).terminal.rescale_metricScalarAt μ hμ ⟨x.1, hx1⟩ x.2)
      (p.rescale_eval μ hμ (H.time i.succ)).2.2 hle⟩
  one_retained_side := R.one_retained_side
  no_cuts_discard := R.no_cuts_discard
  static b := (R.static b).rescale μ hμ
  recenter_scale b := ((R.static b).rescale μ hμ).neck.scale_scalar
  recenter_mark b := ((R.static b).rescale_sphereMark μ hμ).trans ((R.recenter_mark b).trans
    ((H.event i).terminal.rescaleNeck_sphereMark (R.neck b.1.1) μ hμ).symm)
  recenter_delta b := ((R.static b).rescale_delta μ hμ).trans (R.recenter_delta b)
  recenter_scale_comparison b := DifferentialGeometry.Geometry.adapter_age_abs_div_rescale hμ ((R.static b).rescale_scale μ hμ)
    ((H.event i).terminal.rescaleNeck_scale (R.neck b.1.1) μ hμ)
    (R.recenter_scale_comparison b)
  recenter_chart b x hx := by
    have hx0 : x.1 ∈ StaticCap.neckBuffer (R.static b).delta := by
      rw [← (R.static b).rescale_delta μ hμ]
      exact x.2
    apply Subtype.ext
    exact ((R.static b).rescale_chart_val μ hμ x hx0).trans
      ((congrArg Subtype.val (R.recenter_chart b ⟨x.1, hx0⟩ hx)).trans
        ((H.event i).terminal.rescaleNeck_chart_val (R.neck b.1.1) μ hμ _).symm)
  recenter_in_buffer b x := by
    have hx0 : x.1 ∈ StaticCap.neckBuffer (R.static b).delta := by
      rw [← (R.static b).rescale_delta μ hμ]
      exact x.2
    exact R.recenter_in_buffer b ⟨x.1, hx0⟩
  old_eq_retained := R.old_eq_retained
  curvature_preserving a ha hall x := by
    apply (inFixedHamiltonIveyRegion_scaleMetric_inv_iff (g := (H.event i).outputMetric)
      hμ).mpr
    refine R.curvature_preserving (μ * a) (mul_pos hμ ha) (fun y => ?_) x
    have hy1 : y.1 ∈ ((H.event i).incoming.rescale μ hμ).terminalRegularOpen :=
      (rescale_mem_terminalRegularOpen (G := (H.event i).incoming) μ hμ).mpr y.2
    exact (TerminalLimitMetric.rescale_inFixedHamiltonIveyRegion_iff
      (L := (H.event i).terminal) (hμ := hμ) (x := ⟨y.1, hy1⟩) y.2).mp (hall ⟨y.1, hy1⟩)
  scalar_preserving L hL hall x := by
    have hall' : ∀ y : (H.event i).incoming.terminalRegularOpen,
        L / μ ≤ metricScalarAt (H.event i).terminal.metric y := by
      intro y
      have hy1 : y.1 ∈ ((H.event i).incoming.rescale μ hμ).terminalRegularOpen :=
        (rescale_mem_terminalRegularOpen (G := (H.event i).incoming) μ hμ).mpr y.2
      have h1 := (H.event i).terminal.rescale_metricScalarAt μ hμ ⟨y.1, hy1⟩ y.2
      exact (Surgery.Topology.GeometricCutoffRecord.div_le_iff_mul hμ).mpr ((hall ⟨y.1, hy1⟩).trans_eq h1)
    have hL' : L / μ ≤ 0 := (Surgery.Topology.GeometricCutoffRecord.div_le_iff_mul hμ).mpr (by rw [mul_zero]; exact hL)
    have h := R.scalar_preserving (L / μ) hL' hall' x
    exact Surgery.Topology.GeometricCutoffRecord.le_scaleMetric (H.event i).outputMetric hμ x h

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.LongTime.Local

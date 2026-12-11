module

public import DifferentialGeometry.Geometry.Neck.CollarLength
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HAbs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hdist_of_static {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) :
    ∀ c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar S.delta, c.1.2 ≤ 1 →
      ∃ z : Manifold.ThreeBall, riemannianEDistOf E.outputMetric (S.inclusion (S.witness.cap z))
        (S.inclusion (S.witness.retained c)) <
          ENNReal.ofReal (3 / (2 * Real.sqrt S.neck.scale)) := by
  rintro ⟨⟨y, z'⟩, hz0, hzδ⟩ hc
  have hz0' : 0 ≤ z' := hz0
  have hzδ' : z' < S.delta⁻¹ := hzδ
  have hz1 : z' ≤ 1 := hc
  have hq := S.neck.scale_pos
  have hδ := S.neck.delta_pos
  have hδ0 : 0 < S.delta⁻¹ := inv_pos.mpr hδ
  refine ⟨Manifold.sphereToThreeBall (S.witness.attaching.symm y), ?_⟩
  have hbd := S.witness.boundary_eq (S.witness.attaching.symm y)
  rw [S.witness.attaching.apply_symm_apply] at hbd
  rw [hbd]
  set γ := DifferentialGeometry.Geometry.Neck.collarCurve S.delta hδ y z' hzδ' with hγ
  have hret : ∀ t (ht : t ∈ Icc 0 z'), S.witness.collapse (γ t) =
      S.witness.retained ⟨(y, t), ht.1, lt_of_le_of_lt ht.2 hzδ'⟩ := by
    intro t ht
    have h0 : 0 ≤ ((γ t).1 : DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinder).2 := by
      rw [hγ, DifferentialGeometry.Geometry.Neck.collarCurve_val_of_mem S.delta hδ y hzδ' ht]; exact ht.1
    rw [S.witness.collapse_retained (γ t) h0]
    congr 1
    exact Subtype.ext (DifferentialGeometry.Geometry.Neck.collarCurve_val_of_mem S.delta hδ y hzδ' ht)
  have h0mem : (0 : ℝ) ∈ Icc 0 z' := ⟨le_rfl, hz0'⟩
  have hzmem : z' ∈ Icc 0 z' := ⟨hz0', le_rfl⟩
  have hlen := DifferentialGeometry.Geometry.Neck.collar_length_le S.neck y hzδ'
  have hfin : Geometry.Metric.CurveVariation.riemannianCurveLength E.terminal.metric (fun t => S.neck.chart (γ t).1) 0 z' ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
  have hcont : ContinuousOn γ (Icc 0 z') := by
    have hc : Continuous (DifferentialGeometry.Geometry.Neck.collarCurve S.delta hδ y z' hzδ') :=
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_const.prodMk (continuous_const.max (continuous_id.min continuous_const))) _) _
    simpa only [hγ] using hc.continuousOn
  have hcl := S.witness.collapse_length γ 0 z' hz0' hcont hfin
  have hedO : riemannianEDistOf S.witness.metric (S.witness.collapse (γ 0)) (S.witness.collapse (γ z'))
      ≤ Geometry.Metric.CurveVariation.riemannianCurveLength S.witness.metric (fun t => S.witness.collapse (γ t)) 0 z' :=
    Geometry.Metric.CurveVariation.riemannianEDistOf_le_riemannianCurveLength S.witness.metric
      (fun t => S.witness.collapse (γ t)) hz0'
  rw [hret 0 h0mem, hret z' hzmem] at hedO
  have hloc : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ S.inclusion :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv S.inclusion
      S.inclusion_smooth.contMDiff
      (fun p => (S.inclusion_smooth.isImmersion.isImmersionAt p).mfderiv_injective (by simp)) rfl
  have htr := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph S.witness.metric E.outputMetric S.inclusion hloc
    (c := 1) one_pos
    (fun x v => by rw [one_mul]; exact (S.inclusion_metric x v v).ge)
    (S.witness.retained ⟨(y, 0), le_rfl, hδ0⟩) (S.witness.retained ⟨(y, z'), hz0, hzδ⟩)
  rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul] at htr
  refine htr.trans_lt ?_
  refine (hedO.trans (hcl.trans hlen)).trans_lt ?_
  have hsq : 0 < Real.sqrt S.neck.scale := Real.sqrt_pos.mpr hq
  have hs2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdiv : Real.sqrt (2 / S.neck.scale) = Real.sqrt 2 / Real.sqrt S.neck.scale :=
    Real.sqrt_div (by norm_num) _
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), hdiv]
  have h1 : Real.sqrt 2 / Real.sqrt S.neck.scale * z' ≤ Real.sqrt 2 / Real.sqrt S.neck.scale :=
    mul_le_of_le_one_right (by positivity) hz1
  have h2 : Real.sqrt 2 / Real.sqrt S.neck.scale < 3 / (2 * Real.sqrt S.neck.scale) := by
    rw [div_lt_div_iff₀ hsq (by positivity)]
    nlinarith [hs2, hsq]
  exact h1.trans_lt h2

theorem geometric_cutoff_record_collar_point_edist_le {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters} {i : Fin H.eventCount}
    (R : GeometricCutoffRecord H i pp) (b : (H.event i).RetainedBoundaryIndex) :
    ∀ c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta, c.1.2 ≤ 1 →
      ∃ z : Manifold.ThreeBall, riemannianEDistOf (H.event i).outputMetric
        ((R.static b).inclusion ((R.static b).witness.cap z))
        ((R.static b).inclusion ((R.static b).witness.retained c)) <
          ENNReal.ofReal (3 / (2 * Real.sqrt (R.static b).neck.scale)) :=
  hdist_of_static (R.static b)

theorem rfcB {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters}
    {i : Fin H.eventCount} (R : GeometricCutoffRecord H i pp)
    (b : (H.event i).RetainedBoundaryIndex) {Dc : ℝ}
    (hlink : LongTime.linkedCanonicalWindow (R.static b)) (hacc : pp.modelAccuracy ≤ 3 / 4)
    (hDc : DifferentialGeometry.Geometry.Neck.transitionEnd + 2 ≤ Dc)
    (hD : DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < pp.modelRadius) :
    ∀ c : DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar (R.static b).delta, c.1.2 ≤ 1 →
      ∃ x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow pp.modelRadius, ‖x.val‖ < Dc + 1 ∧
        (R.static b).window x = (R.static b).inclusion ((R.static b).witness.retained c) :=
  rfcB_of_collar_dist R b hlink hacc hDc hD (geometric_cutoff_record_collar_point_edist_le R b)

end DifferentialGeometry.RicciFlow.LongTime

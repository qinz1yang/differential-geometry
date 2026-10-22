import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowCommonC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowSurviveC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspP1.SurgeryNeckSG

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Window

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

private theorem s16i_window_ne_cap (S : E.PresentedStaticCap fixed D m ε b)
    (hcan : S.hasCanonicalWindow) {x : standardCapWindow D}
    (hx : StandardCap.transitionEnd < ‖x.val‖) (z : ThreeBall) :
    S.witness.window x ≠ S.witness.cap z := by
  intro hz
  obtain ⟨-, -, -, -, -, -, -, hcap⟩ := hcan
  obtain ⟨x', hx', hw⟩ := hcap z
  have h1 : S.window x' = S.window x := by
    rw [hw]
    change S.inclusion (S.witness.cap z) = S.inclusion (S.witness.window x)
    rw [hz]
  have h2 := S.window_smooth.isEmbedding.injective h1
  rw [h2] at hx'
  linarith

private theorem s16i_exists_collar (S : E.PresentedStaticCap fixed D m ε b)
    (hcan : S.hasCanonicalWindow) {x : standardCapWindow D}
    (hx : StandardCap.transitionEnd < ‖x.val‖) :
    ∃ (ys : neckBuffer S.delta) (hys : ys ∈ collarOpen_SG S.delta),
      S.witness.window x = S.witness.retained ⟨ys.1, hys.1.le, hys.2⟩ := by
  have hδ : 0 < S.delta⁻¹ := inv_pos.mpr S.neck.delta_pos
  have hcov : S.witness.window x ∈ range S.witness.retained ∪ range S.witness.cap :=
    S.witness.cover ▸ mem_univ _
  rcases hcov with ⟨c, hc⟩ | ⟨z, hz⟩
  · have hpos : 0 < c.1.2 := by
      rcases c.2.1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hb := S.witness.boundary_eq (S.witness.attaching.symm c.1.1)
        rw [Diffeomorph.apply_symm_apply] at hb
        have he : (⟨(c.1.1, 0), le_rfl, inv_pos.mpr S.neck.delta_pos⟩ :
            neckRetainedCollar S.delta) = c := Subtype.ext (Prod.ext rfl h)
        rw [he, hc] at hb
        exact s16i_window_ne_cap S hcan hx _ hb.symm
    have hmem : c.1 ∈ neckBuffer S.delta :=
      ⟨by linarith [c.2.2], by linarith [c.2.2]⟩
    exact ⟨⟨c.1, hmem⟩, ⟨hpos, c.2.2⟩, hc.symm⟩
  · exact absurd hz.symm (s16i_window_ne_cap S hcan hx z)

end Window

namespace RetainedCoreHistory

theorem exists_spliceSurvivor_C12X {H : RetainedCoreHistory.{u}} {p₀ p : CutoffParameters}
    {δbound ρbound : ℝ} {records : ∀ i, GeometricCutoffRecord H.toHistory i p}
    (hfam : H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records)
    {k : Fin (H.eventCount + 1)} {s : ℝ} (Gk : (H.stage k).IncomingSlab (H.time k) s)
    (hinit : Gk.flow.base.metric (H.time k) = H.initialMetric k)
    {y : (H.stage k).Carrier} {t Dw θw : ℝ} (d : H.WindowDatum_C12X records k y t Dw θw)
    (hfar : StandardCap.transitionEnd < ‖d.x.val‖) {θ : ℝ}
    (D : IncomingBackwardNeckDeep_C12X H.toHistory d.j ((records d.j).neck d.b.1.1)
      ((records d.j).nominalRadius ⟨d.b.1.1⟩) θ) :
    ∃ (Sv : H.toHistory.SpliceSurvivor_C12X D k d.hl)
      (_ : H.toHistory.SurvivorNeckPackage_C12X k Gk Sv.first Sv.hle) (u : Sv.U)
      (ys : neckBuffer ((records d.j).static d.b).delta)
      (hys : ys ∈ collarOpen_SG ((records d.j).static d.b).delta),
      (Sv.Ψ u).val = y ∧
      H.toHistory.backwardSurvivorMap Sv.first k Sv.hle d.j.succ
          (Sv.first_le.trans d.j.castSucc_lt_succ.le) d.hl (Sv.Ψ u) =
        ((records d.j).static d.b).window d.x ∧
      ((records d.j).static d.b).witness.window d.x =
        ((records d.j).static d.b).witness.retained ⟨ys.1, hys.1.le, hys.2⟩ ∧
      u.1 = ⟨(ys.1.1, (if d.b.1.2 then 1 else -1) * (1 + ys.1.2)),
        (records d.j).recenter_in_buffer d.b ys⟩ := by
  obtain ⟨Sv⟩ := ObservedHistory.nonempty_spliceSurvivor_C12X D k d.hl
  obtain ⟨P⟩ := H.toHistory.nonempty_survivorNeckPackage_C12X Gk Sv.first Sv.hle hinit
  obtain ⟨-, -, -, -, -, hcan, -, -⟩ := hfam
  obtain ⟨ys, hys, hwin⟩ := s16i_exists_collar _ (hcan d.j d.b) hfar
  let uy : neckBuffer ((records d.j).delta d.b.1.1) :=
    ⟨(ys.1.1, (if d.b.1.2 then 1 else -1) * (1 + ys.1.2)), (records d.j).recenter_in_buffer d.b ys⟩
  have hchart : ((records d.j).neck d.b.1.1).chart uy = ((records d.j).static d.b).neck.chart ys :=
    ((records d.j).recenter_chart d.b ys _).symm
  have hwx : ((records d.j).static d.b).inclusion
      (((records d.j).static d.b).witness.retained ⟨ys.1, hys.1.le, hys.2⟩) =
        ((records d.j).static d.b).window d.x :=
    (congrArg ((records d.j).static d.b).inclusion hwin).symm
  have hcross1 : (H.toHistory.event d.j).RegularCrossing
      (((records d.j).neck d.b.1.1).chart uy).1 (((records d.j).static d.b).window d.x) := by
    rw [hchart, ← hwx]
    exact collar_regularCrossing_SG (records d.j) d.b ys hys
  have hyD : y ∈ H.toHistory.backwardSurvivorDomain d.j.succ k d.hl := ⟨d.A⟩
  have hcross : (H.toHistory.event d.j).RegularCrossing (((records d.j).neck d.b.1.1).chart uy).1
      (H.toHistory.backwardSurvivorMap d.j.succ k d.hl d.j.succ le_rfl d.hl ⟨y, hyD⟩) := by
    rw [H.toHistory.backwardSurvivorMap_eq_point d.j.succ k d.hl d.j.succ le_rfl d.hl ⟨y, hyD⟩ d.A,
      d.hx]
    exact hcross1
  obtain ⟨hu, hΨ⟩ := Sv.maximal uy ⟨y, hyD⟩ hcross
  refine ⟨Sv, P, ⟨uy, hu⟩, ys, hys, hΨ, ?_, hwin, rfl⟩
  exact (H.toHistory.event d.j).regularCrossing_right_unique (Sv.crossing ⟨uy, hu⟩) hcross1

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

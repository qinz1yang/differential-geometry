module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformClassDeep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceBand
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecordHypFar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceFar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UniformCapWindowSpatialCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceCylinderCloseness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedObservationData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DeepTransportHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabNoncollapsePort

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Window

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

private theorem s16i_exists_collar (S : E.PresentedStaticCap fixed D m ε b)
    (hcan : S.hasCanonicalWindow) {x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D}
    (hx : DifferentialGeometry.Geometry.Neck.transitionEnd < ‖x.val‖) :
    ∃ (ys : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer S.delta) (hys : ys ∈ Cusp.collarOpen S.delta),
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
            DifferentialGeometry.Geometry.Neck.StaticCap.neckRetainedCollar S.delta) = c := Subtype.ext (Prod.ext rfl h)
        rw [he, hc] at hb
        exact window_ne_cap_of_transitionEnd_lt_norm S hcan hx _ hb.symm
    have hmem : c.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer S.delta :=
      ⟨by linarith [c.2.2], by linarith [c.2.2]⟩
    exact ⟨⟨c.1, hmem⟩, ⟨hpos, c.2.2⟩, hc.symm⟩
  · exact absurd hz.symm (window_ne_cap_of_transitionEnd_lt_norm S hcan hx z)

end Window

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_spliceSurvivor {H : Surgery.Topology.RetainedCoreHistory.{u}} {p₀ p : Surgery.Topology.CutoffParameters}
    {δbound ρbound : ℝ} {records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p}
    (hfam : H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records)
    {k : Fin (H.eventCount + 1)} {s : ℝ} (Gk : (H.stage k).IncomingSlab (H.time k) s)
    (hinit : Gk.flow.metric (H.time k) = H.initialMetric k)
    {y : (H.stage k).Carrier} {t Dw θw : ℝ} (d : H.WindowDatum records k y t Dw θw)
    (hfar : DifferentialGeometry.Geometry.Neck.transitionEnd < ‖d.x.val‖) {θ : ℝ}
    (D : Surgery.Topology.IncomingBackwardNeckDeep H.toHistory d.j ((records d.j).neck d.b.1.1)
      ((records d.j).nominalRadius ⟨d.b.1.1⟩) θ) :
    ∃ (Sv : H.toHistory.SpliceSurvivor D k d.hl)
      (_ : H.toHistory.SurvivorNeckPackage k Gk Sv.first Sv.hle) (u : Sv.U)
      (ys : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ((records d.j).static d.b).delta)
      (hys : ys ∈ Cusp.collarOpen ((records d.j).static d.b).delta),
      (Sv.Ψ u).val = y ∧
      H.toHistory.backwardSurvivorMap Sv.first k Sv.hle d.j.succ
          (Sv.first_le.trans d.j.castSucc_lt_succ.le) d.hl (Sv.Ψ u) =
        ((records d.j).static d.b).window d.x ∧
      ((records d.j).static d.b).witness.window d.x =
        ((records d.j).static d.b).witness.retained ⟨ys.1, hys.1.le, hys.2⟩ ∧
      u.1 = ⟨(ys.1.1, (if d.b.1.2 then 1 else -1) * (1 + ys.1.2)),
        (records d.j).recenter_in_buffer d.b ys⟩ := by
  obtain ⟨Sv⟩ := EventData.ObservedHistory.nonempty_spliceSurvivor D k d.hl
  obtain ⟨P⟩ := H.toHistory.nonempty_survivorNeckPackage Gk Sv.first Sv.hle hinit
  obtain ⟨-, -, -, -, -, hcan, -, -⟩ := hfam
  obtain ⟨ys, hys, hwin⟩ := s16i_exists_collar _ (hcan d.j d.b) hfar
  let uy : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1) :=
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
    exact Cusp.collar_regularCrossing (records d.j) d.b ys hys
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

end DifferentialGeometry.RicciFlow.LongTime

end
end

section


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry

universe u

theorem hwinFar_of_splicePost {ε : ℝ} (hε : 0 < ε) (hε11 : ε < 1 / 11) {θ : ℝ}
    (hθ : 1 < θ) {θ₀ : ℝ} (hθ₀ : θ₀ < 1)
    (hPost : ∀ (r : ℕ) {η : ℝ}, 0 < η → ∀ {L : ℝ}, 0 ≤ L →
      ∃ D₀ : ℝ, 0 < D₀ ∧
      ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (Ctime : ℝ≥0) (Dw θw : ℝ),
        0 < Dw → θw < 1 →
      ∃ (Rw : ℝ) (mw : ℕ), Dw + 1 < Rw ∧
      ∀ qcan : ℝ, 0 < qcan →
      ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
      ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Rw ≤ p₀.modelRadius → mw ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax →
      ∀ H : Surgery.Topology.RetainedCoreHistory.{u}, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory) →
        p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (p : Surgery.Topology.CutoffParameters) (records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
        H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        (∀ i b, ((records i).static b).witness.HasRadialCoordinates) →
      ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
        Gk.flow.metric (H.time k) = H.initialMetric k →
        H.EventSlabsDerivative Ctime qcan k → Gk.DerivativeBoundBefore Ctime qcan s →
      ∀ (y : (H.stage k).Carrier) (t : ℝ), t ∈ Ioo (H.time k) s →
      ∀ d : H.WindowDatum records k y t Dw θw, D₀ + 1 ≤ ‖d.x.val‖ →
        t - H.time d.j.succ ≤ θ₀ * d.scale⁻¹ →
      ∀ {θ : ℝ} (D : Surgery.Topology.IncomingBackwardNeckDeep H.toHistory d.j ((records d.j).neck d.b.1.1)
          ((records d.j).nominalRadius ⟨d.b.1.1⟩) θ)
        (Sv : H.toHistory.SpliceSurvivor D k d.hl)
        (P : H.toHistory.SurvivorNeckPackage k Gk Sv.first Sv.hle) (u : Sv.U)
        (ys : Neck.StaticCap.neckBuffer ((records d.j).static d.b).delta)
        (hys : 0 < ys.1.2 ∧ ys.1.2 < (((records d.j).static d.b).delta)⁻¹),
        ((records d.j).static d.b).witness.window d.x =
          ((records d.j).static d.b).witness.retained ⟨ys.1, hys.1.le, hys.2⟩ →
        u.1 = ⟨(ys.1.1, (if d.b.1.2 then 1 else -1) * (1 + ys.1.2)),
          (records d.j).recenter_in_buffer d.b ys⟩ →
        |(d.scale)⁻¹ * Gk.flow.scalar t y - (1 - d.scale * (t - H.time d.j.succ))⁻¹| ≤ η ∧
        ∀ τ ∈ Icc 0 (d.scale * (t - H.time d.j.succ)),
        ∀ w : Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1), |w.1.2 - u.1.1.2| ≤ L →
          ∃ hw : w ∈ Sv.U, ∀ q ≤ r,
            metricDerivNorm q (localPullMetric (scaleMetric d.scale d.scale_pos
                (P.gflow (H.time d.j.succ + τ / d.scale))) Sv.Ψ Sv.Ψ_diffeo)
              (((cylFam τ).restrictOpen
                (Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1))).restrictOpen Sv.U)
              (((cylFam τ).restrictOpen
                (Neck.StaticCap.neckBuffer ((records d.j).delta d.b.1.1))).restrictOpen Sv.U)
              ⟨w, hw⟩ < η) :
    ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧ HwinFar (Surgery.Topology.RecordHypFar.{u} θ) ε θ₀ D₀ CS := by
  obtain ⟨η, hη, pp, δ₁, hδ₁, hpt⟩ :=
    Surgery.Topology.RetainedCoreHistory.far_full_of_splice.{u} hε hε11 hθ hθ₀
  obtain ⟨Cs, hCs, hW⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_uniform_capWindowPoint_spatialCanonicalWitness.{u} hε hε11
  obtain ⟨D₁, hD₁, hP⟩ := hPost pp hη (L := 2 * (ε⁻¹ + 1)) (by positivity)
  refine ⟨max D₁ Neck.transitionEnd, Cs, lt_max_of_lt_left hD₁, hCs, ?_⟩
  intro P₀ g₀ Ctime Cgrad Dw θw hDw hθw
  obtain ⟨Rc, mc, hRc, hW⟩ := hW P₀ g₀ Ctime Cgrad Dw θw hDw hθw
  obtain ⟨Rp, mp, -, hP⟩ := hP P₀ g₀ Ctime Dw θw hDw hθw
  refine ⟨max Rc Rp, max (max mc mp) pp, lt_max_of_lt_left hRc, fun qcan hqcan => ?_⟩
  obtain ⟨δc, ρc, εc, hδc, hρc, hεc, hW⟩ := hW qcan hqcan
  obtain ⟨δp, ρp, εp, hδp, hρp, hεp, hP⟩ := hP qcan hqcan
  refine ⟨min (min δc δp) δ₁, min ρc ρp, min εc εp, lt_min (lt_min hδc hδp) hδ₁,
    lt_min hρc hρp, lt_min hεc hεp, ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδb hρb H hId hΛδ p records hrec hdeep k s Gk hinit
    hderiv hderG hgrad y t ht hRy d hfar hT
  have hmc : max mc mp ≤ p₀.modelOrder := (le_max_left _ _).trans hord
  obtain ⟨W, hWc⟩ := hW p₀ δbound ρbound (hacc.trans (min_le_left _ _))
    ((le_max_left _ _).trans hrad) ((le_max_left _ _).trans hmc)
    (hδb.trans ((min_le_left _ _).trans (min_le_left _ _))) (hρb.trans (min_le_left _ _))
    H hId hΛδ p records hrec k s Gk hinit hderiv t ht.1 ht.2
    (Gk.derivativeBoundBefore_mono ht.2.le hderG) y
    (Surgery.Topology.RetainedCoreHistory.capWindowPoint_iff_nonempty_windowDatum.mpr ⟨d⟩) hRy
    (hgrad y t ht hRy)
  refine ⟨W, hWc, fun _ => ?_⟩
  have hfar' : Neck.transitionEnd < ‖d.x.val‖ := by
    have := le_max_right D₁ Neck.transitionEnd
    linarith
  obtain ⟨D⟩ := Surgery.Topology.RecordHypFar.deep hdeep d.j d.b.1.1
  obtain ⟨Sv, P, u, ys, hys, hyu, -, hwin, hu⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_spliceSurvivor hrec Gk hinit d hfar' D
  obtain ⟨hsc, hpost⟩ := hP p₀ δbound ρbound (hacc.trans (min_le_right _ _))
    ((le_max_right _ _).trans hrad) ((le_max_right _ _).trans hmc)
    (hδb.trans ((min_le_left _ _).trans (min_le_right _ _))) (hρb.trans (min_le_right _ _))
    H hId hΛδ p records hrec (Surgery.Topology.RecordHypFar.radial hdeep) k s Gk hinit hderiv hderG y t ht
    d (by have := le_max_left D₁ Neck.transitionEnd; linarith) hT D Sv P u ys hys hwin hu
  exact hpt hrec (hδb.trans (min_le_right _ _)) ((le_max_right _ _).trans hord) Gk ht d hT D Sv
    P u ys hys hyu hu hsc hpost

end DifferentialGeometry.RicciFlow.LongTime

end
end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_hwinFar_radial {ε : ℝ} (hε : 0 < ε) (hε11 : ε < 1 / 11) {θ : ℝ}
    (hθ : 1 < θ) {θ₀ : ℝ} (hθ₀ : θ₀ < 1) :
    ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧ HwinFar (Surgery.Topology.RecordHypFar.{u} θ) ε θ₀ D₀ CS :=
  hwinFar_of_splicePost hε hε11 hθ hθ₀ fun r _ hη _ hL =>
    Surgery.Topology.RetainedCoreHistory.exists_splicePost hθ₀ r hη hL

theorem exists_hwinYoungDeep_theta_of_far_radial {ε : ℝ} (hε : 0 < ε)
    (hε11 : ε < 1 / 11) {θ : ℝ} (hθ : 1 < θ) :
    ∃ D₀ θ₀ Cu : ℝ, 0 < D₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ 1 ≤ Cu ∧
      HwinYoungDeep (Surgery.Topology.RecordHypFar.{u} θ) ε D₀ θ₀ Cu :=
  exists_hwinYoungDeep_of_far hε hε11 _ fun _ _ hθ₀ =>
    exists_hwinFar_radial hε hε11 hθ hθ₀

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem native_strongFull_uniform_of_classFull_radial {θ : ℝ} (hθ : 1 < θ) (ε : ℝ)
    (hε : 0 < ε) (hεs : ε ≤ εStrong.{u}) :
    ∃ Ccore Cu : ℝ, 1 ≤ Ccore ∧ 1 ≤ Cu ∧
    ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (B : ℝ), 0 < B →
    ∀ (C1 C2 C1s C2s qcan qs τmin : ℝ) (Ctime Cgrad : ℝ≥0) (κ : ℝ),
      1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → qcan ≤ qs → 0 < τmin → 0 < κ →
    ∃ (qh δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
      qs ≤ qh ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory →
      ∀ (pK : Surgery.Topology.CutoffParameters)
        (records : ∀ i : Fin K.eventCount, Surgery.Topology.GeometricCutoffRecord K.toHistory i pK),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        Surgery.Topology.RecordHypFar θ K records →
        K.NoncollapsedBefore κ ε K.horizon →
        DifferentialGeometry.RicciFlow.Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad →
        K.EventSlabsStronglyCanonicalFull ε ε (max C1 (max Ccore Cu))
          (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh (Fin.last K.eventCount) ∧
        ∀ hfinal : K.time (Fin.last K.eventCount) < K.horizon,
          K.StronglyCanonicalBeforeFull (Fin.last K.eventCount)
            ((K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε (max C1 (max Ccore Cu))
          (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh
            K.horizon := by
  have hε11 : ε < 1 / 11 := (hεs.trans_lt fullNeckAccuracy_lt_one_hundredth).trans (by norm_num)
  obtain ⟨D₀, θ₀, Cu, hD₀, -, hθ₀, hCu, hwin⟩ :=
    exists_hwinYoungDeep_theta_of_far_radial.{u} hε hε11 hθ
  obtain ⟨Ccore, hCcore, hU⟩ := strong_necks_full_uniform_of_youngWindowDeep
    (fun H _ records => Surgery.Topology.RecordHypFar.{u} θ H records) ε hε hεs D₀ θ₀ hD₀ hθ₀
  refine ⟨Ccore, Cu, hCcore, hCu, ?_⟩
  intro P₀ g₀ B hB C1 C2 C1s C2s qcan qs τmin Ctime Cgrad κ hC1 hC2 hC1s hC2s hqcan hqs hτ hκ
  obtain ⟨phi, hphi, hpin⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P₀ g₀
  obtain ⟨qh, δmax, ρmax, εcap, Dcap, mcap, hqh, hδ, hρ, hεc, hD, hX⟩ :=
    hU Cu hwin P₀ g₀ B hB C1 C2 C1s C2s qs τmin Ctime Cgrad κ phi hC1 hC2 hC1s hC2s
      (hqcan.trans_le hqs) hτ hκ hphi
  refine ⟨qh, δmax, ρmax, εcap, Dcap, mcap, hqh, hδ, hρ, hεc, hD, ?_⟩
  intro p₀ δbound ρbound hacc hrad hord hδb hρb hΛ K IK pK records hKB hfam hrecHyp hnc hest
  have hcanK : ∀ k, K.EventSlabsCanonical ε C1 C2 qs τmin k := fun _ j _ =>
    (K.toHistory.event j).incoming.canonicalBefore_of_threshold_le hqs (hest.1 j).2.2.1
  have hderK : ∀ k, K.EventSlabsDerivative Ctime qs k := fun _ j _ =>
    (K.toHistory.event j).incoming.derivativeBoundBefore_of_threshold_le hqs (hest.1 j).1
  have hgradK : ∀ k, K.EventSlabsGradient Cgrad qs k := fun _ j _ =>
    (K.toHistory.event j).incoming.gradientBoundBefore_of_threshold_le hqs (hest.1 j).2.1
  have hspatK : ∀ k, K.EventSlabsSpatiallyCanonical ε C1s C2s qs k := fun _ j _ =>
    (hest.1 j).2.2.2
  have hpinK : K.EventSlabsPinched phi := fun j =>
    hpin K.toHistory IK pK records j.castSucc (K.time j.succ) (K.toHistory.event j).incoming
      (K.event_initial j)
  have key : ∀ (k : Fin (K.eventCount + 1)) (s : ℝ) (G : (K.stage k).IncomingSlab (K.time k) s)
      (hG0 : G.flow.metric (K.time k) = K.initialMetric k), K.time k < s → s ≤ K.horizon →
      G.CanonicalBefore ε C1 C2 qs τmin s → G.DerivativeBoundBefore Ctime qs s →
      G.GradientBoundBefore Cgrad qs s → G.SpatiallyCanonicalBefore ε C1s C2s qs s →
      (∀ t₀ ∈ Ioo (K.time k) s, (K.prefixAt k).TerminalNoncollapsedBefore rfl G hG0 κ ε t₀) →
      K.StronglyCanonicalBeforeFull k G ε ε (max C1 (max Ccore Cu))
          (max C2 (max (max Ccore Cu) (Cgrad : ℝ))) qh s := by
    intro k s G hG0 hks hsK hcanG hderG hgradG hspatG hterm
    have hH : (K.prefixAt k).InCutoffClass g₀ B p₀ δbound ρbound := by
      have hc : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))
          (0 : Fin (k.val + 1)) = 0 := Fin.ext (by simp)
      refine ⟨⟨Surgery.Topology.InitialIdentification.ofStageZero IK (congrArg K.stage hc)
        (congr_arg_heq K.initialMetric hc)⟩, rfl, (hks.trans_le hsK).trans_le hKB, ?_, hΛ⟩
      exact ((K.prefixAt k).hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily
        p₀ δbound ρbound).mpr
          ⟨pK, K.prefixRecords k records, K.isCanonicalCutoffRecordFamily_prefixAt k hfam⟩
    have hres := (hX p₀ δbound ρbound hacc hrad hord hδb hρb (K.prefixAt k) hH pK
      (K.prefixRecords k records) (K.isCanonicalCutoffRecordFamily_prefixAt k hfam)
      (hrecHyp.prefixRecords k) (K.eventSlabsPinched_prefixAt k hpinK)
      (K.eventSlabsCanonical_prefixAt k (hcanK k))
      (K.eventSlabsDerivative_prefixAt k (hderK k)) (K.eventSlabsGradient_prefixAt k (hgradK k))
      (K.eventSlabsSpatiallyCanonical_prefixAt k (hspatK k))
      (K.noncollapsedBefore_prefixAt k hnc (hks.le.trans hsK))).2 s G ⟨hsK.trans hKB, hG0⟩
      (hpin K.toHistory IK pK records k s G hG0) hcanG hderG hgradG hspatG hterm
    exact Surgery.Topology.RetainedCoreHistory.stronglyCanonicalBeforeFull_of_prefixAt hres
  refine ⟨fun j _ => ?_, fun hfinal => ?_⟩
  · have hsK : K.time j.succ ≤ K.horizon :=
      (K.time_strictMono.monotone (Fin.le_last _)).trans K.time_le_horizon
    exact key j.castSucc (K.time j.succ) (K.toHistory.event j).incoming (K.event_initial j)
      (K.time_strictMono Fin.castSucc_lt_succ) hsK (hcanK _ j (Fin.castSucc_lt_last j))
      (hderK _ j (Fin.castSucc_lt_last j)) (hgradK _ j (Fin.castSucc_lt_last j))
      (hest.1 j).2.2.2 fun t₀ ht₀ => K.terminalNoncollapsedBefore_prefixAt j
        (K.noncollapsedBefore_mono (ht₀.2.le.trans hsK) hnc)
  · obtain ⟨hderF, hgradF, hcanF, hspatF⟩ := hest.2 hfinal
    have hfin := K.terminalNoncollapsedBefore_finalSlab hfinal hnc
    exact key (Fin.last _) K.horizon _ (K.horizon_slab_initial_metric hfinal) hfinal le_rfl
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.canonicalBefore_of_threshold_le _ hqs hcanF)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_of_threshold_le _ hqs hderF)
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.gradientBoundBefore_of_threshold_le _ hqs hgradF) hspatF
      fun t₀ ht₀ T hT hTs hTt => hfin T hT hTs (hTt.trans ht₀.2.le)

def strongCore (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε ≤ εStrong.{u} then
    (native_strongFull_uniform_of_classFull_radial.{u} (θ := 5 / 4) (by norm_num) ε h.1
      h.2).choose
  else 1

def strongWindow (ε : ℝ) : ℝ :=
  if h : 0 < ε ∧ ε ≤ εStrong.{u} then
    (native_strongFull_uniform_of_classFull_radial.{u} (θ := 5 / 4) (by norm_num) ε h.1
      h.2).choose_spec.choose
  else 1

def strongC1 (ε C1 : ℝ) : ℝ :=
  max C1 (max (strongCore.{u} ε) (strongWindow.{u} ε))

def strongC2 (ε C2 : ℝ) (Cgrad : ℝ≥0) : ℝ :=
  max C2 (max (max (strongCore.{u} ε) (strongWindow.{u} ε)) (Cgrad : ℝ))

theorem one_le_strongC1 {C1 : ℝ} (h : 1 ≤ C1) (ε : ℝ) : 1 ≤ strongC1.{u} ε C1 :=
  h.trans (le_max_left _ _)

theorem C2_le_strongC2 (ε C2 : ℝ) (Cgrad : ℝ≥0) : C2 ≤ strongC2.{u} ε C2 Cgrad :=
  le_max_left _ _

theorem strongCore_eq {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ εStrong.{u}) :
    strongCore.{u} ε = (native_strongFull_uniform_of_classFull_radial.{u}
      (θ := 5 / 4) (by norm_num) ε hε hεs).choose :=
  dite_eq_left ⟨hε, hεs⟩

theorem strongWindow_eq {ε : ℝ} (hε : 0 < ε) (hεs : ε ≤ εStrong.{u}) :
    strongWindow.{u} ε = (native_strongFull_uniform_of_classFull_radial.{u}
      (θ := 5 / 4) (by norm_num) ε hε hεs).choose_spec.choose :=
  dite_eq_left ⟨hε, hεs⟩

theorem native_strongFull_uniform_radial_spec {ε : ℝ} (hε : 0 < ε)
    (hεs : ε ≤ εStrong.{u}) :
    ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (B : ℝ), 0 < B →
    ∀ (C1 C2 C1s C2s qcan qs τmin : ℝ) (Ctime Cgrad : ℝ≥0) (κ : ℝ),
      1 ≤ C1 → 1 ≤ C2 → 1 ≤ C1s → 1 ≤ C2s → 0 < qcan → qcan ≤ qs → 0 < τmin → 0 < κ →
    ∃ (qh δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
      qs ≤ qh ∧ 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : Surgery.Topology.RetainedCoreHistory.{u}), Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory →
      ∀ (pK : Surgery.Topology.CutoffParameters)
        (records : ∀ i : Fin K.eventCount, Surgery.Topology.GeometricCutoffRecord K.toHistory i pK),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        Surgery.Topology.RecordHypFar (5 / 4) K records →
        K.NoncollapsedBefore κ ε K.horizon →
        DifferentialGeometry.RicciFlow.Surgery.NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad →
        K.EventSlabsStronglyCanonicalFull ε ε (strongC1.{u} ε C1)
          (strongC2.{u} ε C2 Cgrad) qh (Fin.last K.eventCount) ∧
        ∀ hfinal : K.time (Fin.last K.eventCount) < K.horizon,
          K.StronglyCanonicalBeforeFull (Fin.last K.eventCount)
            ((K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl) ε ε
            (strongC1.{u} ε C1) (strongC2.{u} ε C2 Cgrad) qh K.horizon := by
  have hU := (native_strongFull_uniform_of_classFull_radial.{u} (θ := 5 / 4) (by norm_num)
    ε hε hεs).choose_spec.choose_spec.2.2
  rw [← strongWindow_eq hε hεs, ← strongCore_eq hε hεs] at hU
  exact hU

end DifferentialGeometry.RicciFlow.LongTime

end

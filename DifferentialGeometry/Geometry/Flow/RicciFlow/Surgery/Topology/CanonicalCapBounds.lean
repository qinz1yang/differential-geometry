module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialWindowBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowRestriction
public import DifferentialGeometry.Geometry.Neck.StandardCapWindowScalarBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.WindowVolumeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindow.UniformBounds
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion

@[expose] public section

section CanonicalCapScalarSource

noncomputable section
open Set Function Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_presented_cap_scalar_lower_bound_of_canonical_window
    (D : ℝ) (hD : StandardCap.transitionEnd < D) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
        {fixed : StaticCapScaffold} {m : ℕ} {ε : ℝ}, ε ≤ ε₀ → 2 ≤ m →
        ∀ {b : E.RetainedBoundaryIndex}
          (S : E.PresentedStaticCap fixed D m ε b), S.hasCanonicalWindow →
          ∀ z : Topology.Manifold.ThreeBall,
            S.neck.scale / 2 ≤ metricScalarAt S.witness.metric (S.witness.cap z) := by
  obtain ⟨ε₀, C, hε₀, _, hbound⟩ :=
    StandardCap.exists_uniform_window_scalar_bounds_of_metric_close D StandardCap.transitionEnd
      (hD.trans (lt_add_one D))
  refine ⟨ε₀, hε₀, ?_⟩
  intro P Q a s E fixed m ε hε hm b S hcanonical z
  obtain ⟨x₀, δ, k, d, w, _, hinner, hcap⟩ := hcanonical
  obtain ⟨x, hx, hpoint⟩ := hcap z
  have hsmall := w.properties.window_close
  change metricDerivENormSupOn
    {y : standardCapWindow D | (riemannianEDistOf StandardCap.metric 0 y.val).toReal < D} m
    w.windowMetric (StandardCap.metric.restrictOpen (standardCapWindow D))
      (StandardCap.metric.restrictOpen (standardCapWindow D)) < ENNReal.ofReal ε at hsmall
  simp only [StandardCap.distance_zero] at hsmall
  have hrestrict := metricDerivENormSupOn_mono
    (show {y : standardCapWindow D | ‖y.val‖ ≤ StandardCap.transitionEnd} ⊆
      {y : standardCapWindow D | ‖y.val‖ < D} from fun y hy => hy.trans_lt hD)
    hm w.windowMetric (StandardCap.metric.restrictOpen (standardCapWindow D))
      (StandardCap.metric.restrictOpen (standardCapWindow D))
  have hscalar := (hbound w.windowMetric
    (hrestrict.trans_lt (hsmall.trans_le (ENNReal.ofReal_le_ofReal hε))) x hx).1
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ S.window :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv S.window
      S.window_smooth.contMDiff
      (fun p => (S.window_smooth.isImmersion.isImmersionAt p).mfderiv_injective (by simp)) rfl
  have heq := (curvature_of_injective_local_isometry w.windowMetric
    (scaleMetric S.neck.scale S.neck.scale_pos E.outputMetric) S.window hlocal
    S.window_smooth.isEmbedding.injective (fun y v z => by
      rw [scaleMetric_inner]
      exact hinner y v z) x).1
  rw [metricScalarAt_scaleMetric] at heq
  have hnormalized : S.neck.scale * metricScalarAt w.windowMetric x =
      metricScalarAt E.outputMetric (S.window x) := by
    rw [heq, ← mul_assoc, mul_inv_cancel₀ S.neck.scale_pos.ne', one_mul]
  have hlower := mul_le_mul_of_nonneg_left hscalar.le S.neck.scale_pos.le
  rw [hnormalized, hpoint, ← S.scalar_eq E] at hlower
  simpa only [div_eq_mul_inv, one_mul] using hlower

private theorem scale_half_le_of_scalar_eq {r a b : ℝ}
    (hr : 0 < r) (ha : (1 : ℝ) / 2 ≤ a) (hab : a = r⁻¹ * b) : r / 2 ≤ b := by
  have hnormalized : r * a = b := by
    rw [hab, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hlower := mul_le_mul_of_nonneg_left ha hr.le
  rw [hnormalized] at hlower
  simpa only [div_eq_mul_inv, one_mul] using hlower

theorem exists_presented_cap_scalar_lower_bound_of_canonical_window_core
    (Dstar : ℝ) (hD : StandardCap.transitionEnd < Dstar) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
        {fixed : StaticCapScaffold} {D : ℝ} {m : ℕ} {ε : ℝ}, Dstar ≤ D → ε ≤ ε₀ → 2 ≤ m →
        ∀ {b : E.RetainedBoundaryIndex}
          (S : E.PresentedStaticCap fixed D m ε b), S.hasCanonicalWindow →
          ∀ z : Topology.Manifold.ThreeBall,
            S.neck.scale / 2 ≤ metricScalarAt S.witness.metric (S.witness.cap z) := by
  obtain ⟨ε₀, C, hε₀, _, hbound⟩ :=
    StandardCap.exists_uniform_window_scalar_bounds_of_metric_close Dstar
      StandardCap.transitionEnd (hD.trans (lt_add_one Dstar))
  refine ⟨ε₀, hε₀, ?_⟩
  intro P Q a s E fixed D m ε hDD hε hm b S hcanonical z
  obtain ⟨x₀, δ, k, d, w, _, hinner, hcap⟩ := hcanonical
  obtain ⟨x, hx, hpoint⟩ := hcap z
  have hDpos : 0 < Dstar := StandardCap.transitionEnd_pos.trans hD
  let ws := w.restrictWindow hDpos hDD
  have hs : standardCapWindow Dstar ≤ standardCapWindow D := fun _ hy =>
    hy.trans_le (add_le_add hDD le_rfl)
  let inc := TopologicalSpace.Opens.inclusion hs
  let x' : standardCapWindow Dstar := ⟨x.val, show ‖x.val‖ < Dstar + 1 by
    linarith [hx.trans_lt hD]⟩
  have hsmall := ws.properties.window_close
  change metricDerivENormSupOn
    {y : standardCapWindow Dstar |
      (riemannianEDistOf StandardCap.metric 0 y.val).toReal < Dstar} m
    ws.windowMetric (StandardCap.metric.restrictOpen (standardCapWindow Dstar))
      (StandardCap.metric.restrictOpen (standardCapWindow Dstar)) < ENNReal.ofReal ε at hsmall
  simp only [StandardCap.distance_zero] at hsmall
  have hrestrict := metricDerivENormSupOn_mono
    (show {y : standardCapWindow Dstar | ‖y.val‖ ≤ StandardCap.transitionEnd} ⊆
      {y : standardCapWindow Dstar | ‖y.val‖ < Dstar} from fun y hy => hy.trans_lt hD)
    hm ws.windowMetric (StandardCap.metric.restrictOpen (standardCapWindow Dstar))
      (StandardCap.metric.restrictOpen (standardCapWindow Dstar))
  have hscalar : (1 : ℝ) / 2 < metricScalarAt ws.windowMetric x' := (hbound ws.windowMetric
    (hrestrict.trans_lt (hsmall.trans_le (ENNReal.ofReal_le_ofReal hε))) x' hx).1
  have hinc : ContMDiff ThreeModel ThreeModel ∞ inc := contMDiff_inclusion hs
  have hJ : ContMDiff ThreeModel ThreeModel ∞ (S.window ∘ inc) :=
    S.window_smooth.contMDiff.comp hinc
  have hderiv (p : standardCapWindow Dstar) :
      mfderiv ThreeModel ThreeModel (S.window ∘ inc) p =
        mfderiv ThreeModel ThreeModel S.window (inc p) := by
    have hd := mfderiv_comp p (S.window_smooth.contMDiff.mdifferentiableAt (by simp))
      (hinc.mdifferentiableAt (by simp))
    simp only [inc, mfderiv_opens_incl] at hd
    dsimp only [TangentSpace] at hd ⊢
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun f : ThreeSpace →L[ℝ] ThreeSpace => f v) hd
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (S.window ∘ inc) :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv
      (S.window ∘ inc) hJ
      (fun p => by
        rw [hderiv]
        exact (S.window_smooth.isImmersion.isImmersionAt (inc p)).mfderiv_injective (by simp))
      rfl
  have hinj : Function.Injective (S.window ∘ inc) := fun p q h => by
    have h' := S.window_smooth.isEmbedding.injective h
    exact Subtype.ext (congrArg (fun y : standardCapWindow D => y.val) h')
  have heq : metricScalarAt ws.windowMetric x' =
      metricScalarAt (scaleMetric S.neck.scale S.neck.scale_pos E.outputMetric)
        ((S.window ∘ inc) x') := (curvature_of_injective_local_isometry ws.windowMetric
    (scaleMetric S.neck.scale S.neck.scale_pos E.outputMetric) (S.window ∘ inc) hlocal hinj
    (fun y v v' => by
      rw [scaleMetric_inner,
        StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric]
      change w.windowMetric.inner (inc y) v v' = _
      rw [hderiv]
      exact hinner (inc y) v v') x').1
  rw [metricScalarAt_scaleMetric] at heq
  have hx'eq : (S.window ∘ inc) x' = S.window x := rfl
  have hlower := scale_half_le_of_scalar_eq S.neck.scale_pos hscalar.le heq
  simpa only [hx'eq, hpoint, ← S.scalar_eq E] using hlower

theorem exists_uniform_presented_cap_scalar_abs_bound_of_canonical_window :
    ∃ C : ℝ, 0 < C ∧
      ∀ {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
        {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ},
        StandardCap.transitionEnd < D → ε ≤ 1 / 2 → 2 ≤ m →
        ∀ {b : E.RetainedBoundaryIndex}
          (S : E.PresentedStaticCap fixed D m ε b), S.hasCanonicalWindow →
          ∀ z : Topology.Manifold.ThreeBall,
            |metricScalarAt S.witness.metric (S.witness.cap z)| ≤ C * S.neck.scale := by
  obtain ⟨C, hC, hbound⟩ := StandardCap.exists_uniform_window_image_scalar_bound_of_scaled_pullback
  refine ⟨C, hC, ?_⟩
  intro P Q a s E fixed D ε m hD hε hm b S hcanonical z
  obtain ⟨x₀, δ, k, d, w, _, hinner, hcap⟩ := hcanonical
  obtain ⟨x, hx, hpoint⟩ := hcap z
  have hscalar := hbound w hε hm E.outputMetric S.window S.window_smooth
    S.neck.scale S.neck.scale_pos hinner x (hx.trans_lt hD)
  rw [hpoint, ← S.scalar_eq E] at hscalar
  exact hscalar

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end CanonicalCapScalarSource

section TerminalCapVolumeSource

noncomputable section
open DifferentialGeometry.CheegerGromovCompactness

open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_uniform_canonical_cap_nearby_ball_volume_lower
    (D r eps R₁ : ℝ) (C : ℝ≥0)
    (heps : 0 < eps) (hepssmall : eps ≤ 1 / 1000)
    (hr : StandardCap.transitionEnd + eps⁻¹ + 1 < r)
    (hfit : 64 * (r + eps⁻¹) < D)
    (hR₁ : 0 < R₁) (hRmargin : R₁ + 1 < D) :
    ∃ C₀ η ε₀ δ₀ κ : ℝ, 0 < C₀ ∧ 0 < κ ∧ 0 < η ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 < δ₀ ∧
      ∀ (H : ObservedHistory.{u}) (j : Fin H.eventCount) (last : Fin (H.eventCount + 1))
        (hle : j.succ ≤ last) (s : ℝ) (G : (H.stage last).IncomingSlab (H.time last) s)
        (L : G.TerminalLimitMetric), G.flow.base.metric (H.time last) = H.initialMetric last →
      ∀ (parameters : CutoffParameters) (records : ∀ k : Fin H.eventCount, GeometricCutoffRecord H k parameters)
        (b : (H.event j).RetainedBoundaryIndex),
      ((records j).static b).hasCanonicalWindow → D + 1 ≤ parameters.modelRadius →
      ⌈eps⁻¹⌉₊ + 2 ≤ parameters.modelOrder → parameters.modelAccuracy ≤ ε₀ →
      ∀ q₀ a₀ : ℝ, 0 < q₀ → q₀ ≤ C₀ * ((records j).static b).neck.scale →
      1 ≤ a₀ * ((records j).static b).neck.scale →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last → ∀ c, (records k).delta c ≤ δ₀) →
      (∀ k : Fin H.eventCount, j.succ ≤ k.castSucc → k.succ ≤ last →
        ∀ y : (H.stage k.castSucc).Carrier, ∀ t ∈ Ioo (H.time k.castSucc) (H.time k.succ),
          q₀ < (H.event k).incoming.flow.scalar t y →
          |derivWithin (fun v => (H.event k).incoming.flow.scalar v y) (Iic t) t| ≤
            C * (H.event k).incoming.flow.scalar t y ^ 2) →
      (∀ y : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s, q₀ < G.flow.scalar t y →
        |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
      ((records j).static b).neck.scale * (s - H.time j.succ) ≤ η →
      ∀ (z : Topology.Manifold.ThreeBall) (x : G.terminalRegularOpen)
        (A : BackwardPointTrace H j.succ last hle x.val),
      A.point j.succ le_rfl hle = ((records j).static b).inclusion (((records j).static b).witness.cap z) →
      ∀ (Q Cscale d : ℝ), 0 < Q →
      ((records j).static b).neck.scale ≤ Cscale * Q → 0 ≤ d →
      ∀ y : G.terminalRegularOpen,
      riemannianEDistOf L.metric x y ≤ ENNReal.ofReal (d / Real.sqrt Q) →
      2 * StandardCap.transitionEnd + d * Real.sqrt Cscale < R₁ / 2 →
      ∀ a : ℝ, 0 < a → a * Real.sqrt Cscale ≤ 1 →
        ENNReal.ofReal κ * ENNReal.ofReal (a / Real.sqrt Q) ^ 3 ≤
          Integral.Measure.riemannianVolumeMeasure ThreeModel G.terminalRegularOpen L.metric
            (riemannianBallOf L.metric y (a / Real.sqrt Q)) := by
  have htransition_lt : StandardCap.transitionEnd < D := by
    linarith only [StandardCap.transitionEnd_pos, inv_pos.mpr heps, hr, hfit]
  have hD : 0 < D := StandardCap.transitionEnd_pos.trans htransition_lt
  obtain ⟨C₀, hC₀, _, η, ε₀, δ₀, B, hB, hη, hε₀, hεhalf, hδ₀, hprepared⟩ :=
    exists_uniform_prepared_incoming_cap_curvature_derivative_bound.{u, 0, 0, u}
      0 D r eps C heps hepssmall hr hfit
  obtain ⟨κ,hκ,hvolume⟩ := StandardCap.exists_uniform_nearby_scaled_window_ball_volume_lower R₁ hR₁
  refine ⟨C₀, η, ε₀, δ₀, κ, hC₀, hκ, hη, hε₀, hεhalf, hδ₀, ?_⟩
  intro H j last hle s G L hinit parameters records b hcanonical hmargin hm hε q₀ a₀ hq₀
    hq₀cap hacap hfixed hlower hδ hderiv hfinal htime z x A hbirth Q Cscale d hQ
    hscale hd y hnear hreserve a ha hsmall
  let S := (records j).static b
  have hCscale : 0 < Cscale := by
    have hpos : 0 < Cscale * Q := S.neck.scale_pos.trans_le hscale
    exact (mul_pos_iff_of_pos_right hQ).mp hpos
  obtain ⟨x₀, δ, k, datum, w, hdatum, hmetric, hcap⟩ := hcanonical
  obtain ⟨u, hu, hucap⟩ := hcap z
  let inc : standardCapWindow D → standardCapWindow parameters.modelRadius :=
    TopologicalSpace.Opens.inclusion (by
      intro v hv
      change ‖v‖ < parameters.modelRadius + 1
      change ‖v‖ < D + 1 at hv
      exact hv.trans_le (hmargin.trans (le_add_of_nonneg_right zero_le_one)))
  let uSmall : standardCapWindow D := ⟨u.val, by
    change ‖u.val‖ < D + 1
    exact (hu.trans_lt htransition_lt).trans (lt_add_one D)⟩
  have hinc : inc uSmall = u := Subtype.ext rfl
  have hmetric' : ∀ v (a b : TangentSpace ThreeModel v), w.windowMetric.inner v a b =
      S.neck.scale * (H.initialMetric j.succ).inner (S.window v)
        (mfderiv ThreeModel ThreeModel S.window v a) (mfderiv ThreeModel ThreeModel S.window v b) := by
    intro v a b
    rw [← H.event_output j]
    exact hmetric v a b
  have hbirth' : A.point j.succ le_rfl hle = (S.window ∘ inc) uSmall := by
    rw [Function.comp_apply, hinc, hucap]
    exact hbirth
  obtain ⟨Ξ, hΞ, hΞbirth, hΞpoint, hΞmetric, hΞjets⟩ :=
    hprepared w hmargin (by simpa only [Nat.max_zero] using hm) hε H j.succ last hle s G L
      hinit S.window S.window_smooth S.neck.scale q₀ a₀ S.neck.scale_pos hq₀ hq₀cap hacap
      hmetric' parameters records hfixed hlower hδ hderiv hfinal htime uSmall x A hbirth'
  let Φ := H.backwardSurvivorIncomingMap j.succ last hle G ∘ Ξ
  have hlocal : IsLocalDiffeomorph ThreeModel ThreeModel ∞ Φ :=
    isLocalDiffeomorph_comp (H.backwardSurvivorIncomingMap_isLocalDiffeomorph j.succ last hle G)
      (fun p => DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq rfl
        (hΞ.isImmersion.isImmersionAt p))
  have hinj : Function.Injective Φ :=
    (H.backwardSurvivorIncomingMap_injective j.succ last hle G).comp hΞ.isEmbedding.injective
  have hemb : IsSmoothEmbedding ThreeModel ThreeModel ∞ Φ :=
    Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective hlocal hinj
  apply hvolume L.metric Φ hemb S.neck.scale Q Cscale S.neck.scale_pos hQ hCscale
    hscale hΞmetric hRmargin uSmall y d hd
  · simpa only [Φ, Function.comp_apply, hΞpoint] using hnear
  · change 2 * ‖u.val‖ + d * Real.sqrt Cscale < R₁ / 2
    exact (add_le_add (mul_le_mul_of_nonneg_left hu
      (by norm_num : (0 : ℝ) ≤ 2)) (le_refl (d * Real.sqrt Cscale))).trans_lt hreserve
  · exact ha
  · exact hsmall

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
end
end TerminalCapVolumeSource

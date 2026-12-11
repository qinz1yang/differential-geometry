module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedTraceVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParabolicSeedVolumePort
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallParabolicCurvaturePresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallParabolicCurvatureRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.VectorThreshold

public section

section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem regular_history_canonical_of_supply
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {ε C1 C2 : ℝ} (hb : LargerBallCanonicalLateSupply F ε C1 C2)
    {A : ℝ} (hA : 0 < A) :
    ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → H.time (H.activeStage t) < (t : ℝ) →
          2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
          ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
            K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage t) t) y →
            ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t) ε C1 C2 y,
              W.capTubeHasNeckChart ε := by
  obtain ⟨K₁, T, hK₁, hT, hbody⟩ := hb A hA
  refine ⟨K₁, T, hK₁, hT, ?_⟩
  intro n H t p r hTt hage htime hsmall hvol y hy hR
  have htpos : 0 < (t : ℝ) := (H.time_nonneg _).trans_lt hage
  have htn : (t : ℝ) ≤ (n : ℝ) := t.2.2.trans_eq (F.tower.horizon_eq n)
  have hnotH : (t : ℝ) ∉ H.eventTimes :=
    (LongTime.regular_iff_not_mem_eventTimes htpos).mp hage
  have hnot : (t : ℝ) ∉ F.observation.eventTimes := fun he =>
    hnotH ((ObservationTower.mem_eventTimes_iff_mem_history_eventTimes (T := F.observation) n htpos htn).mp he)
  have hpreceding : (F.observation.observe t htpos.le).time
      (Fin.last (F.observation.observe t htpos.le).eventCount) < (t : ℝ) := by
    obtain ⟨s₀, hs₀⟩ := LongTime.regularSlice_exists_of_not_eventTime F.observation t htpos hnot
    rcases s₀ with ⟨u, _hu, _hureg, hupre⟩
    change u = (t : ℝ) at hs₀
    subst u
    exact hupre
  let s : RegularSlice F.observation := ⟨t, htpos, hnot, hpreceding⟩
  let K := H.restrict t
  let uK : Icc (0 : ℝ) K.horizon := ⟨t, t.2.1, le_rfl⟩
  let us : Icc (0 : ℝ) s.history.horizon := ⟨t, htpos.le, le_rfl⟩
  have R : s.history.SamePresentation K :=
    F.observation.observe_eq_atIndex n t htpos.le htn
  have eR : s.history.stageAt us = K.stageAt uK := R.stageAt_eq us
  have eK : K.stageAt uK = H.stageAt t := H.restrict_stageAt t uK
  have e : s.history.stageAt us = H.stageAt t := eR.trans eK
  have hm : HEq (s.history.stageMetric (s.history.activeStage us) us)
      (H.stageMetric (H.activeStage t) t) :=
    (R.sliceMetric_heq us).trans (H.restrict_sliceMetric t uK)
  let pK : (K.stageAt uK).Carrier := cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier eK.symm) p
  let pS : (s.history.stageAt us).Carrier :=
    cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier eR.symm) pK
  have hpK : HEq pK p := cast_heq _ _
  have hpSK : HEq pS pK := cast_heq _ _
  have hpS : HEq pS p := hpSK.trans hpK
  have hpLift : LongTime.restrictPoint H t uK pK = p :=
    eq_of_heq ((LongTime.restrictPoint_heq H t uK pK).trans hpK)
  have hseedK : hasSmallParabolicCurvature K uK pK r := by
    apply small_parabolic_curvature_restrict_iff.mpr
    rw [hpLift]
    exact hsmall
  have hseedS := smallParabolicCurvature_of_samePresentation R us pS pK hpSK.symm r hseedK
  let yS : (s.history.stageAt us).Carrier := cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier e.symm) y
  have hyS : HEq yS y := cast_heq _ _
  have hvolS : ENNReal.ofReal (A⁻¹ * r ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage us) us) pS r :=
    hvol.trans_eq (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ballVolume_heq e hm hpS r).symm
  have hyBall : yS ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage us) us)
      pS (A * r) := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq e hm hpS hyS (A * r)).mpr hy
  have hRS : K₁ * (r ^ 2)⁻¹ ≤
      metricScalarAt (s.history.stageMetric (s.history.activeStage us) us) yS :=
    hR.trans_eq (metricScalarAt_heq e hm hyS).symm
  have hWS := hbody s hTt pS r htime hseedS hvolS yS hyBall hRS
  exact canonicalWitness_heq e.symm hm.symm hyS.symm hWS

end DifferentialGeometry.RicciFlow.LongTime

end

end

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem seed_spatial_window_of_regular_supply
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {ε C1 C2 : ℝ} (hb : LargerBallCanonicalLateSupply F ε C1 C2)
    {A : ℝ} (hA : 0 < A) :
    ∃ Kwin Twin : ℝ, 0 < Kwin ∧ 0 < Twin ∧
      ∀ n, let H := (F.tower.history n).toHistory
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        Twin ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
      ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
        (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
      ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
      ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
        (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) → H.time (H.activeStage v) < (v : ℝ) →
      ∀ y ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        Kwin * (r ^ 2)⁻¹ ≤ metricScalarAt (H.stageMetric (H.activeStage v) v) y →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) ε C1 C2 y,
          W.capTubeHasNeckChart ε := by
  let A' : ℝ := 51200 * Real.exp 57 * A
  have hA' : A' = 51200 * Real.exp 57 * A := rfl
  have hA'pos : 0 < A' := by dsimp only [A']; positivity
  obtain ⟨KG, TG, hKG, hTG, hbody⟩ := regular_history_canonical_of_supply hb hA'pos
  refine ⟨10000 * KG, 2 * TG, by positivity, by positivity, ?_⟩
  intro n H t p r hTt htime hsmall hvol aSeed haT hclock seedTrace v hav hvt hv hage y hy hR
  have hr : 0 < r := hsmall.1
  obtain ⟨hseedV, hvolV, htimeV⟩ :=
    hasSmallParabolicCurvature.earlier_seed_on_half_depth haT p r A htime hclock hsmall hvol seedTrace v hav hvt hv
  set O := seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt)
  have hexp : 1 ≤ Real.exp 57 := Real.one_le_exp (by norm_num)
  have hTv : TG ≤ (v : ℝ) := by nlinarith [sq_nonneg r]
  have hinv : A'⁻¹ ≤ A⁻¹ * Real.exp (-57) / 512 := by
    rw [hA', Real.exp_neg]
    have he : 0 < Real.exp 57 := Real.exp_pos 57
    rw [mul_inv, mul_inv]
    have : (51200 : ℝ)⁻¹ ≤ 1 / 512 := by norm_num
    calc (51200 : ℝ)⁻¹ * (Real.exp 57)⁻¹ * A⁻¹ ≤ 1 / 512 * (Real.exp 57)⁻¹ * A⁻¹ := by
          gcongr
      _ = A⁻¹ * (Real.exp 57)⁻¹ / 512 := by ring
  have hvolA' : ENNReal.ofReal (A'⁻¹ * (r / 100) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) O (r / 100) :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv (by positivity))).trans hvolV
  have hball : A * r ≤ A' * (r / 100) := by
    rw [hA']
    have : A * r ≤ 512 * Real.exp 57 * A * r := by
      have h1 : 1 ≤ 512 * Real.exp 57 := by nlinarith
      nlinarith [mul_pos hA hr]
    nlinarith
  have hy' := riemannianBallOf_mono _ O hball hy
  have hscale : KG * ((r / 100) ^ 2)⁻¹ = (10000 * KG) * (r ^ 2)⁻¹ := by
    rw [div_pow, inv_div, div_eq_mul_inv]
    ring
  have hRV : KG * ((r / 100) ^ 2)⁻¹ ≤
      metricScalarAt (H.stageMetric (H.activeStage v) v) y := by
    rw [hscale]
    exact hR
  exact hbody n v O (r / 100) hTv hage htimeV hseedV hvolA' y hy' hRV

end DifferentialGeometry.RicciFlow.LongTime

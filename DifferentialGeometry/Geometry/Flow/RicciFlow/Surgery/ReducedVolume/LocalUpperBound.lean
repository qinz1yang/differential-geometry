module

public import DifferentialGeometry.Geometry.Metric.MetricGaussianTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Truncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.HistoryExponential
public import DifferentialGeometry.Analysis.Estimates.ENNReal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.WindowSolutionMap
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.ParabolicBallRange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.VolumeDistortion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.MinimizingDomain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryParabolicBallForwardFlow
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.DensityBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.Monotonicity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.EventBaseGaussianBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.Monotonicity
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaInequality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Measurability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension

@[expose] public section

section GaussianBound

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature (metricScalarAt)

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {T B v : ℝ}
  {p : (H.stage last).Carrier}

private theorem exists_lt_historyReducedJacobian_le_gaussian {hle : first ≤ last}
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hv : 0 < v) {Z₀ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p} (hZ₀ : Z₀ ∈ H.historyMinDomain hle T B v p) :
    ∃ (k : Fin (H.eventCount + 1)) (hkl : k ≤ last) (v' : ℝ), 0 < v' ∧ v' ≤ v ∧
      T - v' ^ 2 ∈ H.stageDomain k ∧ ∀ hZ : Z₀ ∈ H.historyLExpDomain hkl T v' p,
        H.historyReducedJacobian hkl T v' p ⟨Z₀, hZ⟩ ≤
          (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * Real.exp (-(H.stageMetric last T).inner p Z₀ Z₀) := by
  have hZd := historyMinDomain_subset_historyLExpDomain hZ₀
  have hTl := stageDomain_last_of_historyLExpDomain (⟨Z₀, hZd⟩ : H.historyLExpDomain hle T v p)
  rcases (H.time_le_of_mem_stageDomain hTl).eq_or_lt with heq | hlt
  · obtain ⟨k, hkl, δ, hδ, hδv, hG⟩ :=
      exists_pos_historyReducedJacobian_le_gaussian_of_time_eq heq hfloor hv hZ₀
    obtain ⟨hk, hle'⟩ := hG (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
    exact ⟨k, hkl, δ / 2, half_pos hδ, (half_lt_self hδ).le.trans hδv, hk, hle'⟩
  · have hm : 0 < min v (Real.sqrt (T - H.time last)) :=
      lt_min hv (Real.sqrt_pos.2 (by linarith))
    set v₀ := min v (Real.sqrt (T - H.time last)) / 2 with hv₀def
    have hv₀ : 0 < v₀ := half_pos hm
    have hv₀m : v₀ < min v (Real.sqrt (T - H.time last)) := half_lt_self hm
    have hv₀v : v₀ ≤ v := (hv₀m.trans_le (min_le_left _ _)).le
    have hdom : ∀ w, 0 < w → w ≤ v₀ → T - w ^ 2 ∈ H.stageDomain last := by
      intro w hw hwv
      have h1 : w ^ 2 < T - H.time last :=
        (Real.lt_sqrt hw.le).1 (hwv.trans_lt (hv₀m.trans_le (min_le_right _ _)))
      exact H.mem_stageDomain_of_mem_Ioo ⟨by linarith, lt_of_lt_of_le (by linarith [pow_pos hw 2])
        (H.le_stageEndTime_of_mem_stageDomain hTl)⟩
    have hZ₀' : Z₀ ∈ H.historyMinDomain (le_refl last) T B v₀ p :=
      mem_historyMinDomain_of_le hfloor (le_refl last) hv₀ hv₀v (hdom v₀ hv₀ le_rfl) hZ₀
    obtain ⟨δ, hδ, hG⟩ := exists_pos_historyReducedJacobian_le_gaussian hlt hfloor hv₀ hZ₀'
    have hm' : 0 < min δ v₀ := lt_min hδ hv₀
    set v' := min δ v₀ / 2 with hv'def
    have hv' : 0 < v' := half_pos hm'
    have hv'm : v' < min δ v₀ := half_lt_self hm'
    have hv'δ : v' < δ := hv'm.trans_le (min_le_left _ _)
    have hv'v₀ : v' ≤ v₀ := (hv'm.trans_le (min_le_right _ _)).le
    exact ⟨last, le_rfl, v', hv', hv'v₀.trans hv₀v, hdom v' hv' hv'v₀,
      fun hZ => hG v' ⟨hv', hv'δ⟩ hZ⟩

theorem historyReducedJacobian_le_gaussian {hle : first ≤ last}
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hv : 0 < v) (Z : H.historyLExpDomain hle T v p) (hZ : Z.1 ∈ H.historyMinDomain hle T B v p) :
    H.historyReducedJacobian hle T v p Z ≤
      (Real.pi ^ ((3 : ℝ) / 2))⁻¹ * Real.exp (-(H.stageMetric last T).inner p Z.1 Z.1) := by
  obtain ⟨k, hkl, v', hv', hv'v, hk, hG⟩ :=
    exists_lt_historyReducedJacobian_le_gaussian hfloor hv hZ
  have hfk : first ≤ k :=
    first_le_of_mem_stageDomain hv'.le hv'v (isHistoryLGeodesicOn_historyLCurve Z).1 hk
  exact (historyReducedJacobian_le_of_le hfloor hfk hkl hv' hv'v hk Z hZ).trans (hG _)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

end GaussianBound

section TailEstimate

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open scoped Topology ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature (metricScalarAt)

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

private local instance : MeasurableSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace

private local instance : BorelSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := ⟨rfl⟩

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {T B v : ℝ}
  {p : (H.stage last).Carrier}

theorem lintegral_image_historyMinDomain_tail_le {hle : first ≤ last}
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B ≤ metricScalarAt (H.stageMetric j t) x)
    (hT : T ∈ Ico (H.time last) (H.stageEndTime last)) (hv : 0 < v) (R : ℝ) :
    ∫⁻ q in H.historyLExp hle T v p '' (Subtype.val ⁻¹' (H.historyMinDomain hle T B v p ∩
        {Z | R < Real.sqrt ((H.stageMetric last T).inner p Z Z)})),
        H.regularizedDensity first last hle T B v p q
        ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage first).Carrier
          (H.stageMetric first (T - v ^ 2)) ≤
      ∫⁻ Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace in {Z | R < Real.sqrt ((H.stageMetric last T).inner p Z Z)},
        ENNReal.ofReal ((Real.pi ^ ((3 : ℝ) / 2))⁻¹ * H.historyLSourceDensity T p *
          Real.exp (-(H.stageMetric last T).inner p Z Z)) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) := by
  classical
  rcases (H.historyMinDomain hle T B v p).eq_empty_or_nonempty with hK0 | ⟨Z₀, hZ₀⟩
  · have hempty : Subtype.val ⁻¹' (H.historyMinDomain hle T B v p ∩
        {Z | R < Real.sqrt ((H.stageMetric last T).inner p Z Z)}) =
        (∅ : Set (H.historyLExpDomain hle T v p)) := by
      ext Z
      refine iff_of_false (fun hZ => ?_) (notMem_empty Z)
      have h1 : Z.1 ∈ H.historyMinDomain hle T B v p := hZ.1
      rw [hK0] at h1
      exact h1
    rw [hempty, image_empty, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le
  set Tail : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := {Z | R < Real.sqrt ((H.stageMetric last T).inner p Z Z)}
    with hTail
  set K : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := H.historyMinDomain hle T B v p ∩ Tail with hKdef
  have hZ₀d : Z₀ ∈ H.historyLExpDomain hle T v p := historyMinDomain_subset_historyLExpDomain hZ₀
  obtain ⟨U, hU, hMU, hUd, ⟨f, hf, hfeq⟩, -⟩ :=
    exists_isOpen_superset_historyMinDomain_subset_historyLExpDomain (hle := hle) (p := p)
      hv hT hfloor (H.historyLExp hle T v p ⟨Z₀, hZ₀d⟩)
  have hKU : K ⊆ U := fun Z hZ => hMU hZ.1
  have hTailo : IsOpen Tail := by
    have hc : Continuous fun Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => (H.stageMetric last T).inner p Z Z :=
      (H.stageMetric last T).inner p |>.continuous₂.comp (continuous_id.prodMk continuous_id)
    exact isOpen_lt continuous_const (Real.continuous_sqrt.comp hc)
  have hKm : MeasurableSet K :=
    (measurableSet_historyMinDomain hv hT hfloor).inter hTailo.measurableSet
  have himg : H.historyLExp hle T v p '' (Subtype.val ⁻¹' K) = f '' K := by
    ext q
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨Z.1, hZ, hfeq Z.1 Z.2⟩
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨⟨Z, historyMinDomain_subset_historyLExpDomain hZ.1⟩, hZ,
        (hfeq Z (historyMinDomain_subset_historyLExpDomain hZ.1)).symm⟩
  have hpt : ∀ Z ∈ K,
      ENNReal.ofReal (paramDensity (H.stageMetric first (T - v ^ 2)) f Z) *
          H.regularizedDensity first last hle T B v p (f Z) ≤
        ENNReal.ofReal ((Real.pi ^ ((3 : ℝ) / 2))⁻¹ * H.historyLSourceDensity T p *
          Real.exp (-(H.stageMetric last T).inner p Z Z)) := by
    intro Z hZ
    have hZd : Z ∈ H.historyLExpDomain hle T v p := hUd (hKU hZ)
    have hJ : paramDensity (H.stageMetric first (T - v ^ 2)) f Z =
        H.historyLJacobianDensity hle T v p ⟨Z, hZd⟩ ⟨first, le_rfl, hle⟩ v := by
      refine paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (Z₀ := ⟨Z, hZd⟩)
        ⟨first, le_rfl, hle⟩ v ?_
      filter_upwards [hU.mem_nhds (hKU hZ)] with W hW
      rw [hfeq W (hUd hW), historyLCurveMap_of_mem _ _ (hUd hW)]
      rfl
    have hsrc := H.historyLSourceDensity_pos (T := T) (p := p)
    have e := ofReal_historyReducedJacobian_eq hfloor hv (Z₀ := ⟨Z, hZd⟩) hZ.1
    have hG := historyReducedJacobian_le_gaussian hfloor hv ⟨Z, hZd⟩ hZ.1
    have key : ENNReal.ofReal (H.historyLJacobianDensity hle T v p ⟨Z, hZd⟩
          ⟨first, le_rfl, hle⟩ v) * H.regularizedDensity first last hle T B v p
            (H.historyLExp hle T v p ⟨Z, hZd⟩) =
        ENNReal.ofReal (H.historyLSourceDensity T p) *
          ENNReal.ofReal (H.historyReducedJacobian hle T v p ⟨Z, hZd⟩) := by
      rw [e, ← mul_assoc, ← ENNReal.ofReal_mul hsrc.le, mul_div_cancel₀ _ hsrc.ne']
    rw [hJ, hfeq Z hZd, key, ← ENNReal.ofReal_mul hsrc.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc H.historyLSourceDensity T p * H.historyReducedJacobian hle T v p ⟨Z, hZd⟩ ≤
          H.historyLSourceDensity T p * ((Real.pi ^ ((3 : ℝ) / 2))⁻¹ *
            Real.exp (-(H.stageMetric last T).inner p Z Z)) :=
        mul_le_mul_of_nonneg_left hG hsrc.le
      _ = _ := by ring
  rw [show H.historyLExp hle T v p '' (Subtype.val ⁻¹' (H.historyMinDomain hle T B v p ∩
      {Z | R < Real.sqrt ((H.stageMetric last T).inner p Z Z)})) = f '' K from himg]
  calc _ ≤ ∫⁻ Z in K, ENNReal.ofReal (paramDensity (H.stageMetric first (T - v ^ 2)) f Z) *
          H.regularizedDensity first last hle T B v p (f Z) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :=
        lintegral_image_le_lintegral_paramDensity_mul _ hU hKm hKU hf _
    _ ≤ ∫⁻ Z in K, ENNReal.ofReal ((Real.pi ^ ((3 : ℝ) / 2))⁻¹ * H.historyLSourceDensity T p *
          Real.exp (-(H.stageMetric last T).inner p Z Z)) ∂(Analysis.Integration.Measure.Chart.modelHaar (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :=
        setLIntegral_mono' hKm hpt
    _ ≤ _ := lintegral_mono_set inter_subset_right

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

end TailEstimate

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Parametric

namespace DifferentialGeometry.RicciFlow.Surgery.ReducedVolume
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature (metricScalarAt)

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

private local instance : MeasurableSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := borel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace

private local instance : BorelSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := ⟨rfl⟩

theorem historyReducedVolumeLocalUpperBound_holds :
    Noncollapsing.HistoryReducedVolumeLocalUpperBound.{u} := by
  refine ⟨(4 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp 36, by positivity, fun η hη => ?_⟩
  obtain ⟨R, -, htail⟩ := Geometry.Metric.exists_uniform_tail_gaussian_metric.{u} (ENNReal.ofReal η)
    (ENNReal.ofReal_pos.mpr hη)
  obtain ⟨σ, hσ, hσ1, hcore⟩ :=
    EventData.ObservedHistory.exists_lintegral_image_historyMinDomain_core_le.{u} R
  refine ⟨σ, hσ, hσ1, fun H t p r hball => ?_⟩
  obtain ⟨T', hT', G, hG, hagree⟩ := H.exists_extendHorizon_gt
  have hball' := H.isParabolicallyRmControlledBall_extendHorizon hT'.le G hG hagree t p r hball
  have hr : 0 < r := hball.1
  have hv : 0 < σ * r := mul_pos hσ hr
  have htmem : (t : ℝ) ∈ H.toHistory.stageDomain (H.toHistory.activeStage t) :=
    H.toHistory.activeStage_mem t
  have hmet := H.stageMetric_extendHorizon hT'.le G hG hagree _ htmem
  have hVeq : H.reducedVolume (H.toHistory.activeStage t) p t (σ * r) =
      (H.extendHorizon T' hT'.le G hG).reducedVolume (H.toHistory.activeStage t) p t (σ * r) :=
    (H.reducedVolume_extendHorizon hT'.le G hG hagree _ p t.2.2).symm
  rw [hVeq, ← hmet]
  obtain ⟨b, hb⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_reducedVolume_eq_lintegral_image_historyMinDomain_of_mem_Ico
      (H.extendHorizon T' hT'.le G hG)
  obtain ⟨b', -, hfl⟩ := (H.extendHorizon T' hT'.le G hG).exists_stageMetric_scalar_lower_bound
  set H' := H.extendHorizon T' hT'.le G hG with hH'
  set k := H.toHistory.activeStage t with hk
  set B₀ := max b b' with hB₀
  have hfloor : ∀ j, ∀ τ ∈ H'.toHistory.stageDomain j, ∀ x : (H'.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H'.toHistory.stageMetric j τ) x := fun j τ hτ x =>
    (neg_le_neg (le_max_right _ _)).trans (hfl j τ hτ x)
  have hTIco : (t : ℝ) ∈ Ico (H'.toHistory.time k) (H'.toHistory.stageEndTime k) :=
    ⟨H.toHistory.activeStage_time_le t, H.lt_stageEndTime_extendHorizon hT' G hG t⟩
  have htk' : (t : ℝ) ∈ H'.toHistory.stageDomain k :=
    H'.toHistory.activeStage_mem ⟨t.1, t.2.1, t.2.2.trans hT'.le⟩
  have hvt : (σ * r) ^ 2 ≤ t :=
    (pow_le_pow_left₀ hv.le (mul_le_of_le_one_left hr.le hσ1) 2).trans
      hball.radius_sq_le_time
  have hlow : (t : ℝ) - (σ * r) ^ 2 ∈ H'.toHistory.stageDomain
      (H'.toHistory.activeStage (projIcc 0 H'.horizon H'.horizon_nonneg (t - (σ * r) ^ 2))) := by
    have h := H'.toHistory.activeStage_mem
      (projIcc 0 H'.horizon H'.horizon_nonneg (t - (σ * r) ^ 2))
    have hv' : ((projIcc 0 H'.horizon H'.horizon_nonneg (t - (σ * r) ^ 2) : ℝ)) =
        t - (σ * r) ^ 2 := by
      rw [projIcc_of_mem _ ⟨by linarith, by
        have h1 : H'.horizon = T' := rfl
        have h2 := t.2.2
        nlinarith [sq_nonneg (σ * r), hT'.le]⟩]
    rwa [hv'] at h
  have ht0 : (t : ℝ) - (0 : ℝ) ^ 2 ∈ H'.toHistory.stageDomain k := by simpa using htk'
  have hle := EventData.ObservedHistory.first_le_of_mem_stageDomain le_rfl hv.le hlow ht0
  rw [hb B₀ (le_max_left _ _) k p t (σ * r) hle hv hTIco]
  set K := H'.toHistory.historyMinDomain hle t B₀ (σ * r) p with hK
  set g := H'.toHistory.stageMetric k t with hg
  have hsplit : H'.toHistory.historyLExp hle t (σ * r) p '' (Subtype.val ⁻¹' K) ⊆
      H'.toHistory.historyLExp hle t (σ * r) p '' (Subtype.val ⁻¹'
          (K ∩ {Z | Real.sqrt (g.inner p Z Z) ≤ R})) ∪
        H'.toHistory.historyLExp hle t (σ * r) p '' (Subtype.val ⁻¹'
          (K ∩ {Z | R < Real.sqrt (g.inner p Z Z)})) := by
    rintro _ ⟨Z, hZ, rfl⟩
    rcases le_or_gt (Real.sqrt (g.inner p Z.1 Z.1)) R with h | h
    · exact Or.inl ⟨Z, ⟨hZ, h⟩, rfl⟩
    · exact Or.inr ⟨Z, ⟨hZ, h⟩, rfl⟩
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · exact hcore H'.toHistory ⟨t.1, t.2.1, t.2.2.trans hT'.le⟩ p r B₀ hball'
      (H.lt_stageEndTime_extendHorizon hT' G hG t) hfloor hle
  · refine (EventData.ObservedHistory.lintegral_image_historyMinDomain_tail_le hfloor hTIco hv R).trans ?_
    exact htail g p

end DifferentialGeometry.RicciFlow.Surgery.ReducedVolume

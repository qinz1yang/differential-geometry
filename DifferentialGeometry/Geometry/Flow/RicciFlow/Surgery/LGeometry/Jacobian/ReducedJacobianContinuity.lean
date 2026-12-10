module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Splitting
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.AlongGeodesic
public import DifferentialGeometry.Analysis.Integration.Measure.ParamDensityCongruence
public import DifferentialGeometry.Geometry.Metric.InnerProductCongruence
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Exponential.Regularity
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ClosedIntervalExtension
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.Basic
import all DifferentialGeometry.Topology.MetricSpace.IntervalSubordinatePartition
import all DifferentialGeometry.Geometry.Comparison.Variation.Curve.SmoothExtension
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.HistoryExponential

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis)

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory.LWindowChain (exists_contMDiff_eqOn)

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w B₀ : ℝ} {p : (H.stage last).Carrier}

theorem time_lt_stageEndTime_or_eq_last (j : Fin (H.eventCount + 1)) :
    H.time j < H.stageEndTime j ∨ j = Fin.last H.eventCount := by
  cases j using Fin.lastCases with
  | last => exact Or.inr rfl
  | cast i =>
    left
    rw [stageEndTime_castSucc]
    exact H.time_strictMono i.castSucc_lt_succ

theorem historyReducedJacobianAlong_eq_split
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p)
    {lo hi : Fin (H.eventCount + 1)} (hlo : first ≤ lo) (hhi : hi ≤ last)
    (W : H.LWindow lo hi T) (γ : ℝ → W.X) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ γ)
    {v₀ v' : ℝ} (hv₀ : 0 < v₀) (hlt : v₀ < v') (hv₀W : v₀ ∈ Ioo W.a W.b)
    (hv'W : v' ∈ Ioo W.a W.b) (hv'w : v' ≤ w)
    (hrepcl : ∀ j : H.StageInterval lo hi, ∀ r ∈ Icc v₀ v',
      T - r ^ 2 ∈ Icc (H.time j.val) (H.stageEndTime j.val) →
      H.historyLCurve hle T w p Z₀ ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r =
        W.f j (γ r))
    {κ₀ κ' : Fin (H.eventCount + 1)} (hκ₀l : κ₀ ≤ last) (hfκ' : first ≤ κ') (hκ'l : κ' ≤ last)
    (hκ₀ : T - v₀ ^ 2 ∈ H.stageDomain κ₀) (hκ' : T - v' ^ 2 ∈ H.stageDomain κ')
    (Zv₀ : H.historyLExpDomain hκ₀l T v₀ p) (hZv₀ : Zv₀.1 = Z₀.1) :
    H.historyReducedJacobianAlong Z₀ v' =
      H.historyLJacobianDensity hle T w p Z₀ ⟨κ', hfκ', hκ'l⟩ v' / H.historyLSourceDensity T p *
        Real.exp (-(H.historyLAction hκ₀l T v₀ p Zv₀ + lRegularizedAction W.S T γ v₀ v') /
          (2 * v') - (3 / 2 : ℝ) * Real.log (v' ^ 2) - (3 / 2 : ℝ) * Real.log (4 * Real.pi)) := by
  have hv' : 0 < v' := hv₀.trans hlt
  have hmem' := mem_historyLExpDomain_of_le hfκ' hκ'l hv' hv'w hκ' Z₀.2
  rw [historyReducedJacobianAlong_eq Z₀ hv' hv'w hκ'l hκ' ⟨Z₀.1, hmem'⟩ rfl]
  unfold historyReducedJacobian
  rw [historyLJacobianDensity_domain hw Z₀ hZo hfκ' hκ'l hv' hv'w hκ' ⟨Z₀.1, hmem'⟩ rfl,
    historyLAction_split_of_eqOn hfloor hw Z₀ hZmin hlo hhi W γ hγ hv₀ hlt hv₀W hv'W hv'w hrepcl
      hκ₀l hκ'l hκ₀ hκ' Zv₀ ⟨Z₀.1, hmem'⟩ hZv₀ rfl]

theorem exists_tendsto_seam_historyReducedJacobianAlong
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    (hwk : T - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first)) {v : ℝ} (hv : 0 < v)
    (hvw : v < w) (hvS : T - v ^ 2 ∈ range H.time) :
    ∃ L, Tendsto (H.historyReducedJacobianAlong Z₀) (𝓝[<] v) (𝓝 L) ∧
      Tendsto (H.historyReducedJacobianAlong Z₀) (𝓝[>] v) (𝓝 L) := by
  classical
  have hZo := historyMinDomain_subset_historyLExpOpenDomain hw hwk hfloor hZmin
  have hT := stageDomain_last_of_historyLExpDomain Z₀
  obtain ⟨j, hj⟩ := hvS
  have hvw2 : v ^ 2 < w ^ 2 := pow_lt_pow_left₀ hvw hv.le two_ne_zero
  have hfirst := H.time_le_of_mem_stageDomain (H.mem_stageDomain_of_mem_Ioo hwk)
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [H.time_zero] at hj
    linarith [H.time_nonneg first]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj0
  have hlt : first < i.succ := by
    by_contra h
    have := H.time_strictMono.monotone (not_lt.1 h)
    linarith
  have hlo : first ≤ i.castSucc := Fin.le_castSucc_iff.2 hlt
  have hhi : i.succ ≤ last := by
    by_contra h
    have h1 := H.stageEndTime_le_time_of_lt (not_le.1 h)
    have h2 := H.le_stageEndTime_of_mem_stageDomain hT
    have : 0 < v ^ 2 := pow_pos hv 2
    linarith
  have hsv : Real.sqrt (T - H.time i.succ) = v := by
    rw [hj, sub_sub_cancel, Real.sqrt_sq hv.le]
  obtain ⟨V, hV, hZ₀V, -, hVdom, W, K, hK, hwK, hKW, β, hβ, hgeo, hrep⟩ :=
    exists_contMDiffOn_seam_window_family_historyLCurve hw hZo i hlo hhi
      (by rw [hsv]; exact ⟨hv, hvw⟩)
  have hlims := tendsto_historyLJacobianDensity_seam (hlo := hlo) (hhi := hhi) (Z₀ := Z₀) hV hZ₀V
    hVdom hK hKW hβ hgeo hrep hwK
  rw [hsv] at hwK hlims
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK v hwK
  set δ := min ε (min v (w - v)) with hδ
  have hδ0 : 0 < δ := lt_min hε (lt_min hv (by linarith))
  have hδε : δ ≤ ε := min_le_left _ _
  have hδv : δ ≤ v := (min_le_right _ _).trans (min_le_left _ _)
  have hδw : δ ≤ w - v := (min_le_right _ _).trans (min_le_right _ _)
  have hK' : Ioo (v - 3 * δ / 4) (v + 3 * δ / 4) ⊆ K := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have hβZ : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun s => β (Z₀.1, s)) K :=
    hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun s hs => ⟨hZ₀V, hs⟩
  have hβc : ∀ r ∈ K, ContinuousAt (fun s => β (Z₀.1, s)) r := fun r hr =>
    (hβZ r hr).continuousWithinAt.continuousAt (hK.mem_nhds hr)
  obtain ⟨γ, hγ, hγeq⟩ := LWindowChain.exists_contMDiff_eqOn (a := v - δ / 2) (b := v + δ / 2)
    (by linarith) (show 0 < δ / 4 by positivity) (hβZ.mono (fun r hr => hK' ⟨by linarith [hr.1],
      by linarith [hr.2]⟩))
  set v₀ := v - δ / 2 with hv₀def
  have hv₀ : 0 < v₀ := by linarith
  have hv₀w : v₀ ≤ w := by linarith
  have hmem₀ := mem_historyLExpDomain_historyStage Z₀ hv₀ hv₀w
  have hκ₀ := mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv₀ hv₀w)
  have hinK : ∀ r ∈ Icc v₀ (v + δ / 2), r ∈ K ∧ γ r = β (Z₀.1, r) := fun r hr =>
    ⟨hK' ⟨by linarith [hr.1], by linarith [hr.2]⟩, hγeq ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have hsplit : ∀ v' ∈ Ioo v₀ (v + δ / 2), ∀ {κ' : Fin (H.eventCount + 1)} (hfκ' : first ≤ κ')
      (hκ'l : κ' ≤ last), T - v' ^ 2 ∈ H.stageDomain κ' →
      H.historyReducedJacobianAlong Z₀ v' =
        H.historyLJacobianDensity hle T w p Z₀ ⟨κ', hfκ', hκ'l⟩ v' / H.historyLSourceDensity T p *
          Real.exp (-(H.historyLAction (historyStage_le_last Z₀ hv₀ hv₀w) T v₀ p ⟨Z₀.1, hmem₀⟩ +
            lRegularizedAction W.S T γ v₀ v') / (2 * v') - (3 / 2 : ℝ) * Real.log (v' ^ 2) -
            (3 / 2 : ℝ) * Real.log (4 * Real.pi)) := by
    intro v' hv' κ' hfκ' hκ'l hκ'
    have hv'w : v' ≤ w := by linarith [hv'.2, hδw]
    refine historyReducedJacobianAlong_eq_split hfloor hw Z₀ hZmin hZo hlo hhi W γ hγ hv₀ hv'.1
      (hKW (hinK v₀ ⟨le_rfl, by linarith⟩).1) (hKW (hinK v' ⟨hv'.1.le, hv'.2.le⟩).1) hv'w
      (fun j r hr ht => ?_) (historyStage_le_last Z₀ hv₀ hv₀w) hfκ' hκ'l hκ₀ hκ' ⟨Z₀.1, hmem₀⟩ rfl
    have hr' := hinK r ⟨hr.1, hr.2.trans hv'.2.le⟩
    rw [hr'.2]
    have hrW := hKW hr'.1
    exact historyLCurve_eq_of_family Z₀ hlo hhi W hK hβc (hrep Z₀.1 hZ₀V) j hr'.1 hrW
      (by linarith [hr.2, hv'.2, hδw]) (mem_regularizedStage_Icc W.nonneg ⟨hrW.1.le, hrW.2.le⟩ ht)
  have hU : IsOpen {s : ℝ | T - s ^ 2 ∈ W.D.regular} := W.D.regular_isOpen.preimage (by fun_prop)
  have hLcont : ContinuousOn (lRegularizedLagrangian W.S T γ)
      {s : ℝ | T - s ^ 2 ∈ W.D.regular} := by
    have hc := lRegularizedLagrangian_continuousOn_carrier W.S W.solution γ (hγ.of_le (by decide))
    have hh := hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s (hs : s ∈ {s : ℝ | T - s ^ 2 ∈ W.D.regular}) =>
        (W.D.regular_subset hs : (T, s).1 - (T, s).2 ^ 2 ∈ W.D.carrier))
    exact hh
  have hreg : ∀ r ∈ Icc v₀ (v + δ / 2), r ∈ {s : ℝ | T - s ^ 2 ∈ W.D.regular} := fun r hr =>
    W.regular r ⟨(hKW (hinK r hr).1).1.le, (hKW (hinK r hr).1).2.le⟩
  have hvreg : v ∈ {s : ℝ | T - s ^ 2 ∈ W.D.regular} := hreg v ⟨by linarith, by linarith⟩
  have hIc : ContinuousAt (fun v' => lRegularizedAction W.S T γ v₀ v') v :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hLcont.mono fun r hr => by exact hreg r ⟨hr.1, hr.2.trans (by linarith)⟩).intervalIntegrable_of_Icc
        (by linarith))
      (hLcont.stronglyMeasurableAtFilter hU v hvreg)
      (hLcont.continuousAt (hU.mem_nhds hvreg))).continuousAt
  have hgc : ContinuousAt (fun v' => Real.exp (-(H.historyLAction (historyStage_le_last Z₀ hv₀ hv₀w)
      T v₀ p ⟨Z₀.1, hmem₀⟩ + lRegularizedAction W.S T γ v₀ v') / (2 * v') -
      (3 / 2 : ℝ) * Real.log (v' ^ 2) - (3 / 2 : ℝ) * Real.log (4 * Real.pi))) v := by
    refine Real.continuous_exp.continuousAt.comp ?_
    refine ((((continuousAt_const.add hIc).neg).div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero two_ne_zero hv.ne')).sub (continuousAt_const.mul ?_)).sub continuousAt_const
    exact ((continuous_pow 2).continuousAt).log (pow_ne_zero 2 hv.ne')
  refine ⟨_, ((hlims.1.div_const (H.historyLSourceDensity T p)).mul
    (hgc.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_, ((hlims.2.div_const
      (H.historyLSourceDensity T p)).mul (hgc.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_⟩
  · have hcont : Continuous fun s : ℝ => T - s ^ 2 := by fun_prop
    have hlt' : T - v ^ 2 < H.stageEndTime i.succ := by
      rcases time_lt_stageEndTime_or_eq_last (H := H) i.succ with h | h
      · rw [← hj]; exact h
      · rw [h, stageEndTime_last]
        have := (H.le_stageEndTime_of_mem_stageDomain hT).trans (H.stageEndTime_le_horizon last)
        have : 0 < v ^ 2 := pow_pos hv 2
        linarith
    filter_upwards [Ioo_mem_nhdsLT (show v₀ < v by linarith), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hcont.continuousAt.eventually_lt continuousAt_const hlt')]
      with v' hv' hv'v hv'e
    refine (hsplit v' ⟨hv'.1, hv'.2.trans (by linarith)⟩ (hlo.trans i.castSucc_lt_succ.le) hhi
      (H.mem_stageDomain_of_mem_Ioo ⟨?_, hv'e⟩)).symm
    rw [hj]
    have : v' ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv'v (by linarith [hv'.1]) two_ne_zero
    linarith
  · have hcont : Continuous fun s : ℝ => T - s ^ 2 := by fun_prop
    have hlt' : H.time i.castSucc < T - v ^ 2 := by
      rw [← hj]
      exact H.time_strictMono i.castSucc_lt_succ
    filter_upwards [Ioo_mem_nhdsGT (show v < v + δ / 2 by linarith), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt hcont.continuousAt hlt')]
      with v' hv' hv'v hv'e
    refine (hsplit v' ⟨by linarith [hv'.1], hv'.2⟩ hlo (i.castSucc_lt_succ.le.trans hhi)
      (H.mem_stageDomain_of_mem_Ioo ⟨hv'e, ?_⟩)).symm
    rw [stageEndTime_castSucc, hj]
    have : v ^ 2 < v' ^ 2 := pow_lt_pow_left₀ hv'v hv.le two_ne_zero
    linarith

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Matrix
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis)

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (mem_regularizedStage_Ioo eq_of_mem_Ioo_of_mem_Icc IsHistoryLGeodesicPrefix HasPrefixFamily hasPrefixFamily_end)
open DifferentialGeometry.RicciFlow.EventData.ObservedHistory.LWindowChain (exists_contMDiff_eqOn)

universe u

variable {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {T w : ℝ} {p : (H.stage last).Carrier}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem exists_end_family (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZo : Z₀.1 ∈ H.historyLExpOpenDomain hle T w p) :
    ∃ (lo hi : Fin (H.eventCount + 1)) (_ : first ≤ lo) (_ : hi ≤ last)
      (Wv : H.LWindow lo hi T) (hk : lo ≤ first ∧ first ≤ hi) (η : ℝ) (V : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
      (β : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ → Wv.X), 0 < η ∧ IsOpen V ∧ Z₀.1 ∈ V ∧
      Ioo (w - η) (w + η) ⊆ Ioo Wv.a Wv.b ∧
      (∀ r ∈ Ioo (w - η) (w + η), T - r ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first)) ∧
      ContMDiffOn (𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).prod 𝓘(ℝ, ℝ)) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ β (V ×ˢ Ioo (w - η) (w + η)) ∧
      (∀ Z ∈ V, IsLRegularizedGeodesicOn Wv.S Wv.D T (fun s => β (Z, s)) (Ioo (w - η) (w + η))) ∧
      ∃ hVdom : (∀ Z ∈ V, (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T w p),
        ∀ Z (hZ : Z ∈ V), ∀ r ∈ Ioc (w - η) w,
          H.historyLCurve hle T w p ⟨Z, hVdom Z hZ⟩ ⟨first, le_rfl, hle⟩ r =
            Wv.f ⟨first, hk⟩ (β (Z, r)) := by
  obtain ⟨α₀, hα₀, hinit, W, hvW, γ, hγ, hγα⟩ := hZo
  obtain ⟨V, hV, hZ₀V, A, hA, lo, hi, hlo, hhi, Wv, γv, -, -, -, k, hk, η, hη, hηW, hηk, β, hβ,
    hgeo, -, hAβ⟩ := hasPrefixFamily_end hw hα₀ hinit W hvW γ hγ hγα
  have hvk := hηk w ⟨by linarith, by linarith⟩
  have hfk : first = k := eq_of_mem_Ioo_of_mem_Icc hvk
    ⟨H.time_le_of_mem_stageDomain hα₀.1, H.le_stageEndTime_of_mem_stageDomain hα₀.1⟩
  subst hfk
  have hβv : ∀ Z ∈ V, ContinuousAt (fun r => β (Z, r)) w := fun Z hZ =>
    (((hβ (Z, w) ⟨hZ, by constructor <;> linarith⟩).contMDiffAt
      ((hV.prod isOpen_Ioo).mem_nhds ⟨hZ, by constructor <;> linarith⟩)).comp w
      (contMDiffAt_const.prodMk contMDiffAt_id)).continuousAt
  have hmem : ∀ Z ∈ V, H.IsHistoryLGeodesicOn hle T w (A Z) ∧
      H.HasHistoryLInitialVector T (A Z) p Z := by
    intro Z hZ
    obtain ⟨hcross, hwin, lo₀, hlo₀, W₀, x, Zx, ha₀, -, hx, hZx, hdom, hbase⟩ := hA Z hZ
    refine ⟨⟨hα₀.1, fun i hf hl => hcross i hf hl ?_, hwin, ?_⟩,
      ⟨lo₀, hlo₀, W₀, x, Zx, ha₀, hx, hZx, hdom, hbase⟩⟩
    · have h1 : H.stageEndTime first ≤ H.time i.succ := by
        rw [← stageEndTime_castSucc]
        exact H.stageEndTime_mono hf
      exact (Real.sqrt_lt' hw).2 (by linarith [hvk.2])
    · have hg : ContinuousAt (fun r => Wv.f ⟨first, hk⟩ (β (Z, r))) w :=
        (Wv.localDiffeomorph _).contMDiff.continuous.continuousAt.comp (hβv Z hZ)
      refine hg.continuousWithinAt.congr_of_eventuallyEq ?_ (hAβ Z hZ w ⟨by linarith, le_rfl⟩)
      filter_upwards [Ioo_mem_nhdsLT (show w - η < w by linarith)] with r hr
      exact hAβ Z hZ r ⟨hr.1, hr.2.le⟩
  have hVdom : ∀ Z ∈ V, (Z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p) ∈ H.historyLExpDomain hle T w p :=
    fun Z hZ => ⟨A Z, hmem Z hZ⟩
  refine ⟨lo, hi, hlo, hhi, Wv, hk, η, V, β, hη, hV, hZ₀V, hηW, hηk, hβ, hgeo, hVdom,
    fun Z hZ r hr => ?_⟩
  have hrk := hηk r ⟨hr.1, by linarith [hr.2]⟩
  have hr0 : 0 ≤ r := by
    have := hηW ⟨hr.1, by linarith [hr.2]⟩
    exact Wv.nonneg.trans this.1.le
  rw [eqOn_historyLCurve hw ⟨Z, hVdom Z hZ⟩ (hmem Z hZ).1 (hmem Z hZ).2 ⟨first, le_rfl, hle⟩
    (mem_regularizedStage_Icc le_rfl ⟨hr0, hr.2⟩ ⟨hrk.1.le, hrk.2.le⟩)]
  exact hAβ Z hZ r hr

theorem paramDensity_eq_lJacobianDensity_sq {X : Type*} [TopologicalSpace X]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X]
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := X)) (T : ℝ)
    (β : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace × ℝ → X) (z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) {s : ℝ} (hs : 0 ≤ s) :
    DifferentialGeometry.Analysis.Integration.Measure.Parametric.paramDensity (S.metric (T - s ^ 2))
        (fun Z => β (Z, s)) z =
      lJacobianDensity S T (fun q => β (z, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) z
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) (s ^ 2) := by
  have hsq : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs
  have hpt : β (z, Real.sqrt (s ^ 2)) = β (z, s) := by rw [hsq]
  have hFd : ∀ i, (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt (s ^ 2))) z
      (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i) : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) =
      mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, s)) z (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i) := by
    intro i
    rw [hsq]
  unfold lJacobianDensity DifferentialGeometry.Analysis.Integration.Measure.Parametric.paramDensity
  congr 2
  ext i j
  exact (DifferentialGeometry.inner_eq_of_eq_point_and_coe_eq _ hpt _ _ _ _ (hFd i) (hFd j)).symm

theorem continuousWithinAt_historyReducedJacobianAlong {B₀ : ℝ}
    (hfloor : ∀ j, ∀ t ∈ H.stageDomain j, ∀ x : (H.stage j).Carrier,
      -B₀ ≤ metricScalarAt (H.stageMetric j t) x)
    (hw : 0 < w) (Z₀ : H.historyLExpDomain hle T w p)
    (hZmin : Z₀.1 ∈ H.historyMinDomain hle T B₀ w p)
    (hwk : T - w ^ 2 ∈ Ioo (H.time first) (H.stageEndTime first)) :
    ContinuousWithinAt (H.historyReducedJacobianAlong Z₀) (Iic w) w := by
  classical
  have hZo := historyMinDomain_subset_historyLExpOpenDomain hw hwk hfloor hZmin
  obtain ⟨lo, hi, hlo, hhi, Wv, hk, η, V, β, hη, hV, hZ₀V, hηW, hηk, hβ, hgeo, hVdom, hrep⟩ :=
    exists_end_family hw Z₀ hZo
  have hstage : ∀ r ∈ Ioo (w - η) (w + η), ∀ j : Fin (H.eventCount + 1),
      T - r ^ 2 ∈ Icc (H.time j) (H.stageEndTime j) → j = first := fun r hr j hj =>
    eq_of_mem_Ioo_of_mem_Icc (hηk r hr) hj
  set K₁ := Ioo (w - η) w with hK₁
  have hK₁W : K₁ ⊆ Ioo Wv.a Wv.b := fun r hr => hηW ⟨hr.1, by linarith [hr.2]⟩
  have hβ₁ := hβ.mono (prod_mono subset_rfl (show K₁ ⊆ Ioo (w - η) (w + η) from
    fun r hr => ⟨hr.1, by linarith [hr.2]⟩))
  have hrep₁ : ∀ Z (hZ : Z ∈ V) (j : H.StageInterval lo hi),
      ∀ r ∈ K₁ ∩ Ioo (H.regularizedStageStart T Wv.a j.val) (H.regularizedStageEnd T Wv.b j.val),
        H.historyLCurve hle T w p ⟨Z, hVdom Z hZ⟩
          ⟨j.val, hlo.trans j.property.1, j.property.2.trans hhi⟩ r = Wv.f j (β (Z, r)) := by
    intro Z hZ j r hr
    obtain ⟨jv, hj1, hj2⟩ := j
    have ht := H.mapsTo_regularizedStage_Ioo T Wv.a Wv.b jv hr.2
    obtain rfl : jv = first := hstage r ⟨hr.1.1, by linarith [hr.1.2]⟩ jv
      ⟨H.time_le_of_mem_stageDomain ht, H.le_stageEndTime_of_mem_stageDomain ht⟩
    exact hrep Z hZ r ⟨hr.1.1, hr.1.2.le⟩
  have hwI : w ∈ Ioo (w - η) (w + η) := ⟨by linarith, by linarith⟩
  have hpiece : ∀ r ∈ Ioo (w - η) (w + η),
      r ∈ Ioo (H.regularizedStageStart T Wv.a first) (H.regularizedStageEnd T Wv.b first) :=
    fun r hr => mem_regularizedStage_Ioo Wv.nonneg (hηW hr) (hηk r hr)
  have hLc := continuousAt_lJacobianDensity_sq (Z₀ := Z₀) hV hZ₀V isOpen_Ioo hηW hβ hgeo hwI
  have hHd1 : ∀ r ∈ K₁, H.historyLJacobianDensity hle T w p Z₀ ⟨first, le_rfl, hle⟩ r =
      lJacobianDensity Wv.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) (r ^ 2) := fun r hr =>
    historyLJacobianDensity_eq_lJacobianDensity_sq (hlo := hlo) (hhi := hhi) (Z₀ := Z₀) hV hZ₀V
      hVdom isOpen_Ioo hK₁W hβ₁ hrep₁ ⟨first, hk⟩ ⟨hr, hpiece r ⟨hr.1, by linarith [hr.2]⟩⟩
  have hHdw : H.historyLJacobianDensity hle T w p Z₀ ⟨first, le_rfl, hle⟩ w =
      lJacobianDensity Wv.S T (fun q => β (Z₀.1, Real.sqrt q))
        (fun i q => mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, Real.sqrt q)) Z₀.1
          (chartModelBasis DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace i)) (w ^ 2) := by
    have hf : (Wv.f ⟨first, hk⟩ ∘ fun Z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => β (Z, w))
        =ᶠ[nhds (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) Z₀.1]
        H.historyLCurveMap hle T w p Z₀ ⟨first, le_rfl, hle⟩ w := by
      filter_upwards [hV.mem_nhds hZ₀V] with Z hZ
      rw [Function.comp_apply, historyLCurveMap_of_mem _ _ (hVdom Z hZ)]
      exact (hrep Z hZ w ⟨by linarith, le_rfl⟩).symm
    have h1 := paramDensity_eq_historyLJacobianDensity_of_eventuallyEq (Z₀ := Z₀)
      ⟨first, le_rfl, hle⟩ w hf
    have hΨ : MDifferentiableAt 𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun Z => β (Z, w))
        (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from Z₀.1) :=
      (((hβ ((show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from Z₀.1), w) ⟨hZ₀V, hwI⟩).contMDiffAt
        ((hV.prod isOpen_Ioo).mem_nhds ⟨hZ₀V, hwI⟩)).comp (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from Z₀.1)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have h2 := DifferentialGeometry.Analysis.Integration.Measure.paramDensity_comp_of_inner_eq
      (Wv.S.metric (T - w ^ 2)) (H.stageMetric first (T - w ^ 2))
      (f := Wv.f ⟨first, hk⟩) (Ψ := fun Z => β (Z, w)) (w := Z₀.1)
      (((Wv.localDiffeomorph _) _).mdifferentiableAt (by simp)) hΨ (fun a b => by
        rw [Wv.metric ⟨first, hk⟩ w (hpiece w hwI), localPullMetric_inner])
    exact h1.symm.trans (h2.trans (paramDensity_eq_lJacobianDensity_sq Wv.S T β Z₀.1 hw.le))
  have hHdc : ContinuousWithinAt (fun r => H.historyLJacobianDensity hle T w p Z₀
      ⟨first, le_rfl, hle⟩ r) (Iic w) w := by
    refine hLc.continuousWithinAt.congr_of_eventuallyEq ?_ hHdw
    filter_upwards [Ioc_mem_nhdsLE (show w - η < w by linarith)] with r hr
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h]; exact hHdw
    · exact hHd1 r ⟨hr.1, h⟩
  set v₀ := w - η / 2 with hv₀def
  have hv₀I : v₀ ∈ Ioo (w - η) (w + η) := ⟨by linarith, by linarith⟩
  have hv₀ : 0 < v₀ := Wv.nonneg.trans_lt (hηW hv₀I).1
  have hv₀w : v₀ ≤ w := by linarith
  have hβZ : ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun s => β (Z₀.1, s)) (Ioo (w - η) (w + η)) :=
    hβ.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun s hs => ⟨hZ₀V, hs⟩
  obtain ⟨γ, hγ, hγeq⟩ := LWindowChain.exists_contMDiff_eqOn (a := v₀) (b := w) (by linarith)
    (show 0 < η / 4 by positivity) (hβZ.mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩))
  have hmem₀ := mem_historyLExpDomain_historyStage Z₀ hv₀ hv₀w
  have hκ₀ := mem_stageDomain_historyStage (mem_Icc_of_historyLExpDomain Z₀ hv₀ hv₀w)
  have hsplit : ∀ v' ∈ Ioc v₀ w, H.historyReducedJacobianAlong Z₀ v' =
      H.historyLJacobianDensity hle T w p Z₀ ⟨first, le_rfl, hle⟩ v' / H.historyLSourceDensity T p *
        Real.exp (-(H.historyLAction (historyStage_le_last Z₀ hv₀ hv₀w) T v₀ p ⟨Z₀.1, hmem₀⟩ +
          lRegularizedAction Wv.S T γ v₀ v') / (2 * v') - (3 / 2 : ℝ) * Real.log (v' ^ 2) -
          (3 / 2 : ℝ) * Real.log (4 * Real.pi)) := by
    intro v' hv'
    have hv'I : v' ∈ Ioo (w - η) (w + η) := ⟨by linarith [hv'.1], by linarith [hv'.2]⟩
    refine historyReducedJacobianAlong_eq_split hfloor hw Z₀ hZmin hZo hlo hhi Wv γ hγ hv₀ hv'.1
      (hηW hv₀I) (hηW hv'I) hv'.2 (fun j r hr ht => ?_) (historyStage_le_last Z₀ hv₀ hv₀w) le_rfl
      hle hκ₀ (H.mem_stageDomain_of_mem_Ioo (hηk v' hv'I)) ⟨Z₀.1, hmem₀⟩ rfl
    obtain ⟨jv, hj1, hj2⟩ := j
    obtain rfl : jv = first := hstage r ⟨by linarith [hr.1], by linarith [hr.2, hv'.2]⟩ jv ht
    rw [hγeq ⟨by linarith [hr.1], by linarith [hr.2, hv'.2]⟩]
    exact hrep Z₀.1 hZ₀V r ⟨by linarith [hr.1], hr.2.trans hv'.2⟩
  have hU : IsOpen {s : ℝ | T - s ^ 2 ∈ Wv.D.regular} := Wv.D.regular_isOpen.preimage (by fun_prop)
  have hLcont : ContinuousOn (lRegularizedLagrangian Wv.S T γ)
      {s : ℝ | T - s ^ 2 ∈ Wv.D.regular} := by
    have hc := lRegularizedLagrangian_continuousOn_carrier Wv.S Wv.solution γ (hγ.of_le (by decide))
    have hh := hc.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s (hs : s ∈ {s : ℝ | T - s ^ 2 ∈ Wv.D.regular}) =>
        (Wv.D.regular_subset hs : (T, s).1 - (T, s).2 ^ 2 ∈ Wv.D.carrier))
    exact hh
  have hreg : ∀ r ∈ Ioo (w - η) (w + η), r ∈ {s : ℝ | T - s ^ 2 ∈ Wv.D.regular} := fun r hr =>
    Wv.regular r ⟨(hηW hr).1.le, (hηW hr).2.le⟩
  have hIc : ContinuousAt (fun v' => lRegularizedAction Wv.S T γ v₀ v') w :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hLcont.mono fun r hr =>
        hreg r ⟨by linarith [hr.1], by linarith [hr.2]⟩).intervalIntegrable_of_Icc
        (by linarith))
      (hLcont.stronglyMeasurableAtFilter hU w (hreg w hwI))
      (hLcont.continuousAt (hU.mem_nhds (hreg w hwI)))).continuousAt
  have hgc : ContinuousAt (fun v' => Real.exp (-(H.historyLAction (historyStage_le_last Z₀ hv₀ hv₀w)
      T v₀ p ⟨Z₀.1, hmem₀⟩ + lRegularizedAction Wv.S T γ v₀ v') / (2 * v') -
      (3 / 2 : ℝ) * Real.log (v' ^ 2) - (3 / 2 : ℝ) * Real.log (4 * Real.pi))) w := by
    refine Real.continuous_exp.continuousAt.comp ?_
    refine ((((continuousAt_const.add hIc).neg).div (continuousAt_const.mul continuousAt_id)
      (mul_ne_zero two_ne_zero hw.ne')).sub (continuousAt_const.mul ?_)).sub continuousAt_const
    exact ((continuous_pow 2).continuousAt).log (pow_ne_zero 2 hw.ne')
  refine ((hHdc.div_const (H.historyLSourceDensity T p)).mul
    hgc.continuousWithinAt).congr_of_eventuallyEq
    ?_ (hsplit w ⟨by linarith, le_rfl⟩)
  filter_upwards [Ioc_mem_nhdsLE (show v₀ < w by linarith)] with v' hv'
  exact hsplit v' hv'

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

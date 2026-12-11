module

public import DifferentialGeometry.Analysis.ODE.Uniqueness
public import DifferentialGeometry.Geometry.Comparison.Variation.EndpointParallel
public import DifferentialGeometry.Geometry.Comparison.Variation.ExponentialEndpoint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.Family

public section

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedGeodesic_smooth_tail
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) {alpha : ℝ → M} {b : ℝ} (hb : 0 < b)
    (halpha : IsLRegularizedGeodesicOn S D T alpha (Ioc 0 b)) :
    ∃ c ∈ Ioo 0 b, ∃ U : Set ℝ, IsOpen U ∧ Icc c b ⊆ U ∧
      ∃ beta : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ beta U ∧
        IsLRegularizedGeodesicOn S D T beta U ∧ EqOn beta alpha (Icc c b) ∧
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta b = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b := by
  let A := DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b
  obtain ⟨epsilon, hepsilon, V, hV, hAV, family, hfamily, hcurves⟩ :=
    exists_lRegularizedGeodesicFamily S hS T b (alpha b) A (halpha b ⟨hb, le_rfl⟩).1
  let U := Ioo (b - epsilon) (b + epsilon)
  let beta : ℝ → M := fun r => family (A, r)
  have hbU : b ∈ U := ⟨by linarith, by linarith⟩
  have hbeta := hcurves A hAV
  change beta b = alpha b ∧ DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta b = A ∧
    IsLRegularizedGeodesicOn S D T beta U at hbeta
  have hbetaSmooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ beta U := by
    apply hfamily.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    intro r hr
    exact ⟨hAV, hr⟩
  let x := alpha b
  have hasrc : ∀ᶠ r in 𝓝 b, alpha r ∈ (chartAt H x).source :=
    (halpha b ⟨hb, le_rfl⟩).2.1.continuousAt.eventually
      ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
  have hbsrc : ∀ᶠ r in 𝓝 b, beta r ∈ (chartAt H x).source := by
    apply (hbeta.2.2 b hbU).2.1.continuousAt.eventually
    rw [hbeta.1]
    exact (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
  have hnb : ∀ᶠ r in 𝓝 b,
      r ∈ U ∧ 0 < r ∧ alpha r ∈ (chartAt H x).source ∧
        beta r ∈ (chartAt H x).source := by
    filter_upwards [isOpen_Ioo.mem_nhds hbU, Ioi_mem_nhds hb, hasrc, hbsrc]
      with r hrU hr0 hra hrb
    exact ⟨hrU, hr0, hra, hrb⟩
  obtain ⟨a, hab, ha⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds hnb)
  have ha0 : 0 < a := (ha ⟨le_rfl, hab.le⟩).2.1
  let za : ℝ → E × E := fun r =>
    (chartCurve (I := I) x alpha r,
      chartRepAtBase (I := I) x alpha (fun t => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha t) r)
  let zb : ℝ → E × E := fun r =>
    (chartCurve (I := I) x beta r,
      chartRepAtBase (I := I) x beta (fun t => DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) beta t) r)
  have hza : ∀ r ∈ Ioc a b, HasDerivAt za (lPhaseField S T x r (za r)) r := by
    intro r hr
    have hr' := ha (Ioc_subset_Icc_self hr)
    have h := halpha r ⟨hr'.2.1, hr.2⟩
    exact lRegularizedCurve_phase S T x alpha r h.2.1 hr'.2.2.1 h.2.2.1 h.2.2.2
  have hzb : ∀ r ∈ Ioc a b, HasDerivAt zb (lPhaseField S T x r (zb r)) r := by
    intro r hr
    have hr' := ha (Ioc_subset_Icc_self hr)
    have h := hbeta.2.2 r hr'.1
    exact lRegularizedCurve_phase S T x beta r h.2.1 hr'.2.2.2 h.2.2.1 h.2.2.2
  have hphase0 : za b = zb b := by
    dsimp only [za, zb, chartCurve, chartRepAtBase]
    rw [hbeta.1, hbeta.2.1]
  have htarget : (za b).1 ∈ interior (extChartAt I x).target := by
    apply mem_interior_iff_mem_nhds.mpr
    exact extChartAt_target_mem_nhds (I := I) x
  obtain ⟨c, hc, heq⟩ :=
    DifferentialGeometry.Analysis.ODE.exists_eqOn_Icc_of_hasDerivAt_of_contDiffAt hab
      ((lPhaseField_smoothAt S hS T x (halpha b ⟨hb, le_rfl⟩).1 htarget).of_le
        (by norm_num)) (fun r hr => hza r ⟨hr.1, hr.2.le⟩)
        (fun r hr => hzb r ⟨hr.1, hr.2.le⟩)
        (hza b ⟨hab, le_rfl⟩).continuousAt.continuousWithinAt
        (hzb b ⟨hab, le_rfl⟩).continuousAt.continuousWithinAt hphase0
  have hca : Icc c b ⊆ Icc a b := Icc_subset_Icc_left hc.1.le
  refine ⟨c, ⟨ha0.trans hc.1, hc.2⟩, U, isOpen_Ioo,
    (fun r hr => (ha (hca hr)).1), beta, hbetaSmooth, hbeta.2.2, ?_, hbeta.2.1⟩
  intro r hr
  apply (extChartAt I x).injOn
  · rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source]
    exact (ha (hca hr)).2.2.2
  · rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source]
    exact (ha (hca hr)).2.2.1
  · exact (congrArg Prod.fst (heq hr)).symm

end DifferentialGeometry.RicciFlow.Perelman

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter Set
open scoped ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_global_lRegularizedGeodesic_smooth_tail
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) {alpha : ℝ → M} {b : ℝ} (hb : 0 < b)
    (halpha : IsLRegularizedGeodesicOn S D T alpha (Ioc 0 b)) :
    ∃ c ∈ Ioo 0 b, ∃ gamma : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma ∧
        IsLRegularizedGeodesicOn S D T gamma (Icc c b) ∧ EqOn gamma alpha (Icc c b) ∧
        DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) gamma b = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨c, hc, U, hU, hsub, beta, hbeta, hgeo, heq, hvel⟩ :=
    exists_lRegularizedGeodesic_smooth_tail S hS T hb halpha
  obtain ⟨rho, lo, hi, hlo, hhi, hrho, hrhoId, _, hrange⟩ :=
    DifferentialGeometry.exists_smooth_time_clamp_range_subset hU hc.2 hsub
  let gamma : ℝ → M := beta ∘ rho
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma :=
    hbeta.comp_contMDiff hrho.contMDiff hrange
  have hlocal (r : ℝ) (hr : r ∈ Icc c b) : gamma =ᶠ[𝓝 r] beta := by
    filter_upwards [Icc_mem_nhds (hlo.trans_le hr.1) (hr.2.trans_lt hhi)] with s hs
    change beta (rho s) = beta s
    rw [hrhoId hs]
    rfl
  refine ⟨c, hc, gamma, hgamma, ?_, ?_, ?_⟩
  · intro r hr
    exact lRegularizedData_congr S T r (hlocal r hr) (hgeo r (hsub hr))
  · intro r hr
    exact (hlocal r hr).eq_of_nhds.trans (heq hr)
  · have hlocalb := hlocal b ⟨hc.2.le, le_rfl⟩
    unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity at hvel ⊢
    rw [hlocalb.mfderiv_eq]
    exact hvel

end DifferentialGeometry.RicciFlow.Perelman

end

end

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Filter Set
open DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
open DifferentialGeometry.Geometry.Geodesic.Equation
open scoped ContDiff _root_.Manifold _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem exists_lRegularizedGeodesic_tail_variation
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : ℝ) {alpha beta : ℝ → M} {b : ℝ} (hb : 0 < b)
    (halpha : IsLRegularizedGeodesicOn S D T alpha (Ioc 0 b))
    (hbeta : IsGeodesicAt (I := I) (S.metric (T - b ^ 2)) beta 0)
    (hbeta0 : beta 0 = alpha b) :
    ∃ c ∈ Ioo 0 b, ∃ f : ℝ → ℝ → M,
      IsSmoothVariation (I := I) f ∧
      EqOn (f 0) alpha (Icc c b) ∧
      IsLRegularizedGeodesicOn S D T (f 0) (Icc c b) ∧
      (∀ u, f u c = alpha c) ∧
      f 0 =ᶠ[𝓝 c] alpha ∧
      (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta ∧
      DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (f 0) b = DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) alpha b := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨c0, hc0, gamma, hgamma, hgammaGeo, hgammaEq, hgammaVel⟩ :=
    exists_global_lRegularizedGeodesic_smooth_tail S hS T hb halpha
  let c := (c0 + b) / 2
  have hc0c : c0 < c := by dsimp [c]; linarith [hc0.2]
  have hcb : c < b := by dsimp [c]; linarith [hc0.2]
  have hc : c ∈ Ioo 0 b := ⟨hc0.1.trans hc0c, hcb⟩
  have hsub : Icc c b ⊆ Icc c0 b := Icc_subset_Icc_left hc0c.le
  have hgammaGerm : gamma =ᶠ[𝓝 c] alpha :=
    hgammaEq.eventuallyEq_of_mem (Icc_mem_nhds hc0c hcb)
  have hbmem : b ∈ Icc c b := ⟨hc.2.le, le_rfl⟩
  have hcmem : c ∈ Icc c b := ⟨le_rfl, hc.2.le⟩
  obtain ⟨f, hf, hcenter, hfix, hterminal⟩ :=
    DifferentialGeometry.Geometry.Comparison.Variation.exists_smooth_tail_variation_with_geodesic_endpoint
      (S.metric (T - b ^ 2)) gamma beta hc.2 hgamma hbeta
      (hbeta0.trans (hgammaEq (hsub hbmem)).symm)
  refine ⟨c, hc, f, hf, ?_, ?_, ?_, (hcenter c hcmem).trans hgammaGerm,
    hterminal, ?_⟩
  · intro s hs
    exact (hcenter s hs).self_of_nhds.trans (hgammaEq (hsub hs))
  · intro s hs
    exact lRegularizedData_congr S T s (hcenter s hs) (hgammaGeo s (hsub hs))
  · intro u
    exact (hfix u).trans (hgammaEq (hsub hcmem))
  · unfold DifferentialGeometry.Geometry.Metric.Defs.lVelocity at hgammaVel ⊢
    rw [(hcenter b hbmem).mfderiv_eq]
    exact hgammaVel

end DifferentialGeometry.RicciFlow.Perelman

end

end

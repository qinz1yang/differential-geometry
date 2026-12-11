module

public import DifferentialGeometry.Geometry.Curvature.PointedRicciConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.NormalizedKLimMetricControl

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section

open _root_.Bundle Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology Interval

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance curveBoundTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance curveBoundCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance curveBoundSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance curveBoundC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance curveBoundT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

private local instance curveBoundMetricTopology
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace F.M := F.topology
private local instance curveBoundMetricCharted
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H F.M := F.charted
private local instance curveBoundMetricSmooth
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ F.M := F.smooth
private local instance curveBoundMetricC1
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance curveBoundMetricT2
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space F.M := F.t2

private theorem exists_pointed_curve_ricci_energy_bound
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) 0))
    (hcanonical : ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
      (I := I) (Phi.atTime (L := L) 0) k)
    (gamma : ℝ → L.M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {a b : ℝ} (hb : b ≤ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      ∃ U : Set ℝ, IsOpen U ∧ Icc a b ⊆ U ∧
        ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s => Phi.map i (gamma s)) U ∧
        ∀ s ∈ Icc a b,
          ‖smoothCurveRicciEnergy (X.term (phi i)).S
            (fun t => Phi.map i (gamma t)) (s, s)‖ ≤ B := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    have hdim := (hsource 0).dimension_ge_two
    omega⟩
  have hzero : (0 : ℝ) ∈ X.D.carrier := by
    rw [(hsource 0).carrier_eq]
    exact (le_rfl : (0 : ℝ) ≤ 0)
  let K : Set L.M := gamma '' Icc a b
  have hK : IsCompact K := isCompact_Icc.image hgamma.continuous
  obtain ⟨C0, hC0, hscalar⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_scalar_bound_on_compact C hcanonical K hK
  have href : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    intro k
    rw [hcanonical k]
    rfl
  obtain ⟨k0, hk0⟩ := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.exists_pointed_full_ambient_quadratic_control
    C href K hK 1 zero_lt_one
  let v : (t : ℝ) → TangentSpace I (gamma t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)
  let speedSq : ℝ → ℝ := fun t => (L.S.metric 0).inner (gamma t) (v t) (v t)
  have hv : Continuous (fun t : ℝ =>
      TotalSpace.mk' E (E := fun y : L.M => TangentSpace I y) (gamma t) (v t)) := by
    have h := DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.continuous_tangentMap_unitLift
      (I := I) (M := L.M) (γ := gamma) (by norm_num) hgamma
    simpa only [v, tangentMap] using h
  have hs : Continuous speedSq := by
    have heval := L.isSolution.smoothMetric.metricTensor_cont.eval_continuous
      (P := ℝ) (τ := fun _ => 0) (b := gamma)
      continuous_const (fun _ => hzero) hgamma.continuous
      (v := fun _i t => v t) (fun _i => hv)
    refine heval.congr (fun t => ?_)
    simp only [metricTensorField_apply]
    rfl
  obtain ⟨B0, hB0⟩ := (isCompact_Icc.image hs).bddAbove
  let Bv : ℝ := 2 * (max B0 0 + 1)
  have hBv : 0 < Bv := by dsimp only [Bv]; positivity
  refine ⟨((C0 / 2) * Real.exp (C0 * (-a))) * Bv, by positivity, ?_⟩
  filter_upwards [hscalar, Filter.eventually_ge_atTop k0] with i hi hik
  let U : Set ℝ := gamma ⁻¹' Phi.source i
  have hU : IsOpen U := (Phi.source_open i).preimage hgamma.continuous
  have hcurve : Icc a b ⊆ U := fun t ht => hi.1 ⟨t, ht, rfl⟩
  have hlocal : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s => Phi.map i (gamma s)) U := by
    exact ((Phi.partialDiffeomorph i).contMDiffOn_toFun.of_le (by simp)).comp
      hgamma.contMDiffOn subset_rfl
  refine ⟨U, hU, hcurve, hlocal, fun s hsab => ?_⟩
  have hpoint : gamma s ∈ K := ⟨s, hsab, rfl⟩
  have hmap : MDifferentiableAt I I (Phi.map i) (gamma s) :=
    ((Phi.partialDiffeomorph i).contMDiffOn_toFun.contMDiffAt
      ((Phi.source_open i).mem_nhds (hi.1 hpoint))).mdifferentiableAt (by simp)
  have hvelocity : mfderiv 𝓘(ℝ, ℝ) I (fun t => Phi.map i (gamma t)) s (1 : ℝ) =
      mfderiv I I (Phi.map i) (gamma s) (v s) := by
    change mfderiv 𝓘(ℝ, ℝ) I (Phi.map i ∘ gamma) s (1 : ℝ) = _
    rw [mfderiv_comp s hmap (hgamma.mdifferentiableAt (x := s) (by norm_num))]
    rfl
  have hquad := (hk0 i hik).2 (gamma s) hpoint (v s)
  have hspeed : (L.S.metric 0).inner (gamma s) (v s) (v s) ≤ max B0 0 + 1 :=
    (hB0 ⟨s, hsab, rfl⟩).trans (by linarith [le_max_left B0 0])
  have hspeedSource : ((X.term (phi i)).S.metric 0).inner (Phi.map i (gamma s))
      (mfderiv I I (Phi.map i) (gamma s) (v s))
      (mfderiv I I (Phi.map i) (gamma s) (v s)) ≤ Bv := by
    have hupper := (abs_le.mp hquad).2
    change _ ≤ 2 * (max B0 0 + 1)
    change ((X.term (phi i)).S.metric 0).inner (Phi.map i (gamma s))
        (mfderiv I I (Phi.map i) (gamma s) (v s))
        (mfderiv I I (Phi.map i) (gamma s) (v s)) -
      (L.S.metric 0).inner (gamma s) (v s) (v s) ≤
        (1 : ℝ) * (L.S.metric 0).inner (gamma s) (v s) (v s) at hupper
    linarith
  have hscalarSource : (X.term (phi i)).S.scalar 0 (Phi.map i (gamma s)) ≤ C0 :=
    (le_abs_self _).trans (hi.2 (gamma s) hpoint)
  have hbound := (hsource (phi i)).ricci_energy_bound_on_backward_slab
    (s := s) (a := a) ⟨hsab.1, hsab.2.trans hb⟩ (Phi.map i (gamma s)) hscalarSource
      (mfderiv I I (Phi.map i) (gamma s) (v s)) hspeedSource
  change ‖metricRicciAt (I := I) ((X.term (phi i)).S.metric s) (Phi.map i (gamma s))
    (vec2 (mfderiv I I (Phi.map i) (gamma s) (v s))
      (mfderiv I I (Phi.map i) (gamma s) (v s)))‖ ≤ _ at hbound
  rw [metricRicciAt_apply_eq_ricciTensor] at hbound
  simpa only [smoothCurveRicciEnergy, hvelocity] using hbound

end

section

open _root_.Bundle Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology Interval

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance integratedLimitTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance integratedLimitCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance integratedLimitSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance integratedLimitC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance integratedLimitT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

private local instance integratedMetricTopology
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : TopologicalSpace F.M := F.topology
private local instance integratedMetricCharted
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : ChartedSpace H F.M := F.charted
private local instance integratedMetricSmooth
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I ∞ F.M := F.smooth
private local instance integratedMetricC1
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance integratedMetricT2
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) : T2Space F.M := F.t2

private theorem pointed_limit_compensated_scalar_monotoneOn
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hconvergence : ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (gamma : ℝ → L.M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    MonotoneOn (fun t => L.S.scalar t (gamma t) +
      (1 / 2 : ℝ) * ∫ s in a..t, smoothCurveRicciEnergy L.S gamma (s, s))
      (Icc a b) := by
  classical
  let scalar : ℕ → ℝ → ℝ := fun i t => (X.term (phi i)).S.scalar t (Phi.map i (gamma t))
  let energy : ℕ → ℝ → ℝ := fun i t =>
    smoothCurveRicciEnergy (X.term (phi i)).S (fun s => Phi.map i (gamma s)) (t, t)
  have hcar : Icc a b ⊆ X.D.carrier := by
    intro t ht
    rw [(hsource 0).carrier_eq]
    exact ht.2.trans hb
  have hzero : (0 : ℝ) ∈ X.D.carrier := by
    rw [(hsource 0).carrier_eq]
    exact (le_rfl : (0 : ℝ) ≤ 0)
  obtain ⟨C0, hC0⟩ := hconvergence 0 hzero
  obtain ⟨B, _hB, hbound⟩ := exists_pointed_curve_ricci_energy_bound
    Phi hsource C0 hC0 gamma hgamma (a := a) hb
  have he : ∀ᶠ i in atTop, ContinuousOn (energy i) (Icc a b) := by
    filter_upwards [hbound] with i hi
    obtain ⟨U, hU, hcurve, hg, _⟩ := hi
    exact (locallySmoothCurveRicciEnergy_continuousOn
      (X.term (phi i)).S (X.term (phi i)).isSolution
      (fun t => Phi.map i (gamma t)) hU hg).comp
      (continuous_id.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hcar ht, hcurve ht⟩)
  have hdom : ∀ᶠ i in atTop, ∀ t ∈ Icc a b, ‖energy i t‖ ≤ B :=
    hbound.mono fun _ hi => hi.choose_spec.2.2.2
  have hmono : ∀ᶠ i in atTop, MonotoneOn
      (fun t => scalar i t + (1 / 2 : ℝ) * ∫ s in a..t, energy i s) (Icc a b) := by
    filter_upwards [hbound] with i hi
    obtain ⟨U, hU, hcurve, hg, _⟩ := hi
    exact (hsource (phi i)).compensated_scalar_monotoneOn
      (fun t => Phi.map i (gamma t)) hU hg hab hb hcurve
  have hscalar (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun i => scalar i t) atTop (𝓝 (L.S.scalar t (gamma t))) := by
    obtain ⟨Ct, hCt⟩ := hconvergence t (hcar ht)
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains Ct hCt (gamma t)
  have henergy (t : ℝ) (ht : t ∈ Icc a b) :
      Tendsto (fun i => energy i t) atTop
        (𝓝 (smoothCurveRicciEnergy L.S gamma (t, t))) := by
    obtain ⟨Ct, hCt⟩ := hconvergence t (hcar ht)
    let v : TangentSpace I (gamma t) := mfderiv 𝓘(ℝ, ℝ) I gamma t (1 : ℝ)
    have hRicci := pointedRicci_tendsto_of_metricCG_canonical_domains Ct hCt (gamma t) v
    obtain ⟨k0, hk0⟩ := Phi.source_exhausts.subset {gamma t} isCompact_singleton
    apply hRicci.congr'
    filter_upwards [Filter.eventually_ge_atTop k0] with i hi
    have hpoint : gamma t ∈ Phi.source i := hk0 i hi (mem_singleton _)
    have hmap : MDifferentiableAt I I (Phi.map i) (gamma t) :=
      ((Phi.partialDiffeomorph i).contMDiffOn_toFun.contMDiffAt
        ((Phi.source_open i).mem_nhds hpoint)).mdifferentiableAt (by simp)
    have hv : mfderiv 𝓘(ℝ, ℝ) I (fun s => Phi.map i (gamma s)) t (1 : ℝ) =
        mfderiv I I (Phi.map i) (gamma t) v := by
      change mfderiv 𝓘(ℝ, ℝ) I (Phi.map i ∘ gamma) t (1 : ℝ) = _
      rw [mfderiv_comp t hmap (hgamma.mdifferentiableAt (x := t) (by norm_num))]
      rfl
    change _ = smoothCurveRicciEnergy (X.term (phi i)).S
      (fun s => Phi.map i (gamma s)) (t, t)
    simp only [smoothCurveRicciEnergy, hv]
    rfl
  apply monotoneOn_of_frequently_monotoneOn_of_tendsto
    (l := (atTop : Filter ℕ)) hmono.frequently
  intro t ht
  have hsub : Ι a t ⊆ Icc a b := by
    rw [uIoc_of_le ht.1]
    intro s hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hint : Tendsto (fun i => ∫ s in a..t, energy i s) atTop
      (𝓝 (∫ s in a..t, smoothCurveRicciEnergy L.S gamma (s, s))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
    · filter_upwards [he] with i hi
      exact (hi.mono hsub).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [hdom] with i hi
      exact ae_of_all volume (fun s hs => hi s (hsub hs))
    · exact intervalIntegrable_const
    · exact ae_of_all volume (fun s hs => henergy s (hsub hs))
  exact (hscalar t ht).add (hint.const_mul (1 / 2 : ℝ))

private theorem pointed_limit_scalar_le_add_curve_ricci_integral
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hconvergence : ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (gamma : ℝ → L.M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    L.S.scalar a (gamma a) ≤ L.S.scalar b (gamma b) +
      (1 / 2 : ℝ) * ∫ s in a..b, smoothCurveRicciEnergy L.S gamma (s, s) := by
  have h := pointed_limit_compensated_scalar_monotoneOn Phi hsource hconvergence
    gamma hgamma hab hb ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simpa only [intervalIntegral.integral_same, mul_zero, add_zero] using h

end

section

open _root_.Bundle Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open scoped _root_.Manifold ContDiff _root_.Topology Interval

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance traceLimitTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
local instance traceLimitCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
local instance traceLimitSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
local instance traceLimitC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
local instance traceLimitT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

private local instance traceLimitSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

private theorem pointed_limit_traceHarnack_along_curve
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hconvergence : ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    (gamma : ℝ → L.M) (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma)
    {tau : ℝ} (htau : tau ≤ 0) :
    0 ≤ derivWithin (fun s => L.S.scalar s (gamma 0)) X.D.carrier tau +
      (L.S.metric tau).inner (gamma 0)
        (gradientFun (I := I) (L.S.metric tau) (L.S.scalar tau) (gamma 0))
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ)) +
      (1 / 2 : ℝ) * smoothCurveRicciEnergy L.S gamma (tau, 0) := by
  classical
  have hcar : Iic tau ⊆ X.D.carrier := by
    intro t ht
    rw [(hsource 0).carrier_eq]
    exact ht.trans htau
  have hspace :
      HasDerivAt (fun h => L.S.scalar tau (gamma h))
        ((L.S.metric tau).inner (gamma 0)
          (gradientFun (I := I) (L.S.metric tau) (L.S.scalar tau) (gamma 0))
          (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ))) 0 := by
    have hf : MDifferentiableAt I 𝓘(ℝ, ℝ) (L.S.scalar tau) (gamma 0) :=
      (metricScalar_smooth (I := I) (L.S.metric tau)).mdifferentiableAt (by simp)
    have hg := (hgamma.mdifferentiableAt (x := (0 : ℝ)) (by norm_num)).mdifferentiableWithinAt
      (s := (univ : Set ℝ))
    have h := hasDerivWithinAt_comp_mfderivWithin I (L.S.scalar tau) gamma univ 0 hf hg
    simp only [hasDerivWithinAt_univ, mfderivWithin_univ] at h
    exact h.congr_deriv
      (inner_gradientFun (I := I) (L.S.metric tau) (L.S.scalar tau) (gamma 0)
        (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ))).symm
  have htime : HasDerivWithinAt (fun s => L.S.scalar s (gamma 0))
      (derivWithin (fun s => L.S.scalar s (gamma 0)) X.D.carrier tau) (Iic tau) tau :=
    (L.isSolution.scalarTime (K := X.D.carrier) (hcar (le_rfl : tau ≤ tau))
      subset_rfl (gamma 0)).hasDerivWithinAt.mono hcar
  have haverage := smoothCurveRicciEnergy_short_average_tendsto
    L.S L.isSolution gamma hgamma hcar
  apply terminal_harnack_of_endpoint_differences
    (spatial := fun h => L.S.scalar tau (gamma h))
    (temporal := fun s => L.S.scalar s (gamma 0))
    (energy := fun h => (∫ s in tau - h..tau,
      smoothCurveRicciEnergy L.S gamma (s, s - (tau - h))) / h)
    hspace htime haverage
  filter_upwards [self_mem_nhdsWithin] with h hh
  change 0 < h at hh
  let shift : ℝ → ℝ := fun s => s - (tau - h)
  have hshift : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 shift :=
    contMDiff_id.sub contMDiff_const
  have hgammaShift : ContMDiff 𝓘(ℝ, ℝ) I 1 (gamma ∘ shift) :=
    hgamma.comp hshift
  have hint := pointed_limit_scalar_le_add_curve_ricci_integral
    Phi hsource hconvergence (gamma ∘ shift) hgammaShift
    (a := tau - h) (b := tau) (by linarith) htau
  have hvelocity (s : ℝ) :
      mfderiv 𝓘(ℝ, ℝ) I (gamma ∘ shift) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) I gamma (s - (tau - h)) (1 : ℝ) := by
    rw [mfderiv_comp s (hgamma.mdifferentiableAt (x := shift s) (by norm_num))
      (hshift.mdifferentiableAt (x := s) (by norm_num))]
    change mfderiv 𝓘(ℝ, ℝ) I gamma (shift s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) shift s (1 : ℝ)) = _
    simp only [shift, mfderiv_eq_fderiv, fderiv_sub_const]
    change mfderiv 𝓘(ℝ, ℝ) I gamma (s - (tau - h))
      ((fderiv ℝ (id : ℝ → ℝ) s) (1 : ℝ)) = _
    simp only [fderiv_id, ContinuousLinearMap.id_apply]
  have henergy :
      (fun s => smoothCurveRicciEnergy L.S (gamma ∘ shift) (s, s)) =
        (fun s => smoothCurveRicciEnergy L.S gamma (s, s - (tau - h))) := by
    funext s
    unfold smoothCurveRicciEnergy
    rw [hvelocity]
    rfl
  rw [henergy] at hint
  simp only [Function.comp_apply, shift, sub_self, sub_sub_cancel] at hint
  have hmul : h * ((∫ s in tau - h..tau,
      smoothCurveRicciEnergy L.S gamma (s, s - (tau - h))) / h) =
      ∫ s in tau - h..tau, smoothCurveRicciEnergy L.S gamma (s, s - (tau - h)) := by
    field_simp [ne_of_gt hh]
  linarith

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem pointed_limit_traceHarnack
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {L : PointedFlowData.{u, uE, uH} (I := I) X.D} {phi : ℕ → ℕ}
    (Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hconvergence : ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (L := L) t) k)
    {tau : ℝ} (htau : tau ∈ X.D.carrier)
    (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) tau))
    (x : L.M) (V : TangentSpace I x) :
    0 ≤ derivWithin (fun s => L.S.scalar s x) X.D.carrier tau +
      2 * (L.S.metric tau).inner x
        (Family.gradientAt (I := I) (DifferentialGeometry.Geometry.Metric.Family.flowG (I := I) L.S) tau (L.S.scalar tau) x) V +
      2 * metricRicci (I := I) (L.S.metric tau) x (vec2 V V) := by
  classical
  let _ : NeZero (Module.finrank ℝ E) := ⟨by
    have hdim := (hsource 0).dimension_ge_two
    omega⟩
  let g := L.S.metric tau
  have hg : RiemannianMetricComplete (I := I) g :=
    ⟨DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (I := I) (L.atTime (I := I) tau) hcomplete⟩
  let _ : TopologicalSpace.MetrizableSpace L.M := Manifold.metrizableSpace I L.M
  let _ : T3Space L.M := inferInstance
  let _ : RiemannianBundle (fun q : L.M => TangentSpace I q) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun q : L.M => TangentSpace I q) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro q v w; rfl⟩⟩
  let _ : EMetricSpace L.M := EMetricSpace.ofRiemannianMetric I L.M
  let _ : CompleteSpace L.M := hg.complete
  have hEnorm : IsMetricNorm (I := I) (M := L.M) g := fun q v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g q v
  let gamma : ℝ → L.M := intrinsicGeodesic (I := I) g hEnorm x ((2 : ℝ) • V)
  have hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma :=
    contMDiffOn_univ.mp (intrinsicGeodesic_contMDiffOn (I := I) g hEnorm x ((2 : ℝ) • V))
  have hgamma0 : gamma 0 = x := intrinsicGeodesic_zero (I := I) g hEnorm x ((2 : ℝ) • V)
  have hvelocity : (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E) = (2 : ℝ) • (V : E) :=
    intrinsicGeodesic_mfderiv_zero (I := I) g hEnorm x ((2 : ℝ) • V)
  have htau0 : tau ≤ 0 := by simpa only [(hsource 0).carrier_eq, mem_Iic] using htau
  have h := pointed_limit_traceHarnack_along_curve Phi hsource hconvergence gamma hgamma htau0
  change 0 ≤ derivWithin (fun s => L.S.scalar s (gamma 0)) X.D.carrier tau +
    g.inner (gamma 0) (gradientFun (I := I) g (L.S.scalar tau) (gamma 0))
      (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E) +
    (1 / 2 : ℝ) * ricciTensor (I := I) g (gamma 0)
      (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E)
      (mfderiv 𝓘(ℝ, ℝ) I gamma 0 (1 : ℝ) : E) at h
  rw [hvelocity, hgamma0] at h
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  change 0 ≤ derivWithin (fun s => L.S.scalar s x) X.D.carrier tau +
    2 * g.inner x (gradientFun (I := I) g (L.S.scalar tau) x) V +
    2 * metricRicciAt (I := I) g x (vec2 V V)
  rw [metricRicciAt_apply_eq_ricciTensor]
  linarith

end

section

open _root_.Bundle Filter _root_.Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

local instance normalizedCompactTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
private local instance normalizedCompactCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
private local instance normalizedCompactSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance normalizedCompactC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance normalizedCompactT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2
private local instance normalizedCompactSigma {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : SigmaCompactSpace F.M := F.sigmaCompact

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
private theorem exists_normalized_klim_canonical_slice_limit
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hbase : ∀ i, PointedFlowScalarAtBase (I := I) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        ConnectedSpace L.M ∧
        (∀ t ∈ X.D.carrier, DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (I := I) (L.atTime (I := I) t)) ∧
        PointedFlowScalarAtBase (I := I) L 1 ∧
        PointedFlowNotFlat (I := I) L ∧
        (∀ t ∈ X.D.carrier, PointedFlowNonnegativeCurvatureOperator (I := I) L t) ∧
        PointedFlowNoncollapsedAllScales (I := I) L kappa ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
              (Phi.atTime (X := X) (L := L) (phi := phi) t),
            ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (X := X) (L := L) (phi := phi) t) k := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨C, _hC, hbound⟩ :=
    exists_normalized_klim_local_curvature_constants (I := I) hdim kappa
  obtain ⟨iota, hiota, hinj⟩ :=
    exists_normalized_klim_base_injectivity (I := I) hdim kappa (hsource 0).kappa_pos
  let hbaseInj : FlowScaleInjectivityBound (I := I) X :=
    { ρ := iota
      pos := hiota
      bound := fun i => hinj X.D (X.term i) (hsource i) (hbase i) }
  have hlocalInput : ∀ A : ℝ, 0 < A → ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (X.term i).M,
          riemannianEDistOf (I := I) ((X.term i).S.metric 0)
            (X.term i).basepoint z ≤ ENNReal.ofReal A →
              (X.term i).rmNormSq (I := I) t z ≤ K := by
    intro A _hA T _hT
    refine ⟨3 * (C A) ^ 2, mul_nonneg (by norm_num) (sq_nonneg _),
      Filter.Eventually.of_forall ?_⟩
    intro i
    dsimp only
    intro t ht z hz
    exact (hbound X.D (X.term i) (hsource i) (hbase i) A z hz t ht.2).2
  have hlowerInput : ∀ T : ℝ, 0 < T → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop,
        let _ : TopologicalSpace (X.term i).M := (X.term i).topology
        let _ : ChartedSpace H (X.term i).M := (X.term i).charted
        let _ : IsManifold I ∞ (X.term i).M := (X.term i).smooth
        ∀ t ∈ Set.Icc (-T) 0, ∀ z : (X.term i).M, ∀ v : TangentSpace I z,
          c * ((X.term i).S.metric 0).inner z v v ≤
            ((X.term i).S.metric t).inner z v v := by
    intro T _hT
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro i
    dsimp only
    intro t ht z v
    simpa only [one_mul] using (hsource i).metric_inner_le ht.2 le_rfl z v
  obtain ⟨L, phi, hphi, Phi, hconnected, hcomplete, hconvergence⟩ :=
    exists_local_ancient_flow_compactness X hD
      ⟨fun i t ht => (hsource i).complete t ht⟩
      (fun i => (hsource i).connected) hbaseInj hlocalInput hlowerInput
  have hconv : ∀ t ∈ X.D.carrier,
      ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I)
          (Phi.atTime (X := X) (L := L) (phi := phi) t),
        ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
          (I := I) (Phi.atTime (X := X) (L := L) (phi := phi) t) k := by
    intro t ht
    obtain ⟨Ct, hct, _href⟩ := hconvergence t ht
    exact ⟨Ct, hct⟩
  have ht0 : (0 : ℝ) ∈ X.D.carrier := by simp [hD]
  obtain ⟨C0, hc0⟩ := hconv 0 ht0
  have hscalarBase : PointedFlowScalarAtBase (I := I) L 1 := by
    apply DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains C0 hc0
    intro k
    exact hbase (phi k)
  have hnotflat : PointedFlowNotFlat (I := I) L :=
    pointedFlowNotFlat_of_scalar_ne_zero L ht0 L.basepoint
      (by change L.S.scalar 0 L.basepoint ≠ 0; rw [hscalarBase]; norm_num)
  have hoperator : ∀ t ∈ X.D.carrier,
      PointedFlowNonnegativeCurvatureOperator (I := I) L t := by
    intro t ht
    obtain ⟨Ct, hct⟩ := hconv t ht
    have hcone : ∀ y : L.M,
        metricAlgebraicCurvatureTensorAt (I := I) (L.S.metric t) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) := by
      apply curvatureOperator_nonnegative_of_canonical_metricCGConvergence Ct hct
      intro K _hK
      refine Filter.Eventually.of_forall ?_
      intro k y _hy _hs
      change metricAlgebraicCurvatureTensorAt (I := I)
          ((X.term (phi k)).S.metric t) (Phi.map k y) ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I)
      apply mem_algebraicCurvatureOperatorNonnegativeCone.mpr
      intro n c v w
      have h := (hsource (phi k)).nonnegativeCurvatureOperator t ht
        (Phi.map k y) n c v w
      simpa only [algebraicCurvatureOperatorQuadraticEval,
        metricAlgebraicCurvatureTensorAt, tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
        metricRm04_apply] using h
    intro y n c v w
    have h := (mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone y)) n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval,
      metricAlgebraicCurvatureTensorAt, tensor04StandardAt, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply] using h
  have hnoncollapsed : PointedFlowNoncollapsedAllScales (I := I) L kappa := by
    intro time B hcurvature
    obtain ⟨Ct, hct⟩ := hconv time time.property
    have hnc := DifferentialGeometry.Geometry.Comparison.Noncollapse.tensor_noncollapsed_of_pointed_canonical_convergence Ct hct
      (hcomplete time time.property) kappa (fun i p r hr hcurv => by
        let b : Noncollapsing.FlowMetricBall (X.term i).S time := ⟨p, r, hr⟩
        have hb : b.IsSpatiallyRmControlled := by
          intro z hz
          exact hcurv z hz
        exact ((hsource i).noncollapsed time b hb).2)
    exact ⟨(hsource 0).kappa_pos, hnc B.center B.radius B.radius_pos hcurvature⟩
  exact ⟨L, phi, hphi, Phi, hconnected, hcomplete, hscalarBase, hnotflat,
    hoperator, hnoncollapsed, hconv⟩

end

section

open _root_.Bundle Filter Set _root_.MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology Interval

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance normalizedHarnackTopology {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : TopologicalSpace F.M := F.topology
private local instance normalizedHarnackCharted {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : ChartedSpace H F.M := F.charted
private local instance normalizedHarnackSmooth {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I ∞ F.M := F.smooth
private local instance normalizedHarnackC1 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : IsManifold I 1 F.M :=
  IsManifold.of_le (n := ∞) (by decide)
private local instance normalizedHarnackT2 {D : Analysis.TimeInterval.RealTimeInterval}
    (F : PointedFlowData.{u, uE, uH} (I := I) D) : T2Space F.M := F.t2

theorem exists_normalized_klim_canonical_harnack_limit
    (X : PointedFlowSeq.{u, uE, uH} (I := I))
    (hD : X.D = DifferentialGeometry.Geometry.Neck.ancientTimeInterval) (hdim : Module.finrank ℝ E = 3)
    {kappa : ℝ} (hsource : ∀ i, KLim (I := I) kappa (X.term i))
    (hbase : ∀ i, CanonicalNeighborhood.PointedFlowScalarAtBase (I := I) (X.term i) 1) :
    ∃ (L : PointedFlowData.{u, uE, uH} (I := I) X.D) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ Phi : PointedCGHMaps (I := I) X (L.atTime (I := I) 0) phi,
        KLim (I := I) kappa L ∧
        CanonicalNeighborhood.PointedFlowScalarAtBase (I := I) L 1 ∧
        ∀ t ∈ X.D.carrier,
          ∃ C : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricConvergenceData (I := I) (Phi.atTime (L := L) t),
            ∀ k, C.domain k = DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData
              (I := I) (Phi.atTime (L := L) t) k := by
  obtain ⟨L, phi, hphi, Phi, hconn, hcomplete, hbaseL, hflat, hRm, hNC, hconv⟩ :=
    exists_normalized_klim_canonical_slice_limit X hD hdim hsource hbase
  refine ⟨L, phi, hphi, Phi, ?_, hbaseL, hconv⟩
  exact
    { dimension_ge_two := by omega
      kappa_pos := (hsource 0).kappa_pos
      carrier_eq := (hsource 0).carrier_eq
      regular_eq := (hsource 0).regular_eq
      connected := hconn
      complete := hcomplete
      nonnegativeCurvatureOperator := hRm
      noncollapsed := hNC
      notFlat := hflat
      traceHarnack := fun t ht x V =>
        pointed_limit_traceHarnack Phi hsource hconv ht (hcomplete t ht) x V }

end

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

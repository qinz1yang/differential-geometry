module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientRescaledVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalPoleCenters
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Asymptotic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Scaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.UpperBound
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass

@[expose] public section

noncomputable section

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open CanonicalNeighborhood
open scoped ContDiff ENNReal _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientReducedVolumeLowerBound : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientReducedVolumeLowerBound : IsManifold I ∞ F.M := F.smooth
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume.instT2SpaceM : T2Space F.M := F.t2
local instance _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩

private theorem exists_pos_le_ancient_reducedVolume
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    ∃ v : ℝ, 0 < v ∧ ∀ (p : F.M) (tau : ℝ), 0 < tau →
      ENNReal.ofReal v ≤ intrinsicReducedVolume F.S 0 p tau := by
  let A : ℝ := (Module.finrank ℝ E : ℝ) / 2
  let L : ℝ := (Real.sqrt A + Real.sqrt 3 / 2) ^ 2
  let K : ℝ := 1 + (Module.finrank ℝ E : ℝ) ^ 2 * (3 * L)
  have hK : 0 < K := by dsimp only [K, L]; positivity
  let r : ℝ := min 1 (1 / Real.sqrt K)
  have hr : 0 < r := lt_min zero_lt_one (one_div_pos.mpr (Real.sqrt_pos.mpr hK))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrK : r ^ 2 * ((Module.finrank ℝ E : ℝ) ^ 2 * (3 * L)) ≤ 1 := by
    have hm : r * Real.sqrt K ≤ 1 :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hK)).mp (min_le_right _ _)
    have hs := (sq_le_sq₀ (mul_nonneg hr.le (Real.sqrt_nonneg K)) zero_le_one).2 hm
    rw [mul_pow, Real.sq_sqrt hK.le, one_pow] at hs
    have hB : (Module.finrank ℝ E : ℝ) ^ 2 * (3 * L) ≤ K := by dsimp only [K]; linarith
    exact (mul_le_mul_of_nonneg_left hB (sq_nonneg r)).trans hs
  let c : ℝ := Real.exp (-L - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))
  have hc : 0 < c := Real.exp_pos _
  refine ⟨kappa * r ^ Module.finrank ℝ E * c, by positivity [hF.kappa_pos], ?_⟩
  intro p tau htau
  obtain ⟨q, hq⟩ := exists_redLength_le_half_finrank_of_ancient F hF p htau
  let g := scaleMetric tau⁻¹ (inv_pos.mpr htau) (F.S.metric (-tau))
  let B : Set F.M := {y | riemannianEDistOf g q y < ENNReal.ofReal r}
  let mu := riemannianVolumeMeasure (I := I) (M := F.M) g
  have hB : MeasurableSet B :=
    (isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist g q)
      continuous_const).measurableSet
  have hvol : ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤ mu B := by
    apply volume_lower_bound_of_rescaled_distance_le F hF p q q htau le_rfl hq
    · simp only [riemannianEDistOf_self, ENNReal.ofReal_zero, le_refl]
    · exact hr
    · exact hr1
    · simpa only [zero_add, mul_one] using hrK
  have hlength : ∀ y ∈ B, redLength F.S 0 p y tau ≤ L := by
    intro y hy
    have hd : riemannianEDistOf g q y ≤ ENNReal.ofReal 1 :=
      hy.le.trans (ENNReal.ofReal_le_ofReal hr1)
    simpa only [mul_one] using redLength_le_of_rescaled_distance_le F hF p q y htau
      zero_le_one hq hd
  have hmass : mu B * ENNReal.ofReal c ≤ normalizedShrinkerMass g (fun y => redLength F.S 0 p y tau) := by
    calc
      _ = ∫⁻ _ in B, ENNReal.ofReal c ∂mu := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (Real.exp (-redLength F.S 0 p y tau -
          ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi))) ∂mu := by
        apply lintegral_mono_ae
        apply ae_restrict_of_forall_mem hB
        intro y hy
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hl := hlength y hy
        linarith
      _ ≤ normalizedShrinkerMass g (fun y => redLength F.S 0 p y tau) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
  have hscale : intrinsicReducedVolume F.S 0 p tau =
      normalizedShrinkerMass g (fun y => redLength F.S 0 p y tau) := by
    simpa only [zero_sub] using LGeometry.ReducedVolume.intrinsicReducedVolume_eq_normalizedShrinkerMass F.S 0 p htau
  rw [hscale]
  calc
    ENNReal.ofReal (kappa * r ^ Module.finrank ℝ E * c) =
        (ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E) * ENNReal.ofReal c := by
      rw [ENNReal.ofReal_mul (mul_nonneg hF.kappa_pos.le (pow_nonneg hr.le _)),
        ENNReal.ofReal_mul hF.kappa_pos.le, ENNReal.ofReal_pow hr.le]
    _ ≤ mu B * ENNReal.ofReal c := mul_le_mul_of_nonneg_right hvol (by positivity)
    _ ≤ _ := hmass

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) Neck.ancientTimeInterval)

local instance reductionSourceTopology : TopologicalSpace F.M := F.topology
local instance reductionSourceCharted : ChartedSpace H F.M := F.charted
local instance reductionSourceSmooth : IsManifold I ∞ F.M := F.smooth
local instance reductionSourceT2 : T2Space F.M := F.t2
local instance reductionSourceSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancientReducedVolume_rmNormSq_eq_zero_of_finrank_le_one
    (hE : Module.finrank ℝ E ≤ 1) (t : ℝ) (x : F.M) :
    F.rmNormSq t x = 0 := by
  have hzero : F.S.rm04 t x = 0 := by
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using
      metricRm04At_eq_zero_of_finrank_le_one (I := I) (M := F.M) (F.S.metric t) hE x
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.rmNormSq, hzero]
  simp [DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
    DifferentialGeometry.Geometry.Metric.MetricFiberData.inner]

private theorem not_isAncientKappaSolution_of_finrank_le_one
    {kappa : ℝ} (hE : Module.finrank ℝ E ≤ 1) :
    ¬ IsAncientKappaSolution kappa F := by
  intro hF
  obtain ⟨t, _ht, x, hx⟩ := hF.notFlat
  exact hx (ancientReducedVolume_rmNormSq_eq_zero_of_finrank_le_one F hE t x)

theorem two_le_finrank_of_isAncientKappaSolution
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    2 ≤ Module.finrank ℝ E := by
  by_contra h
  exact not_isAncientKappaSolution_of_finrank_le_one F (by omega) hF

theorem neZero_finrank_of_isAncientKappaSolution
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) :
    NeZero (Module.finrank ℝ E) :=
  ⟨by have h := two_le_finrank_of_isAncientKappaSolution F hF; omega⟩

private theorem ancient_reducedVolume_antitone_of_finrank_le_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (hE : Module.finrank ℝ E ≤ 1) (p : F.M) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) :=
  (not_isAncientKappaSolution_of_finrank_le_one F hE hF).elim

omit [I.Boundaryless] in
private theorem ancient_reducedVolume_antitone_of_terminalLimits
    (p : F.M)
    (hregular : ∀ T : ℝ, T < 0 →
      AntitoneOn (intrinsicReducedVolume F.S T p) (Ioi 0))
    (hlower : ∀ tau ∈ Ioi 0,
      intrinsicReducedVolume F.S 0 p tau ≤
        liminf (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)))
    (hupper : ∀ tau ∈ Ioi 0,
      limsup (fun T : ℝ => intrinsicReducedVolume F.S T p tau) (𝓝[<] (0 : ℝ)) ≤
        intrinsicReducedVolume F.S 0 p tau) :
    AntitoneOn (intrinsicReducedVolume F.S 0 p) (Ioi 0) := by
  intro tau1 h1 tau2 h2 h12
  have hcompare : ∀ᶠ T in 𝓝[<] (0 : ℝ),
      intrinsicReducedVolume F.S T p tau2 ≤ intrinsicReducedVolume F.S T p tau1 := by
    filter_upwards [self_mem_nhdsWithin] with T hT
    exact (hregular T hT) h1 h2 h12
  have hliminf := Filter.liminf_le_liminf hcompare
  have hlimsup := Filter.liminf_le_limsup (f := 𝓝[<] (0 : ℝ))
    (u := fun T : ℝ => intrinsicReducedVolume F.S T p tau1)
  exact (hlower tau2 h2).trans (hliminf.trans (hlimsup.trans (hupper tau1 h1)))

section NormalizedShrinker

variable [NeZero (Module.finrank ℝ E)]

private theorem exists_samePole_normalized_asymptotic_shrinker_of_limit_shrinker
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (hcost : ∀ i, lCost F.S 0 p (q i) (tau i) / (2 * Real.sqrt (tau i)) ≤
      (Module.finrank ℝ E : ℝ) / 2)
    (hcompact : backwardSliceApproximateMetricCompactness F hF tau htau q)
    (hlimit : ∀ (phi : ℕ → ℕ) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)),
      StrictMono phi →
      ∀ (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
        (backwardSliceSequence F tau htau q) L phi)
        (C : Convergence.MetricConvergenceData (I := I) Phi),
      (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData (I := I) Phi k) →
      MetricComplete (I := I) L →
      (let _ : TopologicalSpace L.M := L.topology
       let _ : ChartedSpace H L.M := L.charted
       let _ : IsManifold I ∞ L.M := L.smooth
       let _ : T2Space L.M := L.t2
       let _ : SigmaCompactSpace L.M := L.sigmaCompact
       ConnectedSpace L.M →
       (∃ x : L.M, metricScalarAt L.metric x ≠ 0) ∧
       (∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ)
           (v w : Fin n → TangentSpace I x),
         0 ≤ ∑ i, ∑ j,
           c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j)) ∧
       ∃ f : C^∞⟮I, L.M; ℝ⟯,
         gradientRicciSoliton L.metric f 1 ∧
         IsHamiltonNormalizedPotential L.metric f ∧
         Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau (phi i)))
           atTop (𝓝 (normalizedShrinkerMass L.metric f)))) :
    ∃ (q : ℕ → F.M) (L : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      (∀ i, lCost F.S 0 p (q i) (tau i) / (2 * Real.sqrt (tau i)) ≤
        (Module.finrank ℝ E : ℝ) / 2) ∧
      ∃ (Phi : Convergence.PointedRiemannianConvergenceMaps (I := I)
            (backwardSliceSequence F tau htau q) L phi)
        (C : Convergence.MetricConvergenceData (I := I) Phi),
        (∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Phi k) ∧
        MetricComplete (I := I) L ∧
        (let _ : TopologicalSpace L.M := L.topology
         let _ : ChartedSpace H L.M := L.charted
         let _ : IsManifold I ∞ L.M := L.smooth
         let _ : T2Space L.M := L.t2
         let _ : SigmaCompactSpace L.M := L.sigmaCompact
         ConnectedSpace L.M ∧
         (∃ x : L.M, metricScalarAt L.metric x ≠ 0) ∧
         (∀ x : L.M, ∀ (n : ℕ) (c : Fin n → ℝ)
             (v w : Fin n → TangentSpace I x),
           0 ≤ ∑ i, ∑ j,
             c i * c j * metricRm04StandardAt L.metric x (v i) (w i) (w j) (v j)) ∧
         ∃ f : C^∞⟮I, L.M; ℝ⟯,
           gradientRicciSoliton L.metric f 1 ∧
           IsHamiltonNormalizedPotential L.metric f ∧
           Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau (phi i)))
             atTop (𝓝 (normalizedShrinkerMass L.metric f))) := by
  obtain ⟨L, phi, hphi, Phi, C, hdomain, hreference, hcomplete, hconnected⟩ :=
    exists_backward_slice_pointed_limit F hF tau htau q hcompact
  obtain ⟨hnonflat, hnco, hlimit⟩ := hlimit phi L hphi Phi C hdomain hcomplete hconnected
  exact ⟨q, L, phi, hphi, hcost, Phi, C, hdomain, hcomplete,
    hconnected, hnonflat, hnco, hlimit⟩

end NormalizedShrinker

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open CanonicalNeighborhood
open scoped ContDiff _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable (F : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, uE, uH} (I := I) DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
local instance AncientAsymptoticReducedVolume.instTopologicalSpaceM : TopologicalSpace F.M := F.topology
local instance instChartedSpaceAncientAsymptoticReducedVolume : ChartedSpace H F.M := F.charted
local instance instIsManifoldAncientAsymptoticReducedVolume : IsManifold I ∞ F.M := F.smooth
local instance AncientAsymptoticReducedVolume.instT2SpaceM : T2Space F.M := F.t2
local instance AncientAsymptoticReducedVolume.instSigmaCompactSpaceM : SigmaCompactSpace F.M := F.sigmaCompact

private theorem ancient_reducedVolume_le_one_of_regular_base
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T : ℝ} (hT : T < 0) (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    intrinsicReducedVolume F.S T p tau ≤ 1 := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : ConnectedSpace F.M := hF.connected
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  have hcomplete : RiemannianMetricComplete (I := I) (F.S.metric T) :=
    ⟨hF.complete T hT.le⟩
  apply Perelman.redVolume_le_one_of_rm F.S F.isSolution T hcomplete p
    (fun sigma _ hreg => ancientKappa_regularSlabBound_finrank F hF (T - sigma) T hreg) htau
  exact fun t ht => ht.2.trans_lt hT

theorem ancient_reducedVolume_le_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    {T : ℝ} (hT : T ≤ 0) (p : F.M) {tau : ℝ} (htau : 0 < tau) :
    intrinsicReducedVolume F.S T p tau ≤ 1 := by
  rcases hT.lt_or_eq with hT | rfl
  · exact ancient_reducedVolume_le_one_of_regular_base F hF hT p htau
  · let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    apply le_of_tendsto (ancient_reducedVolume_tendsto_terminal F hF htau p)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ancient_reducedVolume_le_one_of_regular_base F hF ht p htau

theorem ancient_reducedVolume_tendsto_atTop
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    Tendsto (intrinsicReducedVolume F.S 0 p) atTop
      (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact redVolume_tendsto_atTop_of_antitone F.S 0 p (ancient_reducedVolume_antitone F hF p)

theorem ancient_reducedVolume_tendsto_rescaled
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    {α : Type*} {l : Filter α} {tau : α → ℝ} (hescape : Tendsto tau l atTop)
    {theta : ℝ} (htheta : 0 < theta) :
    Tendsto (fun i => intrinsicReducedVolume F.S 0 p (tau i * theta)) l
      (𝓝 (asymptoticReducedVolume F.S 0 p)) :=
  (ancient_reducedVolume_tendsto_atTop F hF p).comp (hescape.atTop_mul_const htheta)

theorem ancient_asymptoticReducedVolume_le_one
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    asymptoticReducedVolume F.S 0 p ≤ 1 :=
  (asymptoticReducedVolume_le_redVolume F.S 0 p one_pos).trans
    (ancient_reducedVolume_le_one F hF le_rfl p one_pos)

private theorem ancient_asymptoticReducedVolume_pos
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M) :
    0 < asymptoticReducedVolume F.S 0 p := by
  obtain ⟨v, hv, hbound⟩ := exists_pos_le_ancient_reducedVolume F hF
  exact (ENNReal.ofReal_pos.mpr hv).trans_le
    (le_iInf fun tau : Set.Ioi (0 : ℝ) => hbound p tau tau.property)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

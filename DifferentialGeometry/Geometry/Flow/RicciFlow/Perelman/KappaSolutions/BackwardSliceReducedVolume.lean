module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.LocalCurvatureInjectivity
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Lipschitz
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Volume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientAsymptoticReducedVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLocalCurvatureDerivatives
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedVolumeTightness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticShrinkerBlowdown
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardSliceInjectivity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalPoleCenters
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.MetricSpace.Algebra

@[expose] public section

noncomputable section

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

local instance BackwardSliceCompactness.compactnessTopology : TopologicalSpace F.M := F.topology
local instance BackwardSliceCompactness.compactnessCharted : ChartedSpace H F.M := F.charted
local instance BackwardSliceCompactness.compactnessSmooth : IsManifold I ∞ F.M := F.smooth
private local instance compactnessT2 : T2Space F.M := F.t2
private local instance compactnessSigma : SigmaCompactSpace F.M := F.sigmaCompact

private theorem backwardSliceApproximateMetricCompactness_of_redLength_le
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    backwardSliceApproximateMetricCompactness F hF tau htau q := by
  let X := backwardSliceSequence F tau htau q
  have hcomplete := backwardSliceSequence_complete F hF tau htau q
  have hconnected := backwardSliceSequence_connected F hF tau htau q
  obtain ⟨phi, hphi, hpair⟩ :=
    exists_subsequence_pairwise_metric_approximation_of_local_curvature_injectivity_on_balls X
      hcomplete hconnected
      (fun R hR m => by
        let K := 1 + (Module.finrank ℝ E : ℝ) ^ 2 *
          (3 * (Real.sqrt A + Real.sqrt 3 / 2 * (R + 1)) ^ 2)
        have hK : 0 ≤ K := by
          dsimp only [K]
          exact add_nonneg (by norm_num)
            (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
        refine ⟨shiLocalUniformBound (Module.finrank ℝ E) m K (Real.sqrt K) * K,
          mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK, Eventually.of_forall ?_⟩
        intro i x hx
        exact curvDerivNorm_le_of_rescaled_distance_le F hF p (q i) x (htau i) hR.le (hbase i) hx m)
      (fun R hR => by
        obtain ⟨eta, heta, hbound⟩ :=
          exists_backwardSliceSequence_injRadius_bound F hF p tau htau q hbase hR.le
        exact ⟨eta, heta, Eventually.of_forall hbound⟩)
  exact ⟨phi, hphi, HasPairwiseApproximateIsometries.of_partial_metric_approximations (X.subseq phi)
    (fun k => properMetricOn (X.obj (phi k)) (hcomplete.complete (phi k)) (hconnected (phi k)))
    hpair⟩

private theorem exists_backward_slice_centers_with_approximate_metric_compactness
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) :
    ∃ q : ℕ → F.M,
      (∀ i, redLength F.S 0 p (q i) (tau i) ≤ (Module.finrank ℝ E : ℝ) / 2) ∧
      backwardSliceApproximateMetricCompactness F hF tau htau q := by
  classical
  choose q hq using fun i => exists_redLength_le_half_finrank_of_ancient F hF p (htau i)
  exact ⟨q, hq, backwardSliceApproximateMetricCompactness_of_redLength_le F hF p tau htau q hq⟩

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped _root_.Manifold ContDiff NNReal _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private theorem exists_reducedLength_limit_of_backward_slice_convergence
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A)
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) [PreconnectedSpace P.M]
    {phi : ℕ → ℕ}
    (Phi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
    (C : MetricConvergenceData Phi)
    (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    (hcomplete : MetricComplete P) :
    ∃ (psi : ℕ → ℕ) (ell : C(P.M, ℝ)), StrictMono psi ∧
      (∀ x, 0 ≤ ell x) ∧ ell P.basepoint ≤ A ∧
      (∀ x y, |Real.sqrt (ell x) - Real.sqrt (ell y)| ≤
        Real.sqrt 3 / 2 * (riemannianEDistOf P.metric x y).toReal) ∧
      ∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
        (fun i x => redLength F.S 0 p (Phi.map (psi i) x) (tau (phi (psi i)))) ell atTop K := by
  have hnonneg (i : ℕ) (x : F.M) : 0 ≤ redLength F.S 0 p x (tau i) := by
    obtain ⟨B, hB⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (htau i).le
    intro t ht y
    simpa only [zero_sub] using (hB (-t) (neg_nonpos.mpr ht.1) y).1
  let f : ∀ i : ℕ, ((backwardSliceSequence F tau htau q).obj i).M → ℝ :=
    fun i x => Real.sqrt (redLength F.S 0 p x (tau i))
  let c : ℝ≥0 := ⟨Real.sqrt 3 / 2, by positivity⟩
  have hLip (i : ℕ) (x y : F.M) : |f i x - f i y| ≤
      (c : ℝ) * (riemannianEDistOf ((backwardSliceSequence F tau htau q).obj i).metric x y).toReal :=
    abs_sqrt_redLength_sub_le_rescaled_distance F hF p x y (htau i)
  have hbdd : ∃ B : ℝ, ∀ᶠ i in atTop,
      |f (phi i) ((backwardSliceSequence F tau htau q).obj (phi i)).basepoint| ≤ B := by
    refine ⟨Real.sqrt A, Eventually.of_forall fun i => ?_⟩
    change |Real.sqrt (redLength F.S 0 p (q (phi i)) (tau (phi i)))| ≤ _
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hbase (phi i))
  obtain ⟨psi, g, hpsi, hgLip, hgconv⟩ :=
    Phi.exists_lipschitz_subseq_limit C href hcomplete f c hLip hbdd
  have hgpoint (x : P.M) : Tendsto (fun i => f (phi (psi i)) (Phi.map (psi i) x))
      atTop (𝓝 (g x)) := (hgconv {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hgnonneg (x : P.M) : 0 ≤ g x :=
    ge_of_tendsto (hgpoint x) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  let ell : C(P.M, ℝ) := g ^ 2
  have hsqrt (x : P.M) : Real.sqrt (ell x) = g x := by
    change Real.sqrt (g x ^ 2) = g x
    exact Real.sqrt_sq (hgnonneg x)
  have hconv (K : Set P.M) (hK : IsCompact K) : TendstoUniformlyOn
      (fun i x => redLength F.S 0 p (Phi.map (psi i) x) (tau (phi (psi i)))) ell atTop K := by
    have h := (hgconv K hK).tendstoLocallyUniformlyOn
    have hsq := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
      (h.mul₀ h g.continuous.continuousOn g.continuous.continuousOn)
    convert hsq using 1
    · funext i x
      change redLength F.S 0 p (Phi.map (psi i) x) (tau (phi (psi i))) =
        Real.sqrt (redLength F.S 0 p (Phi.map (psi i) x) (tau (phi (psi i)))) *
        Real.sqrt (redLength F.S 0 p (Phi.map (psi i) x) (tau (phi (psi i))))
      exact (Real.mul_self_sqrt (hnonneg _ _)).symm
    · funext x
      change g x ^ 2 = g x * g x
      exact pow_two _
  refine ⟨psi, ell, hpsi, fun x => sq_nonneg (g x), ?_, ?_, hconv⟩
  · apply le_of_tendsto ((hconv {P.basepoint} isCompact_singleton).tendsto_at
      (mem_singleton P.basepoint))
    exact Eventually.of_forall fun i => by
      simpa only [PointedRiemannianConvergenceMaps.map, Phi.basepoint_map]
        using hbase (phi (psi i))
  · intro x y
    rw [hsqrt, hsqrt]
    exact hgLip x y

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open scoped _root_.Manifold ContDiff _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private theorem exists_backward_slice_reducedLength_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
        (C : MetricConvergenceData Phi),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i) ∧
        (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∃ ell : C(P.M, ℝ), (∀ x, 0 ≤ ell x) ∧ ell P.basepoint ≤ A ∧
          (∀ x y, |Real.sqrt (ell x) - Real.sqrt (ell y)| ≤
            Real.sqrt 3 / 2 * (riemannianEDistOf P.metric x y).toReal) ∧
          ∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
            (fun i x => redLength F.S 0 p (Phi.map i x) (tau (phi i))) ell atTop K := by
  obtain ⟨P, phi, hphi, Phi, C, hcanonical, href, hcomplete, hconnected⟩ :=
    exists_backward_slice_pointed_limit F hF tau htau q
      (backwardSliceApproximateMetricCompactness_of_redLength_le F hF p tau htau q hbase)
  let _ : ConnectedSpace P.M := hconnected
  obtain ⟨psi, ell, hpsi, hnonneg, hbaseLimit, hLip, hconv⟩ :=
    exists_reducedLength_limit_of_backward_slice_convergence F hF p tau htau q hbase
      P Phi C href hcomplete
  refine ⟨P, phi ∘ psi, hphi.comp hpsi, Phi.compSubseq psi hpsi, C.compSubseq psi hpsi,
    ?_, ?_, hcomplete, hconnected, ell, hnonneg, hbaseLimit, hLip, hconv⟩
  · intro i
    change MetricSourceData.compSubseq psi hpsi i (C.domain (psi i)) = _
    rw [hcanonical]
    rfl
  · intro i
    exact href (psi i)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology
open DifferentialGeometry.Geometry.Metric.RicciSoliton

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
private local instance : MeasurableSpace F.M := borel F.M
private local instance : BorelSpace F.M := ⟨rfl⟩
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold.{u, uE, uH} I) :
    BorelSpace P.M := ⟨rfl⟩

private theorem normalizedShrinkerMass_eq_asymptoticReducedVolume_of_reducedLength_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i) (q : ℕ → F.M)
    (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) {phi : ℕ → ℕ}
    (hescape : Tendsto (tau ∘ phi) atTop atTop)
    (Phi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
    (C : MetricConvergenceData Phi)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i)
    (hcomplete : MetricComplete P) (ell : P.M → ℝ)
    (hlim : ∀ x, Tendsto (fun i => redLength F.S 0 p (Phi.map i x) (tau (phi i)))
      atTop (𝓝 (ell x))) :
    normalizedShrinkerMass P.metric ell = asymptoticReducedVolume F.S 0 p := by
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  let _ : ConnectedSpace F.M := hF.connected
  let X := backwardSliceSequence F tau htau q
  let c : ℝ := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi)
  have hc : 0 ≤ c := mul_nonneg (by positivity)
    (Real.log_nonneg (by linarith [Real.pi_gt_three]))
  let fs : ∀ i, (X.obj i).M → ℝ≥0∞ :=
    fun i x => ENNReal.ofReal (Real.exp (-redLength F.S 0 p x (tau i) - c))
  let f : P.M → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-ell x - c))
  let μ : ℕ → Measure F.M := fun i =>
    riemannianVolumeMeasure (I := I) (M := F.M) (X.obj i).metric
  let ν := riemannianVolumeMeasure (I := I) (M := P.M) P.metric
  have hnonneg (i : ℕ) (x : F.M) : 0 ≤ redLength F.S 0 p x (tau i) := by
    obtain ⟨B, hB⟩ := hF.globalScalarBound
    apply div_nonneg _ (by positivity)
    apply lCost_nonneg_of_scalar_nonneg F.S 0 (htau i).le
    intro t ht y
    simpa only [zero_sub] using (hB (-t) (neg_nonpos.mpr ht.1) y).1
  have hmeas (i : ℕ) : Measurable (fs i) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp
        ((continuous_redLength_of_ancient F hF p (htau i)).neg.sub continuous_const)).measurable
  have hbound (i : ℕ) (x : F.M) : fs i x ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact Real.exp_le_one_iff.mpr (by linarith [hnonneg i x])
  have htotal : Tendsto (fun i => ∫⁻ x, fs (phi i) x ∂μ (phi i)) atTop
      (𝓝 (asymptoticReducedVolume F.S 0 p)) := by
    have ht := (ancient_reducedVolume_tendsto_atTop F hF p).comp hescape
    apply ht.congr'
    apply Eventually.of_forall
    intro i
    dsimp only [Function.comp_apply]
    rw [intrinsicReducedVolume_eq_normalizedShrinkerMass F.S 0 p (htau (phi i))]
    simp only [zero_sub]
    rfl
  change (∫⁻ x, f x ∂ν) = asymptoticReducedVolume F.S 0 p
  apply Phi.lintegral_eq_of_tendsto_of_tightness C hcanonical hcomplete fs hmeas
    (fun K _ => ⟨1, ENNReal.one_ne_top,
      Eventually.of_forall (fun i x _ => hbound (phi i) (Phi.map i x))⟩)
    (fun x => ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp ((hlim x).neg.sub_const c))) htotal
  intro ε hε
  obtain ⟨N, hN⟩ := ancient_exp_neg_redLength_uniform_tightness F hF
    (ell P.basepoint + 1) hε
  refine ⟨N, ?_⟩
  have hbase : ∀ᶠ i in atTop,
      redLength F.S 0 p (q (phi i)) (tau (phi i)) ≤ ell P.basepoint + 1 := by
    filter_upwards [(hlim P.basepoint).eventually
      (gt_mem_nhds (lt_add_one (ell P.basepoint)))] with i hi
    simpa only [PointedRiemannianConvergenceMaps.map, Phi.basepoint_map] using hi.le
  filter_upwards [hbase] with i hi
  let T := {x : F.M | (N : ℝ) ≤ (riemannianEDistOf (X.obj (phi i)).metric (q (phi i)) x).toReal}
  have hsubset : (riemannianBallOf (X.obj (phi i)).metric (q (phi i)) (N : ℝ))ᶜ ⊆ T := by
    intro x hx
    have hn : ENNReal.ofReal (N : ℝ) ≤
        riemannianEDistOf (X.obj (phi i)).metric (q (phi i)) x := le_of_not_gt hx
    have hd := ENNReal.toReal_mono
      (riemannianEDistOf_ne_top (X.obj (phi i)).metric (q (phi i)) x) hn
    change (N : ℝ) ≤ (riemannianEDistOf (X.obj (phi i)).metric (q (phi i)) x).toReal
    simpa only [ENNReal.toReal_ofReal (Nat.cast_nonneg N)] using hd
  calc
    _ ≤ ∫⁻ x in T, fs (phi i) x ∂μ (phi i) := lintegral_mono_set hsubset
    _ ≤ ∫⁻ x in T, ENNReal.ofReal (Real.exp (-redLength F.S 0 p x (tau (phi i))))
        ∂μ (phi i) := by
      apply lintegral_mono
      intro x
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ ε := hN p (q (phi i)) (tau (phi i)) (htau (phi i)) hi

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Filter Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)

private theorem exists_backward_slice_reducedLength_limit_with_mass
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (tau : ℕ → ℝ) (htau : ∀ i, 0 < tau i)
    (hescape : Tendsto tau atTop atTop) (q : ℕ → F.M)
    {A : ℝ} (hbase : ∀ i, redLength F.S 0 p (q i) (tau i) ≤ A) :
    ∃ (P : PointedRiemannianManifold.{u, uE, uH} (I := I)) (phi : ℕ → ℕ),
      StrictMono phi ∧
      ∃ (Phi : PointedRiemannianConvergenceMaps (backwardSliceSequence F tau htau q) P phi)
        (C : MetricConvergenceData Phi),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData Phi i) ∧
        (∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric) ∧
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∃ ell : C(P.M, ℝ), (∀ x, 0 ≤ ell x) ∧ ell P.basepoint ≤ A ∧
          (∀ x y, |Real.sqrt (ell x) - Real.sqrt (ell y)| ≤
            Real.sqrt 3 / 2 * (riemannianEDistOf P.metric x y).toReal) ∧
          (∀ K : Set P.M, IsCompact K → TendstoUniformlyOn
            (fun i x => redLength F.S 0 p (Phi.map i x) (tau (phi i))) ell atTop K) ∧
          normalizedShrinkerMass P.metric ell = asymptoticReducedVolume F.S 0 p := by
  let _ : NeZero (Module.finrank ℝ E) := neZero_finrank_of_isAncientKappaSolution F hF
  obtain ⟨P, phi, hphi, Phi, C, hcanonical, href, hcomplete, hconnected,
      ell, hnonneg, hbaseLimit, hLip, hconv⟩ :=
    exists_backward_slice_reducedLength_limit F hF p tau htau q hbase
  refine ⟨P, phi, hphi, Phi, C, hcanonical, href, hcomplete, hconnected,
    ell, hnonneg, hbaseLimit, hLip, hconv, ?_⟩
  exact normalizedShrinkerMass_eq_asymptoticReducedVolume_of_reducedLength_limit F hF
    p tau htau q P (hescape.comp hphi.tendsto_atTop) Phi C hcanonical hcomplete ell
    (fun x => (hconv {x} isCompact_singleton).tendsto_at (mem_singleton x))

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

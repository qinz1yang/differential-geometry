module

public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseDistanceControl
public import DifferentialGeometry.Geometry.Curvature.MetricDifference
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.SourceCapture
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Neck.NeckCurvatureNorm
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Continuity

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Convergence

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators

universe u uE uH

section CurvatureEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricRmNorm_le_of_relative_two_jets
    (g h : SmoothRiemannianMetric I M) (x : M) {delta K : ℝ}
    (hd0 : 0 ≤ delta) (hd1 : delta ≤ 1)
    (hsmall : (Module.finrank ℝ E : ℝ) * delta ≤ 1 / 2)
    (hK : normSq0S g x 4 (metricRm04At g x) ≤ K)
    (hjet : ∀ a : ℕ, a ≤ 2 → metricDerivNorm a h g g x ≤ delta) :
    Real.sqrt (normSq0S h x 4 (metricRm04At h x)) ≤
      ((1 - (Module.finrank ℝ E : ℝ) * delta)⁻¹) ^ 2 *
        (Real.sqrt K + (Module.finrank ℝ E : ℝ) ^ 2 * delta * (Real.sqrt K + 864)) := by
  classical
  let n : ℝ := Module.finrank ℝ E
  have hn : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis g x
  have hinv := metricInverseInBasis_of_orthonormal g basis hON
  let A := metricRm04At h x - metricRm04At g x
  let B := delta * (Real.sqrt K + 864)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hunit (i) : g.inner x (basis i) (basis i) = 1 := by simp [hON]
  have hcomponent (slots : Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x))) :
      |component0S basis A slots| ≤ B := by
    have hR := riemannOp_normSq_le_of_rmNormSq_le g x hK
      (basis (slots 0)) (basis (slots 1)) (basis (slots 2))
    simp only [hunit, mul_one] at hR
    have hRroot := Real.sqrt_le_sqrt hR
    have hd := metricRm04_difference_le_of_metricDerivNorm_le g h x hd0 hd1 hsmall
      hjet (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3))
    simp only [hunit, Real.sqrt_one, one_mul, mul_one] at hd
    have heval : component0S basis A slots =
        metricRm04StandardAt h x (basis (slots 0)) (basis (slots 1))
          (basis (slots 2)) (basis (slots 3)) -
        metricRm04StandardAt g x (basis (slots 0)) (basis (slots 1))
          (basis (slots 2)) (basis (slots 3)) := by
      change A (fun i => basis (slots i)) = _
      have hs : (fun i : Fin 4 => basis (slots i)) =
          vec4 (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) (basis (slots 3)) := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      rfl
    rw [heval]
    exact hd.trans (mul_le_mul_of_nonneg_left (add_le_add_left hRroot 864) hd0)
  have hdiff := normSq0S_le_card_of_component_bound g x 4 basis hinv A B hB hcomponent
  have hdim : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  have hcard : (Fintype.card (Fin 4 → Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      n ^ 4 := by simp [n, hdim]
  rw [hcard] at hdiff
  have hdiffroot : Real.sqrt (normSq0S g x 4 A) ≤ n ^ 2 * B := by
    have hs : n ^ 4 * B ^ 2 = (n ^ 2 * B) ^ 2 := by ring
    rw [hs] at hdiff
    exact (Real.sqrt_le_sqrt hdiff).trans_eq (Real.sqrt_sq (by positivity))
  have hsum := DifferentialGeometry.Tensor0SBundle.sqrt_normSq0S_add_le g x 4 A (metricRm04At g x)
  have hadd : A + metricRm04At g x = metricRm04At h x := sub_add_cancel _ _
  rw [hadd] at hsum
  have hfixed : Real.sqrt (normSq0S g x 4 (metricRm04At h x)) ≤
      Real.sqrt K + n ^ 2 * B := by
    have ht := hsum.trans (add_le_add hdiffroot (Real.sqrt_le_sqrt hK))
    linarith
  have hquad (v : TangentSpace I x) :
      |h.inner x v v - g.inner x v v| ≤ (n * delta) * g.inner x v v := by
    have ht := metricQuadFormDiff_le_metricDerivNorm h g g x v
    have hc := mul_le_mul_of_nonneg_left (hjet 0 (by norm_num)) hn
    exact ht.trans (mul_le_mul_of_nonneg_right hc
      (DifferentialGeometry.metric_inner_self_nonneg g x v))
  have heq := metricUniformEquivalentOn_of_quadFormDiff (I := I)
    (K := {x}) (g := g) (h := h) (mul_nonneg hn hd0)
    (by change n * delta < 1; linarith)
    (fun y hy v => by rcases Set.mem_singleton_iff.mp hy with rfl; exact hquad v)
  have hnrm := sqrt_normSq0S_le_of_metric_equiv g h x 4 heq.1
    (heq.2 x (Set.mem_singleton x)) (metricRm04At h x)
  have hsquare : Real.sqrt (((1 - n * delta)⁻¹) ^ 4) =
      ((1 - n * delta)⁻¹) ^ 2 := by
    have hp : ((1 - n * delta)⁻¹) ^ 4 = (((1 - n * delta)⁻¹) ^ 2) ^ 2 := by ring
    rw [hp, Real.sqrt_sq (sq_nonneg _)]
  calc
    _ ≤ ((1 - n * delta)⁻¹) ^ 2 *
        Real.sqrt (normSq0S g x 4 (metricRm04At h x)) := by
      simpa only [hsquare] using hnrm
    _ ≤ ((1 - n * delta)⁻¹) ^ 2 * (Real.sqrt K + n ^ 2 * B) :=
      mul_le_mul_of_nonneg_left hfixed (sq_nonneg _)
    _ = _ := by dsimp only [B, n]; ring

omit [I.Boundaryless] in
private theorem pointedNC_rmNormSq_pullback
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (e : M ≃ₘ⟮I, I⟯ N) (x : M) :
    normSq0S (Diffeomorph.pullbackMetric g e) x 4
        (metricRm04At (Diffeomorph.pullbackMetric g e) x) =
      normSq0S g (e x) 4 (metricRm04At g (e x)) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (Diffeomorph.pullbackMetric g e) x
  apply normSq0S_pullback_eval_of_orthonormal g e x 4 basis hON
  intro slots
  have hs : slots = vec4 (slots 0) (slots 1) (slots 2) (slots 3) := by
    funext i
    fin_cases i <;> rfl
  have ht : (fun i : Fin 4 => mfderiv I I (e : M → N) x (slots i)) =
      vec4 (mfderiv I I (e : M → N) x (slots 0))
        (mfderiv I I (e : M → N) x (slots 1))
        (mfderiv I I (e : M → N) x (slots 2))
        (mfderiv I I (e : M → N) x (slots 3)) := by
    funext i
    fin_cases i <;> rfl
  rw [ht, hs]
  exact metricRm04Standard_pullback g e x (slots 0) (slots 1) (slots 2) (slots 3)

end CurvatureEstimate

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedPELimitTopology : TopologicalSpace L.M := L.topology
local instance pointedPELimitCharted : ChartedSpace H L.M := L.charted
local instance pointedPELimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedPELimitC1 : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
local instance pointedPELimitT2 : T2Space L.M := L.t2
local instance pointedPELimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedPESequenceTermTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedPESequenceTermCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedPESequenceTermSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance pointedPESequenceTermC1 (k : ℕ) :
    IsManifold I 1 (X.obj k).M :=
  IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
local instance pointedPESequenceTermT2 (k : ℕ) :
    T2Space (X.obj k).M := (X.obj k).t2
local instance pointedPESequenceTermSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance pointedPESourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Φ k) := metricSourceDomainTopology Φ k
local instance pointedPESourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Φ k) := metricSourceDomainChartedSpace Φ k
local instance pointedPESourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := metric_source_domain_smooth Φ k
local instance pointedPESourceC1 (k : ℕ) :
    IsManifold I 1 (MetricSourceDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricSourceDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedPESourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Φ k) := metric_source_domain_t2 Φ k
local instance pointedPESourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
  metric_source_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Φ k)

local instance pointedPETargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Φ k) := metricTargetDomainTopology Φ k
local instance pointedPETargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Φ k) := metricTargetDomainChartedSpace Φ k
local instance pointedPETargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) := metric_target_domain_smooth Φ k
local instance pointedPETargetC1 (k : ℕ) :
    IsManifold I 1 (MetricTargetDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricTargetDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedPETargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Φ k) := metric_target_domain_t2 Φ k
local instance pointedPETargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
  metric_target_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Φ k)

variable {Φ}

private local instance pointedPELimitTangentT2 : T2Space (TangentBundle I L.M) :=
  L.t2TangentBundle
private local instance pointedPELimitMeasurable : MeasurableSpace L.M := borel L.M
private local instance pointedPELimitBorel : BorelSpace L.M := ⟨rfl⟩
private local instance pointedPEApproxMeasurable (k : ℕ) : MeasurableSpace (X.obj k).M :=
  borel (X.obj k).M
private local instance pointedPEApproxBorel (k : ℕ) : BorelSpace (X.obj k).M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_pointed_compact_rmNorm_lt
    (hconv : ∀ K : Set L.M, IsCompact K →
      metricSourceConvergesOn Φ (CanonicalMetricCompactness.canonicalSourceData Φ) K 2)
    (A : Set L.M) (hA : IsCompact A) {K B : ℝ}
    (hK : ∀ x ∈ A, normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ K)
    (hB : Real.sqrt K < B) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → A ⊆ Φ.source k ∧
      ∀ x ∈ A, Real.sqrt (normSq0S (X.obj (subseq k)).metric (Φ.map k x) 4
        (metricRm04At (X.obj (subseq k)).metric (Φ.map k x))) < B := by
  let n : ℝ := Module.finrank ℝ E
  let d : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hnd : Tendsto (fun j => n * d j) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => n) atTop (𝓝 n)).mul hd
  have hfac : Tendsto (fun j => ((1 - n * d j)⁻¹) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub hnd
    simpa only [sub_zero, inv_one, one_pow] using
      (ht.inv₀ (by norm_num : (1 - 0 : ℝ) ≠ 0)).pow 2
  have hadd : Tendsto (fun j => Real.sqrt K + n ^ 2 * d j * (Real.sqrt K + 864))
      atTop (𝓝 (Real.sqrt K)) := by
    have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ => n ^ 2) atTop (𝓝 (n ^ 2))).mul hd
    have hu := ht.mul (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => Real.sqrt K + 864) atTop (𝓝 (Real.sqrt K + 864)))
    simpa only [mul_zero, zero_mul, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Real.sqrt K) atTop (𝓝 (Real.sqrt K))).add hu
  have he : Tendsto (fun j => ((1 - n * d j)⁻¹) ^ 2 *
      (Real.sqrt K + n ^ 2 * d j * (Real.sqrt K + 864))) atTop (𝓝 (Real.sqrt K)) := by
    simpa only [one_mul] using hfac.mul hadd
  have hevent : ∀ᶠ j in atTop, ((1 - n * d j)⁻¹) ^ 2 *
      (Real.sqrt K + n ^ 2 * d j * (Real.sqrt K + 864)) < B :=
    he.eventually (gt_mem_nhds hB)
  have hsmall : ∀ᶠ j in atTop, n * d j < 1 / 2 :=
    hnd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨j, hj, hjsmall⟩ := (hevent.and hsmall).exists
  have hd0 : 0 < d j := by dsimp only [d]; positivity
  have hd1 : d j ≤ 1 := by
    dsimp only [d]
    have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    simpa only [div_one] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by linarith : 1 ≤ (j : ℝ) + 1))
  obtain ⟨k0, hk0⟩ := hconv A hA (d j) hd0
  refine ⟨k0, fun k hk => ⟨(hk0 k hk).1, fun x hx => ?_⟩⟩
  obtain ⟨hsource, hsup⟩ := hk0 k hk
  let xu : MetricSourceDomain Φ k := ⟨x, hsource hx⟩
  let gU := L.metric.restrictOpen (metricSourceOpenSubset Φ k)
  let hU := Diffeomorph.pullbackMetric
    ((X.obj (subseq k)).metric.restrictOpen (metricTargetOpenSubset Φ k))
    (metricSourceTargetDiffeomorph Φ k)
  have hcompact := metric_source_compact_set_is_compact Φ k hA hsource
  change metricDerivNormSupOn (metricSourceCompactSet Φ k A) 2 hU gU gU < d j at hsup
  have hjet (a : ℕ) (ha : a ≤ 2) : metricDerivNorm a hU gU gU xu ≤ d j :=
    (derivNorm_le_sup hcompact ha hU gU gU (x := xu) hx).trans hsup.le
  have hlim : normSq0S gU xu 4 (metricRm04At gU xu) =
      normSq0S L.metric x 4 (metricRm04At L.metric x) :=
    rmNormSq_restrictOpen L.metric (metricSourceOpenSubset Φ k) xu
  have hpull : normSq0S hU xu 4 (metricRm04At hU xu) =
      normSq0S (X.obj (subseq k)).metric (Φ.map k x) 4
        (metricRm04At (X.obj (subseq k)).metric (Φ.map k x)) := by
    rw [pointedNC_rmNormSq_pullback, rmNormSq_restrictOpen]
    rfl
  have hnorm := metricRmNorm_le_of_relative_two_jets gU hU xu hd0.le hd1 hjsmall.le
    (hlim.trans_le (hK x hx)) hjet
  rw [hpull] at hnorm
  exact hnorm.trans_lt hj

private theorem pointedNC_sqrt_inverse_fourth {r : ℝ} :
    Real.sqrt (1 / r ^ 4) = 1 / r ^ 2 := by
  have hp : r ^ 4 = (r ^ 2) ^ 2 := by ring
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, hp, Real.sqrt_sq (sq_nonneg r)]

theorem exists_pointed_ball_curvature_control
    (C : MetricConvergenceData Φ)
    (hcanonical : ∀ k, C.domain k = CanonicalMetricCompactness.canonicalSourceData Φ k)
    (hcomplete : MetricComplete (I := I) L) (z : L.M)
    {s r epsilon : ℝ} (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hbuffer : (1 + epsilon) * s < r)
    (hcurvature : ∀ x ∈ riemannianBallOf L.metric z r,
      r ^ 4 * normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      ∀ y ∈ riemannianBallOf (X.obj (subseq k)).metric (Φ.map k z) s,
        s ^ 4 * normSq0S (X.obj (subseq k)).metric y 4
          (metricRm04At (X.obj (subseq k)).metric y) ≤ 1 := by
  have hreference (k : ℕ) : (C.domain k).referenceMetric = (C.domain k).limitMetric := by
    rw [hcanonical k]
    rfl
  have hconv (A : Set L.M) (hA : IsCompact A) :
      metricSourceConvergesOn Φ (CanonicalMetricCompactness.canonicalSourceData Φ) A 2 := by
    have ht := C.converges A hA 2
    rw [funext hcanonical] at ht
    exact ht
  have hsr : s < r := by nlinarith [mul_pos hepsilon hs]
  have hr : 0 < r := hs.trans hsr
  obtain ⟨hKcompact, kcap, hkcap⟩ := exists_pointed_inverse_capture_at
    C hreference hcomplete z hs.le hepsilon
  let K := riemannianClosedBallOf L.metric z ((1 + epsilon) * s)
  have hKr : K ⊆ riemannianBallOf L.metric z r := fun x hx =>
    hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hbuffer)
  have hK (x : L.M) (hx : x ∈ K) :
      normSq0S L.metric x 4 (metricRm04At L.metric x) ≤ 1 / r ^ 4 := by
    apply (le_div_iff₀ (pow_pos hr 4)).2
    simpa only [mul_comm] using hcurvature x (hKr hx)
  have hB : Real.sqrt (1 / r ^ 4) < 1 / s ^ 2 := by
    rw [pointedNC_sqrt_inverse_fourth]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hs) ((sq_lt_sq₀ hs.le hr.le).2 hsr)
  obtain ⟨kcurv, hkcurv⟩ := exists_pointed_compact_rmNorm_lt hconv K hKcompact hK hB
  refine ⟨max kcap kcurv, fun k hk y hy => ?_⟩
  let F := Φ.partialDiffeomorph k
  have hyclosed : y ∈
      riemannianClosedBallOf (X.obj (subseq k)).metric (Φ.map k z) s := by
    change riemannianEDistOf (X.obj (subseq k)).metric (Φ.map k z) y ≤
      ENNReal.ofReal s
    exact hy.le
  obtain ⟨hyt, hyK⟩ := hkcap k ((Nat.le_max_left _ _).trans hk) y hyclosed
  have hnorm := (hkcurv k ((Nat.le_max_right _ _).trans hk)).2 (F.symm y) hyK
  change Real.sqrt (normSq0S (X.obj (subseq k)).metric (F (F.symm y)) 4
    (metricRm04At (X.obj (subseq k)).metric (F (F.symm y)))) < 1 / s ^ 2 at hnorm
  have hright : F (F.symm y) = y := F.right_inv' hyt
  rw [hright] at hnorm
  let N := normSq0S (X.obj (subseq k)).metric y 4
    (metricRm04At (X.obj (subseq k)).metric y)
  have hN : 0 ≤ N := normSq0S_nonneg _ _ _ _
  have hprod : s ^ 2 * Real.sqrt N < 1 := by
    have ht := mul_lt_mul_of_pos_left hnorm (sq_pos_of_pos hs)
    simpa only [mul_one_div_cancel (ne_of_gt (sq_pos_of_pos hs))] using ht
  have hsq : (s ^ 2 * Real.sqrt N) ^ 2 ≤ (1 : ℝ) ^ 2 :=
    (sq_le_sq₀ (by positivity) zero_le_one).2 hprod.le
  rw [mul_pow, Real.sq_sqrt hN, one_pow] at hsq
  convert hsq using 1
  ring

end Pointed

end DifferentialGeometry.Geometry.Metric.Convergence

end

module

public import DifferentialGeometry.Geometry.Metric.Convergence.SourceCapture
public import DifferentialGeometry.Geometry.Metric.Convergence.PointedEstimates
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.SourceBallCapture
public import DifferentialGeometry.Geometry.Metric.Measure.PartialDiffeomorph

@[expose] public section


set_option autoImplicit false
noncomputable section

open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Convergence

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology BigOperators

universe u uE uH

attribute [local instance] Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

section LocalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance pointedNCLocalMMeasurable : MeasurableSpace M := borel M
private local instance pointedNCLocalMBorel : BorelSpace M := ⟨rfl⟩
private local instance pointedNCLocalNMeasurable : MeasurableSpace N := borel N
private local instance pointedNCLocalNBorel : BorelSpace N := ⟨rfl⟩

omit [CompleteSpace E] in
private theorem pointedNC_image_volume_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (F : PartialDiffeomorph I I M N (∞ : WithTop ℕ∞))
    {A : Set M} (hA : MeasurableSet A) (hsource : A ⊆ F.source)
    {Q : ℝ} (hQ : 0 < Q)
    (hmetric : ∀ x ∈ A, ∀ v : TangentSpace I x,
      h.inner (F x) (mfderiv I I (F : M → N) x v)
        (mfderiv I I (F : M → N) x v) ≤ Q * g.inner x v v) :
    riemannianVolumeMeasure (I := I) (M := N) h ((F : M → N) '' A) ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g A := by
  exact DifferentialGeometry.Geometry.Metric.volume_image_le_of_quadratic_bound g h F hA hsource hQ hmetric

end LocalVolume

section Pointed

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

variable {X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {L : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
  (Φ : PointedRiemannianConvergenceMaps (I := I) X L subseq)

local instance pointedNoncollapsingLimitTopology : TopologicalSpace L.M := L.topology
local instance pointedNoncollapsingLimitCharted : ChartedSpace H L.M := L.charted
local instance pointedNoncollapsingLimitSmooth : IsManifold I ∞ L.M := L.smooth
local instance pointedNoncollapsingLimitC1 : IsManifold I 1 L.M :=
  IsManifold.of_le (I := I) (M := L.M) (n := ∞) (by decide)
local instance pointedNoncollapsingLimitT2 : T2Space L.M := L.t2
local instance pointedNoncollapsingLimitSigma : SigmaCompactSpace L.M := L.sigmaCompact

local instance pointedNoncollapsingSequenceTermTopology (k : ℕ) :
    TopologicalSpace (X.obj k).M := (X.obj k).topology
local instance pointedNoncollapsingSequenceTermCharted (k : ℕ) :
    ChartedSpace H (X.obj k).M := (X.obj k).charted
local instance pointedNoncollapsingSequenceTermSmooth (k : ℕ) :
    IsManifold I ∞ (X.obj k).M := (X.obj k).smooth
local instance pointedNoncollapsingSequenceTermC1 (k : ℕ) :
    IsManifold I 1 (X.obj k).M :=
  IsManifold.of_le (I := I) (M := (X.obj k).M) (n := ∞) (by decide)
local instance pointedNoncollapsingSequenceTermT2 (k : ℕ) :
    T2Space (X.obj k).M := (X.obj k).t2
local instance pointedNoncollapsingSequenceTermSigma (k : ℕ) :
    SigmaCompactSpace (X.obj k).M := (X.obj k).sigmaCompact

local instance pointedNoncollapsingSourceTopology (k : ℕ) :
    TopologicalSpace (MetricSourceDomain (I := I) Φ k) := metricSourceDomainTopology Φ k
local instance pointedNoncollapsingSourceCharted (k : ℕ) :
    ChartedSpace H (MetricSourceDomain (I := I) Φ k) := metricSourceDomainChartedSpace Φ k
local instance pointedNoncollapsingSourceSmooth (k : ℕ) :
    IsManifold I ∞ (MetricSourceDomain (I := I) Φ k) := metric_source_domain_smooth Φ k
local instance pointedNoncollapsingSourceC1 (k : ℕ) :
    IsManifold I 1 (MetricSourceDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricSourceDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedNoncollapsingSourceT2 (k : ℕ) :
    T2Space (MetricSourceDomain (I := I) Φ k) := metric_source_domain_t2 Φ k
local instance pointedNoncollapsingSourceSigma (k : ℕ) :
    SigmaCompactSpace (MetricSourceDomain (I := I) Φ k) :=
  metric_source_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_source Φ k)

local instance pointedNoncollapsingTargetTopology (k : ℕ) :
    TopologicalSpace (MetricTargetDomain (I := I) Φ k) := metricTargetDomainTopology Φ k
local instance pointedNoncollapsingTargetCharted (k : ℕ) :
    ChartedSpace H (MetricTargetDomain (I := I) Φ k) := metricTargetDomainChartedSpace Φ k
local instance pointedNoncollapsingTargetSmooth (k : ℕ) :
    IsManifold I ∞ (MetricTargetDomain (I := I) Φ k) := metric_target_domain_smooth Φ k
local instance pointedNoncollapsingTargetC1 (k : ℕ) :
    IsManifold I 1 (MetricTargetDomain (I := I) Φ k) :=
  IsManifold.of_le (I := I) (M := MetricTargetDomain (I := I) Φ k) (n := ∞) (by decide)
local instance pointedNoncollapsingTargetT2 (k : ℕ) :
    T2Space (MetricTargetDomain (I := I) Φ k) := metric_target_domain_t2 Φ k
local instance pointedNoncollapsingTargetSigma (k : ℕ) :
    SigmaCompactSpace (MetricTargetDomain (I := I) Φ k) :=
  metric_target_domain_sigma_compact Φ k (PointedRiemannianConvergenceMaps.isSigmaCompact_target Φ k)

variable {Φ}

private local instance pointedNCLimitTangentT2 : T2Space (TangentBundle I L.M) :=
  L.t2TangentBundle
private local instance pointedNCLimitMeasurable : MeasurableSpace L.M := borel L.M
private local instance pointedNCLimitBorel : BorelSpace L.M := ⟨rfl⟩
private local instance pointedNCApproxMeasurable (k : ℕ) : MeasurableSpace (X.obj k).M :=
  borel (X.obj k).M
private local instance pointedNCApproxBorel (k : ℕ) : BorelSpace (X.obj k).M := ⟨rfl⟩

theorem exists_pointed_buffered_ball_volume_le_at
    (C : MetricConvergenceData Φ)
    (hreference : ∀ k, (C.domain k).referenceMetric = (C.domain k).limitMetric)
    (hcomplete : Compactness.CheegerGromov.Pointed.MetricComplete (I := I) L) (z : L.M)
    {s r epsilon delta : ℝ} (hs : 0 < s) (hepsilon : 0 < epsilon)
    (hbuffer : (1 + epsilon) * s < r) (hdelta : 0 < delta) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      riemannianVolumeMeasure (I := I) (M := (X.obj (subseq k)).M) (X.obj (subseq k)).metric
          (riemannianBallOf (X.obj (subseq k)).metric (Φ.map k z) s) ≤
        ENNReal.ofReal (Real.sqrt ((1 + delta) ^ Module.finrank ℝ E)) *
          riemannianVolumeMeasure (I := I) (M := L.M) L.metric (riemannianBallOf L.metric z r) := by
  obtain ⟨hKcompact, kcap, hkcap⟩ := exists_pointed_inverse_capture_at
    C hreference hcomplete z hs.le hepsilon
  let K := riemannianClosedBallOf L.metric z ((1 + epsilon) * s)
  obtain ⟨kmetric, hkmetric⟩ :=
    exists_pointed_full_ambient_quadratic_control C hreference K hKcompact delta hdelta
  refine ⟨max kcap kmetric, fun k hk => ?_⟩
  let F := Φ.partialDiffeomorph k
  let B := riemannianBallOf (X.obj (subseq k)).metric (Φ.map k z) s
  let A : Set L.M := F.source ∩ (F : L.M → (X.obj (subseq k)).M) ⁻¹' B
  have hcap := hkcap k ((Nat.le_max_left _ _).trans hk)
  have hmetric := (hkmetric k ((Nat.le_max_right _ _).trans hk)).2
  have hBopen : IsOpen B :=
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
      (X.obj (subseq k)).metric (Φ.map k z))
      continuous_const
  have hA : MeasurableSet A :=
    (F.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage F.open_source hBopen).measurableSet
  have hAK : A ⊆ K := by
    intro x hx
    have hxclosed : F x ∈
        riemannianClosedBallOf (X.obj (subseq k)).metric (Φ.map k z) s := by
      change riemannianEDistOf (X.obj (subseq k)).metric (Φ.map k z) (F x) ≤
        ENNReal.ofReal s
      exact hx.2.le
    have hc := (hcap (F x) hxclosed).2
    have hleft : F.symm (F x) = x := F.left_inv' hx.1
    change F.symm (F x) ∈ K at hc
    rwa [hleft] at hc
  have hr : 0 < r := (mul_pos (by linarith : 0 < 1 + epsilon) hs).trans hbuffer
  have hAr : A ⊆ riemannianBallOf L.metric z r := fun x hx =>
    (hAK hx).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).2 hbuffer)
  have himage : (F : L.M → (X.obj (subseq k)).M) '' A = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · intro hy
      have hyclosed : y ∈
          riemannianClosedBallOf (X.obj (subseq k)).metric (Φ.map k z) s := by
        change riemannianEDistOf (X.obj (subseq k)).metric (Φ.map k z) y ≤
          ENNReal.ofReal s
        exact hy.le
      have hyt : y ∈ F.target := (hcap y hyclosed).1
      have hright : F (F.symm y) = y := F.right_inv' hyt
      refine ⟨F.symm y, ⟨F.toPartialEquiv.map_target hyt, ?_⟩, hright⟩
      change F (F.symm y) ∈ B
      simpa only [hright] using hy
  have hquad : ∀ x ∈ A, ∀ v : TangentSpace I x,
      (X.obj (subseq k)).metric.inner (F x)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
          (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) ≤
        (1 + delta) * L.metric.inner x v v := by
    intro x hx v
    have herr := (abs_le.mp (hmetric x (hAK hx) v)).2
    change (X.obj (subseq k)).metric.inner (F x)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v)
        (mfderiv I I (F : L.M → (X.obj (subseq k)).M) x v) -
      L.metric.inner x v v ≤ delta * L.metric.inner x v v at herr
    linarith
  have hv := pointedNC_image_volume_le L.metric (X.obj (subseq k)).metric F
    hA inter_subset_left (by linarith : 0 < 1 + delta) hquad
  rw [himage] at hv
  exact hv.trans (mul_le_mul_right (measure_mono hAr) _)

def MetricNoncollapsed (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (kappa : ℝ) (scales : Set ℝ) : Prop :=
  ∀ x : P.M, ∀ r ∈ scales, 0 < r →
    (∀ y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric x r,
      r ^ 4 * TensorInner.FiberMetric.normSq0S (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric y 4 (metricRm04At P.metric y) ≤ 1) →
    ENNReal.ofReal (kappa * r ^ 3) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M P.metric (riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P.metric x r)

end Pointed

theorem noncollapse_passes_to_limit (X : Compactness.CheegerGromov.Pointed.PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (P : Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (f : ℕ → ℕ) (hf : StrictMono f)
    (F : PointedRiemannianConvergenceMaps X P f) (conv : MetricConvergenceData F)
    (canonical_domains : ∀ k,
      conv.domain k = Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData F k)
    (capture : MetricSourceCapture F) (complete : Compactness.CheegerGromov.Pointed.MetricComplete P)
    {kappa : ℝ} (hkappa : 0 < kappa) (radii : ℕ → ℝ)
    (hradii : Filter.Tendsto radii Filter.atTop Filter.atTop)
    (hsource : ∀ i, MetricNoncollapsed (X.obj i) kappa (Set.Ioc 0 (radii i))) :
    MetricNoncollapsed P kappa Set.univ := by
  intro z r _ hr hcurvature
  let _ := capture
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hn : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hconv : ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ ThreeSpace =
      ENNReal.ofReal (kappa * r ^ 3) := by
    rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hkappa.le, hn]
  have hreference (k : ℕ) : (conv.domain k).referenceMetric = (conv.domain k).limitMetric := by
    rw [canonical_domains k]
    rfl
  let epsilon : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  let s : ℕ → ℝ := fun j => r / (1 + epsilon j) ^ 2
  have hepsilon : Filter.Tendsto epsilon Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hone : Filter.Tendsto (fun j => 1 + epsilon j) Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (𝓝 1)).add hepsilon
  have hs : Filter.Tendsto s Filter.atTop (𝓝 r) := by
    simpa only [s, Pi.div_def, one_pow, div_one] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => r) Filter.atTop (𝓝 r)).div
        (hone.pow 2) (by norm_num : (1 : ℝ) ^ 2 ≠ 0)
  have hreal : Filter.Tendsto (fun j => ENNReal.ofReal (s j)) Filter.atTop
      (𝓝 (ENNReal.ofReal r)) := by
    simpa only [Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs
  have hleft := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal kappa)
    (ENNReal.Tendsto.pow (n := Module.finrank ℝ ThreeSpace) hreal)
    (Or.inr ENNReal.ofReal_ne_top)
  have hsqrt : Filter.Tendsto
      (fun j => Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ ThreeSpace))
      Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_pow, Real.sqrt_one, Function.comp_def] using
      Real.continuous_sqrt.continuousAt.tendsto.comp
        (hone.pow (Module.finrank ℝ ThreeSpace))
  have hcoef : Filter.Tendsto (fun j => ENNReal.ofReal
      (Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ ThreeSpace)))
      Filter.atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa only [_root_.ENNReal.ofReal_one, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt
  have hright : Filter.Tendsto (fun j =>
      ENNReal.ofReal (Real.sqrt ((1 + epsilon j) ^ Module.finrank ℝ ThreeSpace)) *
        riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M P.metric (riemannianBallOf P.metric z r))
      Filter.atTop
      (𝓝 (riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P.M P.metric (riemannianBallOf P.metric z r))) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const hcoef (Or.inl one_ne_zero)
  rw [← hconv]
  refine le_of_tendsto_of_tendsto' hleft hright fun j => ?_
  have he : 0 < epsilon j := by dsimp only [epsilon]; positivity
  have h1 : 0 < 1 + epsilon j := by linarith
  have hsj : 0 < s j := div_pos hr (sq_pos_of_pos h1)
  have hbuffer : (1 + epsilon j) * s j < r := by
    calc
      (1 + epsilon j) * s j = r / (1 + epsilon j) := by
        dsimp only [s]
        field_simp [ne_of_gt h1]
      _ < r := (div_lt_self hr (by linarith))
  obtain ⟨kv, hkv⟩ :=
    exists_pointed_buffered_ball_volume_le_at
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X := X) (L := P) (subseq := f) (Φ := F) conv hreference complete z
      hsj he hbuffer he
  obtain ⟨kc, hkc⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.exists_pointed_ball_curvature_control
      (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (X := X) (L := P) (subseq := f) (Φ := F) conv canonical_domains complete z
      hsj he hbuffer hcurvature
  obtain ⟨krad, hkrad⟩ := Filter.eventually_atTop.mp
    ((hradii.comp hf.tendsto_atTop).eventually (Filter.eventually_ge_atTop (s j)))
  have hnc := hsource (f (max kv (max kc krad))) (F.map (max kv (max kc krad)) z) (s j)
    ⟨hsj, hkrad (max kv (max kc krad))
      (le_trans (le_max_right _ _) (le_max_right _ _))⟩
    hsj
    (hkc (max kv (max kc krad))
      (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hnc' : ENNReal.ofReal kappa * ENNReal.ofReal (s j) ^ Module.finrank ℝ ThreeSpace ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (X.obj (f (max kv (max kc krad)))).M
        (X.obj (f (max kv (max kc krad)))).metric
        (riemannianBallOf (X.obj (f (max kv (max kc krad)))).metric
          (F.map (max kv (max kc krad)) z) (s j)) := by
    rw [← ENNReal.ofReal_pow hsj.le, ← ENNReal.ofReal_mul hkappa.le, hn]
    exact hnc
  exact hnc'.trans (hkv (max kv (max kc krad)) (le_max_left _ _))


end DifferentialGeometry.Geometry.Metric.Convergence

end

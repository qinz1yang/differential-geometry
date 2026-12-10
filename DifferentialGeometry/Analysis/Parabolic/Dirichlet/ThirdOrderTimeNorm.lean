module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.GradientScalarSource
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.HeatGradientScalarSource
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalSecondDerivative
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalSobolevTimeNorm
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

open DifferentialGeometry.Analysis.Elliptic.WithBoundary

@[expose] public section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private theorem chartInverse_eq_ae_of_cutoff
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₁ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω)
    (v : M → ℝ) (f : EuStd → ℝ)
    {η : EuStd → ℝ} (hηone : ∀ z ∈ Ω₁, η z = 1)
    (hv : v =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
      chartPullback I_hs α (fun z => η z * f z)) :
    (fun z => v ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) =ᵐ[volume.restrict Ω₁]
      f := by
  have heq := ae_chartInverse_eq_of_chartPullback q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) hv
  have heq' := heq.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  filter_upwards [heq', ae_restrict_mem hΩ₁.measurableSet] with z hz hzm
  simpa only [hηone z hzm, one_mul] using hz

theorem ae_memWkp_succ_and_memLp_wkpNorm_of_cutoff_gradient
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {m : ℕ}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₁ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω)
    {u : Z → H1ComplDirichlet q} (hu : MemLp u 2 μ)
    (v : Fin (Module.finrank ℝ EuN) → Z → H1ComplDirichlet q)
    {η : EuStd → ℝ} (hηone : ∀ z ∈ Ω₁, η z = 1)
    (hv : ∀ i, ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v i t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α
          (fun z => η z * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z))
    (hW : ∀ i, ∀ᵐ t ∂μ,
      MemWkp m 2
        (fun z => H1ComplDirichletToLp q (v i t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁)
    (hWnorm : ∀ i, MemLp (fun t => (iteratedWeakSobolevNorm m 2
      (fun z => H1ComplDirichletToLp q (v i t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁).toReal) 2 μ) :
    (∀ᵐ t ∂μ, MemWkp (m + 1) 2
      (fun z => H1ComplDirichletToLp q (u t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm (m + 1) 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁).toReal) 2 μ := by
  let uLp : Lp (H1ComplDirichlet q) 2 μ := hu.toLp u
  let U : Lp ℝ 2 (μ.prod (volume.restrict Ω)) :=
    dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) μ uLp
  let W : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)) :=
    fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i uLp
  have hsubΩ : volume.restrict Ω₁ ≤ volume.restrict Ω := Measure.restrict_mono hsub le_rfl
  have hU : MemLp (U : Z × EuStd → ℝ) 2 (μ.prod (volume.restrict Ω₁)) :=
    (Lp.memLp U).mono_measure (Measure.prod_mono le_rfl hsubΩ)
  have heqU : ∀ᵐ t ∂μ, (fun z => U (t, z)) =ᵐ[volume.restrict Ω₁]
      fun z => H1ComplDirichletToLp q (u t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) :=
    ((dirichletLocalSpacetimeLp_coeFn q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) μ uLp).and hu.coeFn_toLp).mono
      fun t h =>
        (h.1.filter_mono (ae_mono hsubΩ)).trans
          (Filter.Eventually.of_forall fun z => congrArg
            (fun w : H1ComplDirichlet q => H1ComplDirichletToLp q w
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) h.2)
  have heqW (i : Fin (Module.finrank ℝ EuN)) :
      ∀ᵐ t ∂μ, (fun z => W i (t, z)) =ᵐ[volume.restrict Ω₁]
      fun z => H1ComplDirichletToLp q (v i t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) :=
    (((dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs μ i uLp).and
        hu.coeFn_toLp).and (hv i)).mono fun t h => by
      have htu : (fun z => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (uLp t) z)
          =ᵐ[volume.restrict Ω₁]
            fun z => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z :=
        Filter.Eventually.of_forall fun z => congrArg
          (fun w : H1ComplDirichlet q => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i w z) h.1.2
      exact (h.1.1.filter_mono (ae_mono hsubΩ)).trans
        (htu.trans (chartInverse_eq_ae_of_cutoff q α hΩ hΩc hΩs hΩ₁ hsub
          (H1ComplDirichletToLp q (v i t))
          (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) hηone h.2).symm)
  have hWmem (i : Fin (Module.finrank ℝ EuN)) :
      ∀ᵐ t ∂μ, MemWkp m 2 (fun z => W i (t, z)) Ω₁ :=
    ((hW i).and (heqW i)).mono fun _ h =>
      (MemWkp_congr_ae (by norm_num) hΩ₁ h.2).mpr h.1
  have hWn (i : Fin (Module.finrank ℝ EuN)) : MemLp (fun t => (iteratedWeakSobolevNorm m 2
      (fun z => W i (t, z)) Ω₁).toReal) 2 μ := by
    apply (hWnorm i).ae_eq
    exact (heqW i).mono fun _ ht =>
      congrArg ENNReal.toReal (wkpNorm_congr_ae (by norm_num) hΩ₁ ht.symm)
  have hfirst (i : Fin (Module.finrank ℝ EuN)) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => W i (t, z)) (fun z => U (t, z)) Ω₁ :=
    (hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i uLp).mono
      (fun _ ht => DeGiorgi.HasWeakPartialDeriv.restrict hΩ₁ hsub ht)
  obtain ⟨hmem, hnorm⟩ := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials
    hΩ₁ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hU hWmem hWn hfirst
  constructor
  · exact (hmem.and heqU).mono fun _ h =>
      (MemWkp_congr_ae (by norm_num) hΩ₁ h.2).mp h.1
  · apply hnorm.ae_eq
    exact heqU.mono fun _ ht =>
      congrArg ENNReal.toReal (wkpNorm_congr_ae (by norm_num) hΩ₁ ht)

theorem ae_memWkp_three_and_memLp_wkpNorm_of_cutoff_gradient_timeH1
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b c d : ℝ} (hab : a ≤ b) (hreg : Icc a b ⊆ D.regular)
    (hac : a < c) (hdb : d < b)
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₁ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₁ : IsOpen Ω₁) (hΩ₁Ω : closure Ω₁ ⊆ Ω)
    {η : EuStd → ℝ} (hηone : ∀ z ∈ Ω₁, η z = 1)
    {u : ℝ → H1ComplDirichlet q}
    {μ : Measure ℝ} (hμ : μ = volume.restrict (Icc a b))
    (hu : MemLp u 2 (μ.restrict (Icc c d)))
    (v : Fin (Module.finrank ℝ EuN) → Lp (H1ComplDirichlet q) 2 μ)
    (f : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (ℓ β : Fin (Module.finrank ℝ EuN) → Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ)
    (w : Fin (Module.finrank ℝ EuN) → timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a))
    (hrep : ∀ i, ∀ᵐ t ∂μ.restrict (Icc c d),
      (H1ComplDirichletToLp q (v i t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α
          (fun z => η z * dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z))
    (hwmass : ∀ i, ∀ᵐ s ∂timeMeasure (b - a), ∀ z,
      (w i).toFun s z = inner ℝ (H1ComplDirichletToLp q (v i (a + s)))
        (H1ComplDirichletToLp q z))
    (hwderiv : ∀ i, (w i).deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ i (a + s))
    (hpair : ∀ i, ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, ℓ i t (z t) ∂μ) = (∫ t, β i t (z t) ∂μ) -
        ∫ t, (∑ j, ∑ k, ∫ y in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v i t) y *
            (densityOnEuclid q α y * invGramOnEuclid (G.metric t) α j k y) *
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (z t) y) ∂μ)
    (hsource : ∀ i, ∀ z : Lp (H1ComplDirichlet q) 2 μ,
      (∫ t, β i t (z t) ∂μ) = ∫ t, (∫ y in Ω,
        f i (t, y) * H1ComplDirichletToLp q (z t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm y))) ∂μ) :
    (∀ᵐ t ∂μ.restrict (Icc c d),
      MemWkp 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁).toReal)
        2 (μ.restrict (Icc c d)) := by
  cases hμ
  have hW (i) :
      (∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d), MemWkp 2 2
        (fun z => H1ComplDirichletToLp q (v i t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁) ∧
        MemLp (fun t => (iteratedWeakSobolevNorm 2 2
          (fun z => H1ComplDirichletToLp q (v i t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₁).toReal)
          2 ((volume.restrict (Icc a b)).restrict (Icc c d)) := by
    obtain ⟨H, hH, _⟩ := exists_local_dirichlet_second_weak_derivative_of_timeH1_interior
      hG hab hreg q α hΩ hΩc hΩs hac hdb
      (v i) (f i) (ℓ i) (β i) (w i)
      (hwmass i) (hwderiv i) (hpair i) (hsource i) hΩ₁ hΩ₁Ω
    exact ae_memWkp_two_and_memLp_wkpNorm_chartInverse_of_weak_second_partials
      q α hΩ hΩc hΩs hΩ₁ (subset_closure.trans hΩ₁Ω)
      ((Lp.memLp (v i)).mono_measure Measure.restrict_le_self) H hH
  exact ae_memWkp_succ_and_memLp_wkpNorm_of_cutoff_gradient
    q α hΩ hΩc hΩs hΩ₁ (subset_closure.trans hΩ₁Ω) hu (fun i => v i)
    hηone hrep (fun i => (hW i).1) (fun i => (hW i).2)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

noncomputable section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem ae_memWkp_three_and_memLp_wkpNorm_interior_of_heat_timeH1
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I_hs M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D g)
    {T : ℝ} (hT : 0 ≤ T) (hreg : Icc (0 : ℝ) T ⊆ D.regular)
    (q : SmoothRiemannianMetric I_hs M)
    {Cg : ℝ} (hCg : 1 ≤ Cg)
    (hequiv : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M, ∀ w : TangentSpace I_hs x,
      Cg⁻¹ * q.inner x w w ≤ (g t).inner x w w ∧
        (g t).inner x w w ≤ Cg * q.inner x w w)
    (Cv : ℝ≥0∞) (hCv0 : Cv ≠ 0) (hCvtop : Cv ≠ ⊤)
    (hvol : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a ≤ b)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (Integration.Measure.riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((Integration.Measure.chartRestrictionLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2).compLpL 2 (timeMeasure T)) f)
    ∀ Df : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ((timeMeasure T).prod (volume.restrict Ω)),
      (∀ k, ∀ᵐ t ∂timeMeasure T, DeGiorgi.HasWeakPartialDeriv k (fun z => Df k (t, z))
        (fun z => F (t, z)) Ω) →
    (∀ᵐ t ∂volume.restrict (Icc a b),
      MemWkp 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal)
        2 (volume.restrict (Icc a b)) := by
  intro F Df hDf
  classical
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨Ω₁, hΩ₁, hΩ₀₁, hΩ₁Ω, hΩ₁c⟩ :=
    exists_open_between_and_isCompact_closure hΩ₀c hΩ hΩ₀Ω
  have hΩ₁s : closure Ω₁ ⊆
      toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₁Ω.trans (subset_closure.trans hΩs)
  obtain ⟨δ, η, _, _, hη, _, _, hηone, hηs⟩ :=
    exists_smooth_cutoff_with_neighborhood hΩ₀c hΩ₁ hΩ₀₁
  have hηone' : ∀ z ∈ Ω₀, η z = 1 := fun z hz =>
    hηone z (Metric.self_subset_cthickening (closure Ω₀) (subset_closure hz))
  let s₀ := a / 2
  let s₁ := (b + T) / 2
  have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith
  have hs₁ : s₁ < T := by dsimp [s₁]; linarith
  have hs₀a : s₀ < a := by dsimp [s₀]; linarith
  have hbs₁ : b < s₁ := by dsimp [s₁]; linarith
  have hs₀₁ : s₀ < s₁ := lt_of_lt_of_le hs₀a (hab.trans hbs₁.le)
  have hI : Icc s₀ s₁ ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs₀.le hs₁.le
  have htarget : Icc a b ⊆ Icc s₀ s₁ := Icc_subset_Icc hs₀a.le hbs₁.le
  let μ : Measure ℝ := (timeMeasure T).restrict (Icc s₀ s₁)
  let ν : Measure (ℝ × EuStd) := μ.prod (volume.restrict Ω₁)
  have hμ : μ = volume.restrict (Icc s₀ s₁) :=
    timeMeasure_restrict_Icc_eq_volume_restrict_Icc hI
  have hsub : Ω₁ ⊆ Ω := subset_closure.trans hΩ₁Ω
  have hν : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hD (k : Fin (Module.finrank ℝ EuN)) : MemLp (Df k) 2 ν :=
    (Lp.memLp (Df k)).mono_measure hν
  let Df₁ : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν :=
    fun k => (hD k).toLp (Df k)
  have hDf₁ (k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun z => Df₁ k (t, z)) (fun z => F (t, z)) Ω₁ := by
    have hcoe : Df₁ k =ᵐ[ν] Df k := (hD k).coeFn_toLp
    have hsections : ∀ᵐ t ∂μ,
        (fun z => Df₁ k (t, z)) =ᵐ[volume.restrict Ω₁] (fun z => Df k (t, z)) :=
      Measure.ae_ae_of_ae_prod hcoe
    filter_upwards [ae_restrict_of_ae (s := Icc s₀ s₁) (hDf k),
      hsections] with t ht he
    exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₁ hsub ht).congr_ae
      Filter.EventuallyEq.rfl (Filter.EventuallyEq.symm he)
  obtain ⟨H, _, _, B, _, _, hpacket⟩ :=
    exists_timeH1_cutoff_gradient_scalar_source_of_heat_timeH1 hG hT hreg q hCg hequiv Cv
      hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₁ hΩ₁Ω hs₀ hs₁ hs₀₁ u f w hwmass hwderiv
      hη hηs Df₁ hDf₁
  choose v w' ℓ β f' hrep hmass hderiv hweak hβ hpair hf hsource using hpacket
  have h3 :
      (∀ᵐ t ∂μ.restrict (Icc a b),
        MemWkp 3 2
          (fun z => H1ComplDirichletToLp q (u t)
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal)
        2 (μ.restrict (Icc a b)) :=
    ae_memWkp_three_and_memLp_wkpNorm_of_cutoff_gradient_timeH1
    (G := G) hG hs₀₁.le (hI.trans hreg) hs₀a hbs₁ q α hΩ₁ hΩ₁c hΩ₁s
    hΩ₀ hΩ₀₁ hηone' hμ
    ((Lp.memLp u).mono_measure (Measure.restrict_le_self.trans Measure.restrict_le_self))
    v f' ℓ β w'
    (fun i => ae_restrict_of_ae (hrep i)) hmass hderiv hpair hsource
  have hrestrict : μ.restrict (Icc a b) = volume.restrict (Icc a b) := by
    rw [hμ, Measure.restrict_restrict_of_subset htarget]
  exact hrestrict ▸ h3

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end

end

noncomputable section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem IsWeakEvolutionSolution.ae_memWkp_three_and_memLp_wkpNorm_interior
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (ht₀₁ : t₀ ≤ t₁)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    (∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      MemWkp 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal)
        2 (volume.restrict (Icc t₀ t₁)) := by
  classical
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨Ω₁, hΩ₁, hΩ₀₁, hΩ₁Ω, hΩ₁c⟩ :=
    exists_open_between_and_isCompact_closure hΩ₀c hΩ hΩ₀Ω
  have hΩ₁s := hΩ₁Ω.trans (subset_closure.trans hΩs)
  obtain ⟨δ, η, _, _, hη, hηc, _, hηone, hηs⟩ :=
    exists_smooth_cutoff_with_neighborhood hΩ₀c hΩ₁ hΩ₀₁
  have hηone' : ∀ z ∈ Ω₀, η z = 1 := fun z hz =>
    hηone z (Metric.self_subset_cthickening (closure Ω₀) (subset_closure hz))
  let s₀ := t₀ / 2
  let s₁ := (t₁ + T) / 2
  have hs₀ : 0 < s₀ := div_pos ht₀ zero_lt_two
  have hs₁ : s₁ < T := by
    apply (div_lt_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    simpa only [mul_two] using add_lt_add_left ht₁ T
  have hs₀t₀ : s₀ < t₀ := by
    apply (div_lt_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    simpa only [mul_two, add_zero] using add_lt_add_right ht₀ t₀
  have ht₁s₁ : t₁ < s₁ := by
    apply (lt_div_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    simpa only [mul_two] using add_lt_add_right ht₁ t₁
  have hs₀₁ : s₀ < s₁ := lt_of_lt_of_le hs₀t₀ (ht₀₁.trans ht₁s₁.le)
  have hI : Icc s₀ s₁ ⊆ Icc (0 : ℝ) T :=
    Icc_subset_Icc hs₀.le hs₁.le
  have htarget : Icc t₀ t₁ ⊆ Icc s₀ s₁ :=
    Icc_subset_Icc hs₀t₀.le ht₁s₁.le
  let μ := (timeMeasure T).restrict (Icc s₀ s₁)
  have hμ : μ = volume.restrict (Icc s₀ s₁) :=
    timeMeasure_restrict_Icc_eq_volume_restrict_Icc hI
  obtain ⟨H, _, _, B, _, _, hpacket⟩ :=
    hu.exists_timeH1_cutoff_gradient_scalar_source hXcont hacont α hΩ hΩc hΩs
      hXsmooth hs₀ hs₁ hs₀₁ hΩ₁ hΩ₁Ω hη hηc hηs
  choose v w ℓ β f hproperties using hpacket
  have hμtarget : μ.restrict (Icc t₀ t₁) = volume.restrict (Icc t₀ t₁) := by
    rw [hμ, Measure.restrict_restrict_of_subset htarget]
  rw [← hμtarget]
  exact ae_memWkp_three_and_memLp_wkpNorm_of_cutoff_gradient_timeH1
    hG hs₀₁.le (hI.trans hreg) hs₀t₀ ht₁s₁ q α hΩ₁ hΩ₁c hΩ₁s
    hΩ₀ hΩ₀₁ hηone' hμ
    ((Lp.memLp u).mono_measure (Measure.restrict_le_self.trans Measure.restrict_le_self))
    v f ℓ β w
    (fun i => ae_restrict_of_ae (hproperties i).1)
    (fun i => (hproperties i).2.1)
    (fun i => (hproperties i).2.2.1)
    (fun i => (hproperties i).2.2.2.2.2.1)
    (fun i => (hproperties i).2.2.2.2.2.2.2)

theorem IsWeakEvolutionSolution.ae_memWkp_three_interior
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
    {T : ℝ} {hT : 0 ≤ T} {hreg : Icc (0 : ℝ) T ⊆ D.regular}
    {X : ℝ → Cₛ^∞⟮I_hs; EuclideanSpace ℝ (Fin n),
      (TangentSpace I_hs : M → Type _)⟯}
    (hXcont : ContinuousOn
      (fun p : ℝ × M ↦
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle I_hs M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    {a : ℝ → ℝ} (hacont : ContinuousOn a (Icc (0 : ℝ) T))
    {Bx Bv : ℝ}
    {hX : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      (G.metric t).inner x (X t x) (X t x) ≤ Bx}
    {htrace : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M,
      |Integration.Measure.Family.traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (ht₀₁ : t₀ ≤ t₁)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      MemWkp 3 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ :=
  (hu.ae_memWkp_three_and_memLp_wkpNorm_interior hXcont hacont α hΩ hΩc hΩs
    hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω).1

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end

end

module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.HeatFourthWeakDerivative
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakEquationLocal
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.SliceWkp

open DifferentialGeometry.Analysis.Elliptic.WithBoundary

@[expose] public section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary

open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem ae_memWkp_add_two_and_memLp_wkpNorm_chartInverse_of_weak_second_partials
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {m : ℕ}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hsub : Ω₀ ⊆ Ω)
    {v : Z → H1ComplDirichlet q} (hv : MemLp v 2 μ)
    (H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
      Z × EuStd → ℝ)
    (hH : ∀ i k, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀)
    (hHmem : ∀ i j, ∀ᵐ t ∂μ, MemWkp m 2 (fun z => H i j (t, z)) Ω₀)
    (hHnorm : ∀ i j, MemLp (fun t => (iteratedWeakSobolevNorm m 2
      (fun z => H i j (t, z)) Ω₀).toReal) 2 μ) :
    (∀ᵐ t ∂μ, MemWkp (m + 2) 2 (fun z => H1ComplDirichletToLp q (v t)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm (m + 2) 2
        (fun z => H1ComplDirichletToLp q (v t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal) 2 μ := by
  let vLp := hv.toLp v
  let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) μ vLp
  let W := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i vLp
  have hmeasure : μ.prod (volume.restrict Ω₀) ≤ μ.prod (volume.restrict Ω) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp (U : Z × EuStd → ℝ) 2 (μ.prod (volume.restrict Ω₀)) :=
    (Lp.memLp U).mono_measure hmeasure
  have hW : ∀ i, MemLp (W i : Z × EuStd → ℝ) 2 (μ.prod (volume.restrict Ω₀)) :=
    fun i => (Lp.memLp (W i)).mono_measure hmeasure
  have heqU : ∀ᵐ t ∂μ, (fun z => U (t, z)) =ᵐ[volume.restrict Ω₀]
      fun z => H1ComplDirichletToLp q (v t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) := by
    filter_upwards [dirichletLocalSpacetimeLp_coeFn q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) μ vLp, hv.coeFn_toLp] with t ht hvt
    exact (hvt ▸ ht).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have heqW (i) : ∀ᵐ t ∂μ, (fun z => W i (t, z)) =ᵐ[volume.restrict Ω₀]
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) := by
    filter_upwards [dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs μ i vLp,
      hv.coeFn_toLp] with t ht hvt
    exact (hvt ▸ ht).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hsecond (i k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun z => H i k (t, z)) (fun z => W i (t, z)) Ω₀ := by
    filter_upwards [hH i k, heqW i] with t ht he
    exact hasWeakPartialDeriv_congr_ae k he.symm ht
  have hWreg (i) := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) (hW i)
    (hHmem i) (hHnorm i) (hsecond i)
  have hfirst (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => W i (t, z)) (fun z => U (t, z)) Ω₀ :=
    (hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs μ i vLp).mono
      (fun _ ht => DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht)
  obtain ⟨hmem, hnorm⟩ := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hU
    (fun i => (hWreg i).1) (fun i => (hWreg i).2) hfirst
  constructor
  · filter_upwards [hmem, heqU] with t ht he
    exact (MemWkp_congr_ae (by norm_num) hΩ₀ he).mp ht
  · apply hnorm.ae_eq
    filter_upwards [heqU] with t ht
    exact congrArg ENNReal.toReal (wkpNorm_congr_ae (by norm_num) hΩ₀ ht)

theorem ae_memWkp_two_and_memLp_wkpNorm_chartInverse_of_weak_second_partials
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω Ω₀ : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hsub : Ω₀ ⊆ Ω)
    {v : Z → H1ComplDirichlet q} (hv : MemLp v 2 μ)
    (H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 (μ.prod (volume.restrict Ω₀)))
    (hH : ∀ i k, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t)) Ω₀) :
    (∀ᵐ t ∂μ, MemWkp 2 2 (fun z => H1ComplDirichletToLp q (v t)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 2 2
        (fun z => H1ComplDirichletToLp q (v t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal) 2 μ := by
  apply ae_memWkp_add_two_and_memLp_wkpNorm_chartInverse_of_weak_second_partials
    (m := 0) q α hΩ hΩc hΩs hΩ₀ hsub hv (fun i j p => H i j p) hH
  · intro i j
    exact ((Lp.memLp (H i j)).prodMk_left (by norm_num)).mono
      (fun _ ht => (MemWkp_zero _ _ _).mpr ht)
  · intro i j
    simpa only [wkpNorm_zero] using (Lp.memLp (H i j)).eLpNorm_toReal (by norm_num)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

noncomputable section
noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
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

theorem ae_memWkp_four_and_memLp_wkpNorm_interior_of_heat_timeH1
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
    ∀ DDf : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 ((timeMeasure T).prod (volume.restrict Ω)),
      (∀ i j, ∀ᵐ t ∂timeMeasure T, DeGiorgi.HasWeakPartialDeriv j
        (fun z => DDf i j (t, z)) (fun z => Df i (t, z)) Ω) →
    (∀ᵐ t ∂volume.restrict (Icc a b),
      MemWkp 4 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 4 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal)
        2 (volume.restrict (Icc a b)) := by
  intro F Df hDf DDf hDDf
  let μ := (timeMeasure T).restrict (Icc a b)
  have hμ : μ = volume.restrict (Icc a b) :=
    timeMeasure_restrict_Icc_eq_volume_restrict_Icc (Icc_subset_Icc ha.le hb.le)
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨H, hH, _⟩ := exists_local_second_weak_derivative_of_heat_timeH1
    hG hT hreg q hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs
    hΩ₀ hΩ₀c hΩ₀Ω ha hb u f w hwmass hwderiv
  obtain ⟨K, hK⟩ := exists_local_third_weak_derivative_of_heat_timeH1
    hG hT hreg q hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs
    hΩ₀ hΩ₀Ω ha hb hab u f w hwmass hwderiv Df hDf H hH
  obtain ⟨L, hL⟩ := exists_local_fourth_weak_derivative_of_heat_timeH1
    hG hT hreg q hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs
    hΩ₀ hΩ₀Ω ha hb hab u f w hwmass hwderiv Df hDf DDf hDDf H hH K hK
  have hKreg (i j k) := ae_memWkp_one_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) (Lp.memLp (K i j k))
    (fun l => Lp.memLp (L i j k l)) (hL i j k)
  have hHreg (i j) := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) (Lp.memLp (H i j))
    (fun k => (hKreg i j k).1) (fun k => (hKreg i j k).2) (hK i j)
  rw [← hμ]
  exact ae_memWkp_add_two_and_memLp_wkpNorm_chartInverse_of_weak_second_partials
    q α hΩ hΩc hΩs hΩ₀ (subset_closure.trans hΩ₀Ω)
    ((Lp.memLp u).mono_measure Measure.restrict_le_self) (fun i j p => H i j p) hH
    (fun i j => (hHreg i j).1) (fun i j => (hHreg i j).2)

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end

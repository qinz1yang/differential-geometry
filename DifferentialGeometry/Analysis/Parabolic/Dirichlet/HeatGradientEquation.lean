module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.HeatInteriorRegularity
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.HeatWeakEquationChart
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDerivativeProduct
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeWeakDerivativeUniqueness
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakDerivativeWeight
public import DifferentialGeometry.Analysis.Parabolic.WeakEquationDensity
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

open DifferentialGeometry.Analysis.Elliptic.WithBoundary

@[expose] public section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure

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

private theorem exists_local_lp_density_time_deriv_of_heat_divergence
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hsub : Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let x := fun z : EuStd => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((chartRestrictionLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2).compLpL 2 (timeMeasure T)) f)
    let τ := fun p : ℝ × EuStd => (1 / 2 : ℝ) * Family.traceTimeDerivMetric (I := I_hs) g p.1 (x p.2)
    ∀ B : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ univ ×ˢ Ω₀ →
        (∫ p, B p * φ p ∂μ.prod (volume.restrict Ω₀)) =
          -∑ i, ∑ j, ∫ p, A i j p * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂μ.prod (volume.restrict Ω₀)) →
    ∃ R : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      (R =ᵐ[μ.prod (volume.restrict Ω₀)] fun p => B p + ρ p * (τ p * U p + F p)) ∧
      ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω₀)) =
          -(∫ p, R p * φ p ∂μ.prod (volume.restrict Ω₀)) := by
  intro μ ρ U A V x F τ B hB
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  let ν := μ.prod (volume.restrict Ω₀)
  let L := fun p => ρ p * (τ p * U p + F p)
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hρ : MemLp ρ ∞ ν := by
    have h := densityOnEuclid_family_memLp_top (G := G) hG isCompact_Icc hreg α
      hΩ.measurableSet hΩc (hΩs.trans (image_mono interior_subset)) (volume.prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure hmeasure
  have hτ : MemLp τ ∞ ν := by
    have h := traceTimeDerivMetric_comp_chartInverse_memLp_top (G := G) hG isCompact_Icc hreg α
      hΩ.measurableSet hΩc (hΩs.trans (image_mono interior_subset)) (volume.prod volume)
    rw [← Measure.prod_restrict] at h
    exact (h.mono_measure hmeasure).const_mul (1 / 2 : ℝ)
  have hL : MemLp L 2 ν :=
    hρ.fun_mul (r := 2)
      ((hτ.fun_mul (r := 2) ((Lp.memLp U).mono_measure hmeasure)).add
        ((Lp.memLp F).mono_measure hmeasure))
  let R := fun p => B p + L p
  have hR : MemLp R 2 ν := (Lp.memLp B).add hL
  refine ⟨hR.toLp R, hR.coeFn_toLp, ?_⟩
  intro φ hφ hφc hφs
  have hφouter : tsupport φ ⊆ Ioo (0 : ℝ) T ×ˢ Ω :=
    hφs.trans (_root_.Set.prod_mono (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩) hsub)
  have hbase := integral_spacetime_test_divergence_restrict_of_heat_timeH1 q g hG hT hreg hCg hequiv
    Cv hCv0 hCvtop hvol u f w hwmass hwderiv α hΩ hΩc hΩs hΩ₀.measurableSet hsub
    hφ hφc hφouter (hφs.trans (_root_.Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
  change (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
    (∑ i, ∑ j, ∫ p, A i j p * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
      ∂ν) -
      ∫ p, L p * φ p ∂ν at hbase
  have hdiv := hB φ hφ hφc (hφs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have hBφ : Integrable (fun p => B p * φ p) ν :=
    ((Lp.memLp B).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hφ.continuous hφc
  have hLφ : Integrable (fun p => L p * φ p) ν :=
    (hL.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hφ.continuous hφc
  have hRint : (∫ p, (hR.toLp R) p * φ p ∂ν) =
      (∫ p, B p * φ p ∂ν) + ∫ p, L p * φ p ∂ν := by
    calc
      _ = ∫ p, B p * φ p + L p * φ p ∂ν := by
        apply integral_congr_ae
        filter_upwards [hR.coeFn_toLp] with p hp
        rw [hp]
        exact add_mul _ _ _
      _ = _ := integral_add hBφ hLφ
  rw [hRint]
  linarith

theorem exists_local_lp_weak_time_deriv_density_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    ∃ R : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω₀)) =
          -(∫ p, R p * φ p ∂μ.prod (volume.restrict Ω₀)) := by
  intro μ ρ U
  obtain ⟨B, hB⟩ := exists_local_lp_divergence_of_heat_timeH1 hG hT hreg q hCg hequiv
    Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hΩ₀Ω ha hb u f w hwmass hwderiv
  obtain ⟨R, _, hR⟩ := exists_local_lp_density_time_deriv_of_heat_divergence hG hT hreg q
    hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ (subset_closure.trans hΩ₀Ω)
    ha hb u f w hwmass hwderiv B hB
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  let ν := μ.prod (volume.restrict Ω₀)
  let S := Ioo a b ×ˢ Ω₀
  let V := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hV : IsOpen V := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hreg : Icc (0 : ℝ) T ⊆ D.regular := hreg
  have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ V) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ V) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α ((image_mono interior_subset) hp))
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono
      (subset_closure.trans hΩ₀Ω) le_rfl)
  have hρ : MemLp ρ ∞ ν := by
    have hc := hρsmooth.continuousOn
    have h := (hc.mono (Set.prod_mono hreg hΩs)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure hmeasure
  let U' := fun p : ℝ × EuStd => ρ p * U p
  have hU' : MemLp U' 2 ν := hρ.fun_mul (r := 2) ((Lp.memLp U).mono_measure hmeasure)
  have hweak : ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ S →
      (∫ p, (1 : ℝ) * U' p * fderiv ℝ φ p (1, 0) ∂ν) =
        -(∫ p, R p * φ p ∂ν) := by
    intro φ hφ hφc hφs
    simpa only [U', one_mul] using hR φ hφ hφc hφs
  obtain ⟨R₀, _, hR₀⟩ := DifferentialGeometry.Analysis.Sobolev.exists_lp_weak_deriv_of_weighted_identity
    (μ := ν) (S := S) (isOpen_Ioo.prod hΩ₀) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (1, 0) hU' (Lp.memLp R)
    contDiffOn_const (fun p hp => one_ne_zero)
    (memLp_top_of_bound aestronglyMeasurable_const 1
      (Filter.Eventually.of_forall fun p => by simp))
    (by simp) hweak
  exact ⟨R₀, hR₀⟩

theorem exists_local_lp_weak_time_deriv_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    ∃ R : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω₀)) =
          -(∫ p, R p * φ p ∂μ.prod (volume.restrict Ω₀)) := by
  intro μ U
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  let ρ := fun (p : ℝ × EuStd) => densityOnEuclid (I := I_hs) (g p.1) α p.2
  let v : ℝ × EuStd := (1, 0)
  let S := Ioo a b ×ˢ Ω₀
  let ν := μ.prod (volume.restrict Ω₀)
  obtain ⟨R, hR⟩ := exists_local_lp_weak_time_deriv_density_of_heat_timeH1 hG hT hreg q
    hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hΩ₀Ω ha hb u f w hwmass hwderiv
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  let V := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hV : IsOpen V := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hΩV : closure Ω ⊆ V := hΩs
  have hreg₀ : Ioo a b ⊆ D.regular := fun t ht =>
    hreg ⟨le_trans ha.le ht.1.le, le_trans ht.2.le hb.le⟩
  have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ V) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ V) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α
      ((image_mono interior_subset) hp))
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hmeasure
  have hρinv : MemLp (fun p => (ρ p)⁻¹) ∞ ν := by
    have hc := hρsmooth.continuousOn.inv₀ (fun p hp => hρne p hp.2)
    have h := (hc.mono (Set.prod_mono hreg hΩV)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure hmeasure
  have hDρ : MemLp (fun p => fderiv ℝ ρ p v) ∞ ν := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ρ p v) (D.regular ×ˢ V) :=
      (hρsmooth.fderiv_of_isOpen (D.regular_isOpen.prod hV) (by simp)).clm_apply contDiffOn_const
    have h := (hc.continuousOn.mono (Set.prod_mono hreg hΩV)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure hmeasure
  obtain ⟨R₀, _, hR₀⟩ := DifferentialGeometry.Analysis.Sobolev.exists_lp_weak_deriv_of_weighted_identity
    (μ := ν) (S := S) (isOpen_Ioo.prod hΩ₀) (by norm_num : (1 : ℝ≥0∞) ≤ 2) v hU (Lp.memLp R)
    (hρsmooth.mono (Set.prod_mono hreg₀ (hsub.trans (subset_closure.trans hΩV))))
    (fun p hp => hρne p (hsub.trans (subset_closure.trans hΩV) hp.2))
    hρinv (hρinv.fun_mul (r := ∞) hDρ) hR
  exact ⟨R₀, hR₀⟩

private theorem inv_mul_density_source_sub_eq {r b t u f : ℝ} (hr : r ≠ 0) :
    r⁻¹ * (b + r * (t * u + f)) - (r⁻¹ * (t * r)) * u = r⁻¹ * b + f := by
  field_simp [hr]
  ring

theorem weak_time_derivative_eq_source_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hsub : Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((chartRestrictionLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2).compLpL 2 (timeMeasure T)) f)
    ∀ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
      ∀ R : Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) →
      R =ᵐ[ν] fun p => (ρ p)⁻¹ * (∑ i, ∑ j, (A i j p * H i j p +
        fderiv ℝ (fun z => A i j (p.1, z)) p.2 (EuclideanSpace.single j 1) * V i p)) + F p := by
  intro μ ν ρ A U V F H hH R hR
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  obtain ⟨B, hBval, hB⟩ := exists_lp_divergence_localWeakPartial_of_hasWeakPartialDeriv
    hG isCompact_Icc hreg (ae_restrict_mem measurableSet_Icc) q u α hΩ hΩc hΩs
    hΩ₀ hsub (Icc a b) H hH
  obtain ⟨S, hSval, hS⟩ := exists_local_lp_density_time_deriv_of_heat_divergence hG hT hreg q
    hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hsub ha hb u f w hwmass hwderiv B hB
  let W := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hreg₀ : Ioo a b ⊆ D.regular := fun t ht =>
    hreg ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
  have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ W) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ W) : ρ p ≠ 0 :=
    ne_of_gt (densityOnEuclid_pos (g p.1) α ((image_mono interior_subset) hp))
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hmeasure
  have hρinv : MemLp (fun p => (ρ p)⁻¹) ∞ ν := by
    have hc := hρsmooth.continuousOn.inv₀ (fun p hp => hρne p hp.2)
    have h := (hc.mono (_root_.Set.prod_mono hreg hΩs)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure hmeasure
  have hW : IsOpen W := (toEuclidean (E := EuN)).isOpenMap _ isOpen_interior
  have hDρ : MemLp (fun p => fderiv ℝ ρ p (1, 0)) ∞ ν := by
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ ρ p (1, 0)) (D.regular ×ˢ W) :=
      (hρsmooth.fderiv_of_isOpen (D.regular_isOpen.prod hW) (by simp)).clm_apply contDiffOn_const
    have h := (hc.continuousOn.mono (_root_.Set.prod_mono hreg hΩs)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h.mono_measure hmeasure
  let Q := fun p => (ρ p)⁻¹ * B p + F p
  have hQ : MemLp Q 2 ν :=
    (hρinv.fun_mul (r := 2) (Lp.memLp B)).add ((Lp.memLp F).mono_measure hmeasure)
  have hQval : (fun p => (ρ p)⁻¹ * S p - ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p)
      =ᵐ[ν] Q := by
    filter_upwards [hSval, ae_mem_interior_time_prod hΩ₀.measurableSet] with p hp hpmem
    have hz : p.2 ∈ W := hΩs (subset_closure (hsub hpmem.2))
    have hd : fderiv ℝ ρ p (1, 0) = (1 / 2 : ℝ) *
        Family.traceTimeDerivMetric (I := I_hs) g p.1
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) * ρ p :=
      densityOnEuclid_family_fderiv_time_eq (G := G) hG (hreg₀ hpmem.1) α hz
    exact (congrArg₂ (fun s d : ℝ => (ρ p)⁻¹ * s - ((ρ p)⁻¹ * d) * U p) hp hd).trans
      (inv_mul_density_source_sub_eq (hρne p hz))
  obtain ⟨DU, hDUformula, hDUweak⟩ :=
    DifferentialGeometry.Analysis.Sobolev.exists_lp_weak_deriv_of_weighted_identity
      (μ := ν) (S := Ioo a b ×ˢ Ω₀) (isOpen_Ioo.prod hΩ₀)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (1, 0) hU (Lp.memLp S)
      (hρsmooth.mono (_root_.Set.prod_mono hreg₀ (hsub.trans (subset_closure.trans hΩs))))
      (fun p hp => hρne p (hΩs (subset_closure (hsub hp.2))))
      hρinv (hρinv.fun_mul (r := ∞) hDρ) hS
  have hRDU : R = DU := lp_eq_of_weak_time_deriv_integral hΩ₀ (by norm_num) hR hDUweak
  have hRDUae : R =ᵐ[ν] DU :=
    Filter.Eventually.of_forall fun p => congrArg (fun z : Lp ℝ 2 ν => z p) hRDU
  have hRQ : R =ᵐ[ν] Q := (hRDUae.trans hDUformula).trans hQval
  filter_upwards [hRQ, hBval] with p hp hbp
  exact hp.trans (congrArg (fun b : ℝ => (ρ p)⁻¹ * b + F p) hbp)

theorem exists_timeH1_chartInverse_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T) (hab : a < b)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    ∃ v : timeH1 (Lp ℝ 2 (volume.restrict Ω₀)) (b - a),
      ∀ᵐ s ∂timeMeasure (b - a),
        (v.toFun s : EuStd → ℝ) =ᵐ[volume.restrict Ω₀] fun z =>
          H1ComplDirichletToLp q (u (a + s))
            ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) := by
  let μ := volume.restrict (Icc a b)
  have hI : Icc a b ⊆ Icc (0 : ℝ) T :=
    fun t ht => ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hμ : (timeMeasure T).restrict (Icc a b) = μ :=
    Measure.restrict_restrict_of_subset hI
  have hμle : μ ≤ timeMeasure T := by
    rw [← hμ]
    exact Measure.restrict_le_self
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
    (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
  have hmeasure : μ.prod (volume.restrict Ω₀) ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono hμle (Measure.restrict_mono hsub le_rfl)
  have hUmem : MemLp U 2 (μ.prod (volume.restrict Ω₀)) := (Lp.memLp U).mono_measure hmeasure
  let U₀ : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)) := hUmem.toLp U
  have hP : ∀ᵐ t ∂μ, (fun z => U₀ (t, z)) =ᵐ[volume.restrict Ω₀] fun z =>
      H1ComplDirichletToLp q (u t)
        ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)) := by
    filter_upwards [Measure.ae_ae_eq_curry_of_prod hUmem.coeFn_toLp,
      (dirichletLocalSpacetimeLp_coeFn q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u).filter_mono (ae_mono hμle)]
      with t hc hu
    exact hc.trans (hu.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hsource := exists_local_lp_weak_time_deriv_of_heat_timeH1 hG hT hreg q hCg hequiv
    Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hΩ₀Ω ha hb u f w hwmass hwderiv
  dsimp only at hsource
  rw [hμ] at hsource
  obtain ⟨R, hR⟩ := hsource
  have hweak : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ p, U₀ p * fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω₀)) =
      -(∫ p, R p * φ p ∂μ.prod (volume.restrict Ω₀)) := by
    intro φ hφ hφc hφs
    refine (integral_congr_ae ?_).trans (hR φ hφ hφc hφs)
    filter_upwards [hUmem.coeFn_toLp] with p hp
    exact congrArg (fun v => v * fderiv ℝ φ p (1, 0)) hp
  obtain ⟨v, hv⟩ := exists_timeH1_of_spacetime_weak_deriv hab hΩ₀ U₀ R hweak
  have hshift : MeasurePreserving (fun s : ℝ => a + s) (timeMeasure (b - a)) μ := by
    have h := (measurePreserving_add_right volume a).restrict_image_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h
  refine ⟨v, ?_⟩
  filter_upwards [hv, hshift.quasiMeasurePreserving.ae hP] with s hs hUs
  exact hs.1.trans hUs

theorem exists_lp_weak_gradient_commutator_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω₀)
    let x := fun z : EuStd => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((chartRestrictionLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2).compLpL 2 (timeMeasure T)) f)
    let L := fun p => ρ p * ((1 / 2 : ℝ) *
      Family.traceTimeDerivMetric (I := I_hs) g p.1 (x p.2) * U p + F p)
    ∃ R : Lp ℝ 2 ν,
      ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
      (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i k, H i k = H k i) ∧
      ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, (A i j p * H k i p +
            fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) * V i p) *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) +
          (∫ p, L p * fderiv ℝ φ p (0, EuclideanSpace.single k 1) ∂ν) +
          ∫ p, (fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * R p +
            fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single k 1)) p (1, 0) * U p) * φ p ∂ν := by
  intro μ ν x ρ A U V F L
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨H, hH, _⟩ := exists_local_second_weak_derivative_of_heat_timeH1 hG hT hreg q
    hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hΩ₀c hΩ₀Ω ha hb u f w hwmass hwderiv
  obtain ⟨R, hR⟩ := exists_local_lp_weak_time_deriv_of_heat_timeH1 hG hT hreg q
    hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hΩ₀Ω ha hb u f w hwmass hwderiv
  have hHsym (i k) : H i k = H k i := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable (H i k)).measurable
        (Lp.stronglyMeasurable (H k i)).measurable)).mpr
    filter_upwards [hH i k, hH k i, (Lp.memLp (H i k)).prodMk_left (by norm_num),
      (Lp.memLp (H k i)).prodMk_left (by norm_num)] with t hik hki hikLp hkiLp
    have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
    have hi := DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub
      (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t))
    have hk := DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub
      (hasWeakPartialDeriv_dirichletLocalWeakPartialLp q α hΩ hΩc hΩs k (u t))
    exact Sobolev.ae_eq_of_weak_second_deriv_comm hΩ₀
      (ae_restrict_mem hΩ₀.measurableSet) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1)
      hi hk hik hki (hikLp.locallyIntegrable (by norm_num)) (hkiLp.locallyIntegrable (by norm_num))
  refine ⟨R, H, hR, hH, hHsym, ?_⟩
  intro k φ hφ hφc hφs
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : LocallyIntegrable U ν := ((Lp.memLp U).mono_measure hmeasure).locallyIntegrable (by norm_num)
  have hV (i) : LocallyIntegrable (V i) ν :=
    ((Lp.memLp (V i)).mono_measure hmeasure).locallyIntegrable (by norm_num)
  have hfirst (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i (fun z => V i (t,z))
      (fun z => U (t,z)) Ω₀ := by
    filter_upwards [(hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp q α
      hΩ hΩc hΩs (timeMeasure T) i u).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
    exact ht.restrict hΩ₀ hsub
  have hsecond (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H k i (t,z))
      (fun z => V i (t,z)) Ω₀ := by
    have hc := ae_restrict_of_ae (s := Icc a b)
      (dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs (timeMeasure T) i u)
    filter_upwards [hH i k, hc] with t ht hct
    have he : (fun z => V i (t, z)) =ᵐ[volume.restrict Ω₀]
        (fun z => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) z) := by
      exact ae_restrict_of_ae_restrict_of_subset hsub hct
    rw [← hHsym i k]
    exact Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae k he.symm ht
  have hspace : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ p, U p * fderiv ℝ ψ p (0, EuclideanSpace.single k 1) ∂ν) =
        -∫ p, V k p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    exact Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      hU (hV k) k (hfirst k) ψ hψ hψc
      (hψs.trans (Set.prod_mono (subset_univ _) Subset.rfl))
  have hflux (ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN)) :
      ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ p, V ij.1 p * fderiv ℝ ψ p (0, EuclideanSpace.single k 1) ∂ν) =
        -∫ p, H k ij.1 p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    exact Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      (hV ij.1) ((Lp.memLp (H k ij.1)).locallyIntegrable (by norm_num)) k (hsecond ij.1)
      ψ hψ hψc (hψs.trans (Set.prod_mono (subset_univ _) Subset.rfl))
  have hJ : Ioo a b ⊆ D.regular := by
    intro t ht
    exact hreg ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
  have hΩs' := hsub.trans (subset_closure.trans hΩs)
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioo a b ×ˢ Ω₀) :=
    (densityOnEuclid_family_contDiffOn (G := G) hG hJ α).mono
      (Set.prod_mono Subset.rfl (hΩs'.trans (image_mono interior_subset)))
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (Ioo a b ×ˢ Ω₀) :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG hJ α hΩs' i j
  have hbase : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω₀ →
      (∫ p, ρ p * U p * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN), ∫ p,
          A ij.1 ij.2 p * V ij.1 p * fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂ν) -
          ∫ p, L p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    have hb := integral_spacetime_test_divergence_restrict_of_heat_timeH1 q g hG hT hreg hCg hequiv
      Cv hCv0 hCvtop hvol u f w hwmass hwderiv α hΩ hΩc hΩs hΩ₀.measurableSet hsub
      hψ hψc (hψs.trans (_root_.Set.prod_mono (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩) hsub))
      (hψs.trans (_root_.Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    simpa only [Fintype.sum_prod_type] using hb
  have hcomm := Sobolev.integral_weak_deriv_weighted_divergence Finset.univ
    (isOpen_Ioo.prod hΩ₀) (0, EuclideanSpace.single k 1) (1, 0)
    (fun ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN) =>
      (0, EuclideanSpace.single ij.2 1)) hU (hV k)
    ((Lp.memLp R).locallyIntegrable (by norm_num))
    (fun ij _ => hV ij.1) (fun ij _ => (Lp.memLp (H k ij.1)).locallyIntegrable (by norm_num))
    hρ (fun ij _ => hA ij.1 ij.2) hspace hR (fun ij _ => hflux ij) hbase hφ hφc hφs
  simpa only [Fintype.sum_prod_type] using hcomm

theorem exists_lp_weak_gradient_equation_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω₀)
    let x := fun z : EuStd => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((chartRestrictionLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2).compLpL 2 (timeMeasure T)) f)
    let c := fun p => ρ p * ((1 / 2 : ℝ) * Family.traceTimeDerivMetric (I := I_hs) g p.1 (x p.2))
    ∀ Df : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => Df k (t, z))
        (fun z => F (t, z)) Ω₀) →
    ∃ R : Lp ℝ 2 ν,
      ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ Q : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
      (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i k, H i k = H k i) ∧
      (∀ k, Q k =ᵐ[ν] fun p =>
        (c p * V k p + fderiv ℝ c p (0, EuclideanSpace.single k 1) * U p +
          (ρ p * Df k p + fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * F p)) +
        (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) * H i j p +
          fderiv ℝ (fun z => fderiv ℝ (A i j) z (0, EuclideanSpace.single k 1)) p
            (0, EuclideanSpace.single j 1) * V i p)) -
        (fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * R p +
          fderiv ℝ (fun z => fderiv ℝ ρ z (0, EuclideanSpace.single k 1)) p (1, 0) * U p)) ∧
      ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, Q k p * φ p ∂ν := by
  intro μ ν x ρ A U V F c Df hDf
  let L := fun p => ρ p * ((1 / 2 : ℝ) *
    Family.traceTimeDerivMetric (I := I_hs) g p.1 (x p.2) * U p + F p)
  classical
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  obtain ⟨R, H, hR, hH, hHsym, _⟩ := exists_lp_weak_gradient_commutator_of_heat_timeH1
    hG hT hreg q hCg hequiv Cv hCv0 hCvtop hvol α hΩ hΩc hΩs hΩ₀ hΩ₀Ω ha hb
    u f w hwmass hwderiv
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hmeasure
  have hV (i) : MemLp (V i) 2 ν := (Lp.memLp (V i)).mono_measure hmeasure
  have hF : MemLp F 2 ν := (Lp.memLp F).mono_measure hmeasure
  let O := D.regular ×ˢ Ω
  let S := Ioo a b ×ˢ Ω₀
  have hO : IsOpen O := D.regular_isOpen.prod hΩ
  have hS : IsOpen S := isOpen_Ioo.prod hΩ₀
  have hJ : Ioo a b ⊆ D.regular := fun t ht => hreg ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
  have hSO : S ⊆ O := _root_.Set.prod_mono hJ hsub
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ O :=
    (densityOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (subset_closure.trans (hΩs.trans (image_mono interior_subset))))
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) O :=
    weightedInvGramOnEuclid_family_contDiffOn (G := G) hG Subset.rfl α
      (subset_closure.trans hΩs) i j
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) c O := by
    exact hρ.mul (contDiffOn_const.mul (traceTimeDerivMetric_comp_chartInverse_contDiffOn
      (G := G) hG Subset.rfl α (subset_closure.trans hΩs)))
  have hdiff {C : ℝ × EuStd → ℝ} (hC : ContDiffOn ℝ (⊤ : ℕ∞) C O) (v : ℝ × EuStd) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ C p v) O :=
    (hC.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const
  have hlift {C : ℝ × EuStd → ℝ} (hC : ContDiffOn ℝ (⊤ : ℕ∞) C O) : MemLp C ∞ ν := by
    have hb := (hC.continuousOn.mono (_root_.Set.prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hb
    exact hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hfirst (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => V i (t, z)) (fun z => U (t, z)) Ω₀ := by
    filter_upwards [(hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp q α
      hΩ hΩc hΩs (timeMeasure T) i u).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
    exact ht.restrict hΩ₀ hsub
  have hsecond (i j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun z => H i j (t, z)) (fun z => V i (t, z)) Ω₀ := by
    have hc := ae_restrict_of_ae (s := Icc a b)
      (dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs (timeMeasure T) i u)
    filter_upwards [hH i j, hc] with t ht hct
    have he : (fun z => V i (t, z)) =ᵐ[volume.restrict Ω₀]
        dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) :=
      ae_restrict_of_ae_restrict_of_subset hsub hct
    exact Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae j he.symm ht
  have hspace (i) : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S → (∫ p, U p * fderiv ℝ ψ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, V i p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    exact Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      (hU.locallyIntegrable (by norm_num)) ((hV i).locallyIntegrable (by norm_num)) i
      (hfirst i) ψ hψ hψc (hψs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have hflux (i j) : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S → (∫ p, V i p * fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν) =
        -∫ p, H i j p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    exact Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((hV i).locallyIntegrable (by norm_num)) ((Lp.memLp (H i j)).locallyIntegrable (by norm_num)) j
      (hsecond i j) ψ hψ hψc (hψs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have hforcing (i) : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S → (∫ p, F p * fderiv ℝ ψ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, Df i p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    exact Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      (hF.locallyIntegrable (by norm_num)) ((Lp.memLp (Df i)).locallyIntegrable (by norm_num)) i
      (hDf i) ψ hψ hψc (hψs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have hbase : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S → (∫ p, ρ p * U p * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN), ∫ p,
          A ij.1 ij.2 p * V ij.1 p * fderiv ℝ ψ p (0, EuclideanSpace.single ij.2 1) ∂ν) -
          ∫ p, L p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    have hb := integral_spacetime_test_divergence_restrict_of_heat_timeH1 q g hG hT hreg hCg hequiv
      Cv hCv0 hCvtop hvol u f w hwmass hwderiv α hΩ hΩc hΩs hΩ₀.measurableSet hsub
      hψ hψc (hψs.trans (_root_.Set.prod_mono (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩) hsub))
      (hψs.trans (_root_.Set.prod_mono Ioo_subset_Icc_self Subset.rfl))
    simpa only [Fintype.sum_prod_type] using hb
  let DL := fun k p => c p * V k p + fderiv ℝ c p (0, EuclideanSpace.single k 1) * U p +
    (ρ p * Df k p + fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * F p)
  have hDL (k) : MemLp (DL k) 2 ν :=
    (((hlift hc).fun_mul (r := 2) (hV k)).add
      ((hlift (hdiff hc _)).fun_mul (r := 2) hU)).add
        (((hlift hρ).fun_mul (r := 2) (Lp.memLp (Df k))).add
          ((hlift (hdiff hρ _)).fun_mul (r := 2) hF))
  have hLweak (k) : ∀ ψ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ S → (∫ p, L p * fderiv ℝ ψ p (0, EuclideanSpace.single k 1) ∂ν) =
        -∫ p, DL k p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    let v : ℝ × EuStd := (0, EuclideanSpace.single k 1)
    have hleft := Sobolev.integral_weak_product_deriv hS v
      (hU.locallyIntegrable (by norm_num)) ((hV k).locallyIntegrable (by norm_num))
      (hc.mono hSO) (hspace k) hψ hψc hψs
    have hright := Sobolev.integral_weak_product_deriv hS v
      (hF.locallyIntegrable (by norm_num)) ((Lp.memLp (Df k)).locallyIntegrable (by norm_num))
      (hρ.mono hSO) (hforcing k) hψ hψc hψs
    have hint (Y : ℝ × EuStd → ℝ) (hY : MemLp Y 2 ν) : Integrable (fun p => Y p * ψ p) ν :=
      (hY.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hψ.continuous hψc
    have hintd (Y : ℝ × EuStd → ℝ) (hY : MemLp Y 2 ν) :
        Integrable (fun p => Y p * fderiv ℝ ψ p v) ν :=
      (hY.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const) (hψc.fderiv_apply ℝ v)
    have hLsplit : (∫ p, L p * fderiv ℝ ψ p v ∂ν) =
        (∫ p, c p * U p * fderiv ℝ ψ p v ∂ν) +
          ∫ p, ρ p * F p * fderiv ℝ ψ p v ∂ν := by
      rw [← integral_add (hintd _ ((hlift hc).fun_mul (r := 2) hU))
        (hintd _ ((hlift hρ).fun_mul (r := 2) hF))]
      apply integral_congr_ae
      exact Eventually.of_forall fun p => by
        dsimp only [L, c]
        rw [mul_add, ← mul_assoc, add_mul]
    have hDLsplit : (∫ p, DL k p * ψ p ∂ν) =
        (∫ p, (c p * V k p + fderiv ℝ c p v * U p) * ψ p ∂ν) +
          ∫ p, (ρ p * Df k p + fderiv ℝ ρ p v * F p) * ψ p ∂ν := by
      calc
        _ = ∫ p, (c p * V k p + fderiv ℝ c p v * U p) * ψ p +
            (ρ p * Df k p + fderiv ℝ ρ p v * F p) * ψ p ∂ν := by
          apply integral_congr_ae
          exact Eventually.of_forall fun p => add_mul _ _ _
        _ = _ := integral_add
          (hint _ (((hlift hc).fun_mul (r := 2) (hV k)).add
            ((hlift (hdiff hc v)).fun_mul (r := 2) hU)))
          (hint _ (((hlift hρ).fun_mul (r := 2) (Lp.memLp (Df k))).add
            ((hlift (hdiff hρ v)).fun_mul (r := 2) hF)))
    rw [hLsplit, hDLsplit]
    rw [hleft, hright, neg_add]
  have hex (k : Fin (Module.finrank ℝ EuN)) :=
    Sobolev.exists_lp_weak_deriv_weighted_divergence Finset.univ hS (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (0, EuclideanSpace.single k 1) (1, 0)
      (fun ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN) =>
        (0, EuclideanSpace.single ij.2 1)) hU ((hV k).locallyIntegrable (by norm_num))
      (Lp.memLp R) (hDL k) (fun ij _ => hV ij.1)
      (fun ij _ => (Lp.memLp (H k ij.1)).locallyIntegrable (by norm_num))
      (fun ij _ => Lp.memLp (H ij.1 ij.2)) (hρ.mono hSO) (fun ij _ => (hA ij.1 ij.2).mono hSO)
      (fun ij _ => hlift (hdiff (hA ij.1 ij.2) _))
      (fun ij _ => hlift (hdiff (hdiff (hA ij.1 ij.2) _) _))
      (hlift (hdiff hρ _)) (hlift (hdiff (hdiff hρ _) _)) (hspace k) hR
      (fun ij _ => by simpa only [hHsym] using hflux ij.1 k)
      (fun ij _ => hflux ij.1 ij.2) (hLweak k) hbase
  choose Q hQval hQweak using hex
  refine ⟨R, H, Q, hR, hH, hHsym, ?_, ?_⟩
  · intro k
    simpa only [Fintype.sum_prod_type] using hQval k
  · intro k φ hφ hφc hφs
    simpa only [Fintype.sum_prod_type] using hQweak k φ hφ hφc hφs

theorem exists_lp_weak_gradient_equation_fixed_density_of_heat_timeH1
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
      Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) (g t) ≤
        Cv • Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)
    (α : M) {Ω Ω₀ : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {a b : ℝ} (ha : 0 < a) (hb : b < T)
    (u : timeL2 (H1ComplDirichlet q) T)
    (f : timeL2 (Lp ℝ 2 (Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)) T)
    (w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) T)
    (hwmass : ∀ᵐ t ∂timeMeasure T, ∀ z,
      w.toFun t z = inner ℝ (H1ComplDirichletToLp q (u t)) (H1ComplDirichletToLp q z))
    (hwderiv : ∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc (0 : ℝ) T, ∀ z,
      w.deriv t z = dirichletWeakFormCompl (g t) 0 0 0 (by intro x; simp)
        hCg (hequiv t ht) Cv hCv0 hCvtop (hvol t ht) (u t)
        (smoothMulH1ComplDirichlet q (riemannianVolumeDensitySmoothMap (g t) q) z) +
          inner ℝ (f t) (H1ComplDirichletToLp q z)) :
    let μ := (timeMeasure T).restrict (Icc a b)
    let ν := μ.prod (volume.restrict Ω₀)
    let x := fun z : EuStd => (extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z)
    let ρ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) (g p.1) α p.2
    let σ := fun p : ℝ × EuStd => densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) => weightedInvGramOnEuclid (I := I_hs) (g p.1) α i j p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let F := Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (((chartRestrictionLp q α hΩ.measurableSet hΩc
        (hΩs.trans (image_mono interior_subset)) 2).compLpL 2 (timeMeasure T)) f)
    let c := fun p => ρ p * ((1 / 2 : ℝ) * Family.traceTimeDerivMetric (I := I_hs) g p.1 (x p.2))
    ∀ Df : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => Df k (t, z))
        (fun z => F (t, z)) Ω₀) →
    ∃ R : Lp ℝ 2 ν,
      ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ Q : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
      (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i k, H i k = H k i) ∧
      (∀ k, Q k =ᵐ[ν] fun p =>
        (c p * V k p + fderiv ℝ c p (0, EuclideanSpace.single k 1) * U p +
          (ρ p * Df k p + fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * F p)) +
        (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) * H i j p +
          fderiv ℝ (fun z => fderiv ℝ (A i j) z (0, EuclideanSpace.single k 1)) p
            (0, EuclideanSpace.single j 1) * V i p)) -
        (fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * R p +
          fderiv ℝ (fun z => fderiv ℝ ρ z (0, EuclideanSpace.single k 1)) p (1, 0) * U p)) ∧
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, Q k p * φ p ∂ν) ∧
      ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω₀ →
        (∫ p, σ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * Q k p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * V k p)) * φ p ∂ν := by
  intro μ ν x ρ σ r A U V F c Df hDf
  obtain ⟨R, H, Q, hR, hH, hHsym, hQval, hQ⟩ :=
    exists_lp_weak_gradient_equation_of_heat_timeH1 hG hT hreg q hCg hequiv Cv hCv0 hCvtop
      hvol α hΩ hΩc hΩs hΩ₀ hΩ₀Ω ha hb u f w hwmass hwderiv Df hDf
  refine ⟨R, H, Q, hR, hH, hHsym, hQval, hQ, ?_⟩
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ chartTargetEuclid (I := I_hs) α :=
    subset_closure.trans (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hV (k) : MemLp (V k) 2 ν := (Lp.memLp (V k)).mono_measure hmeasure
  have hσmem : MemLp σ ∞ ν := by
    have hs : MemLp (densityOnEuclid (I := I_hs) q α) ∞ (volume.restrict Ω₀) :=
      ((densityOnEuclid_contDiffOn q α).continuousOn.mono (hΩ₀Ω.trans hchart)).memLp_top_of_subset_isCompact
        hΩ₀c hΩ₀.measurableSet subset_closure
    exact hs.comp_snd μ
  have hJ : Ioo a b ⊆ D.regular :=
    fun t ht => hreg ⟨ha.le.trans ht.1.le, ht.2.le.trans hb.le⟩
  intro k φ hφ hφc hφs
  exact integral_fixed_density_eq_of_weighted_identity hG q α isOpen_Ioo hJ hΩ₀
    (hsub.trans hchart) ((hσmem.fun_mul (r := 2) (hV k)).locallyIntegrable (by norm_num))
    ((Lp.memLp (Q k)).locallyIntegrable (by norm_num))
    (fun ψ => ∑ i, ∑ j, ∫ p, A i j p * H k i p *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν) (hQ k) hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

module

public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialSource
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.WeakDensityGradientEquation

@[expose] public section

section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

local instance WeakDensityMixedDerivative.instMeasurableSpaceEuclideanSpaceRealFinFinrank_differentialGeometry : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

private theorem weakDensityMixedDerivative_weightedSum
    {ι : Type*} [Fintype ι] (r f d u : ℝ)
    (a h da : ι → ι → ℝ) (k : ι → ℝ) :
    r * ((∑ i, ∑ j, (a i j * h i j + da i j * k i)) + f - d * u) =
      (∑ i, ∑ j, (r * a i j) * h i j) +
        ((∑ i, ∑ j, (r * da i j) * k i) + (r * f + -(r * d) * u)) := by
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc,
    neg_mul, mul_neg, sub_eq_add_neg, add_assoc]

private theorem weakDensityMixedDerivative_indexedSum
    {ι P V : Type*} [Fintype ι] (ev : V → P → ℝ)
    (r d : P → ℝ) (f u : V) (a da : ι → ι → P → ℝ)
    (h : ι → ι → V) (k : ι → V) (p : P) :
    r p * ((∑ i, ∑ j, (a i j p * ev (h i j) p + da i j p * ev (k i) p)) +
      ev f p - d p * ev u p) =
      ∑ z : (ι × ι) ⊕ ((ι × ι) ⊕ Bool),
        Sum.elim (fun ij p => r p * a ij.1 ij.2 p)
          (Sum.elim (fun ij p => r p * da ij.1 ij.2 p)
            (fun z p => if z then r p else -(r p * d p))) z p *
        ev (Sum.elim (fun ij => h ij.1 ij.2)
          (Sum.elim (fun ij => k ij.1) (fun z => if z then f else u)) z) p := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, Sum.elim_inl,
    Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
  exact weakDensityMixedDerivative_weightedSum (r p) (ev f p) (d p) (ev u p)
    (fun i j => a i j p) (fun i j => ev (h i j) p)
    (fun i j => da i j p) (fun i => ev (k i) p)

omit [NeZero n] in
private theorem weakDensityMixedDerivative_commute
    {a b : ℝ} {Ω : Set EuStd} (hΩ : IsOpen Ω)
    (U R : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K T DR : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (htime : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, U p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (hKtime : ∀ k (φ : ℝ × EuStd → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, K k p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ p, T k p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (hDR : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => DR k (t, x)) (fun x => R (t, x)) Ω) :
    ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => T k (t, x)) (fun x => R (t, x)) Ω := by
  let μ := volume.restrict (Icc a b)
  let ν := μ.prod (volume.restrict Ω)
  have hliftWeak (V W : Lp ℝ 2 ν) (i : Fin (Module.finrank ℝ EuN))
      (hw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun x => W (t, x)) (fun x => V (t, x)) Ω)
      (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ p, V p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, W p * φ p ∂ν :=
    Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp V).locallyIntegrable (by norm_num))
      ((Lp.memLp W).locallyIntegrable (by norm_num)) i hw
      φ hφ hφc (hφs.trans (Set.prod_mono (subset_univ _) Subset.rfl))
  have hmem : ∀ᵐ p ∂ν, p ∈ Ioo a b ×ˢ Ω := by
    have hμ : μ = volume.restrict (Ioo a b) :=
      Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
    change ∀ᵐ p ∂μ.prod (volume.restrict Ω), p ∈ Ioo a b ×ˢ Ω
    rw [hμ]
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod hΩ.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact ⟨ht, hx⟩
  intro k
  have hRwithT (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
      (∫ p, R p * fderiv ℝ φ p (0, EuclideanSpace.single k 1) ∂ν) =
        -∫ p, T k p * φ p ∂ν := by
    have he := Sobolev.integral_weak_deriv_fderiv_comm
      (0, EuclideanSpace.single k 1) (1, 0)
      (hliftWeak U (K k) k (hspatial k)) htime hφ hφc hφs
    exact he.symm.trans (hKtime k φ hφ hφc hφs)
  have heq : DR k = T k := Sobolev.lp_eq_of_weak_deriv_integral
    (isOpen_Ioo.prod hΩ) hmem (by norm_num) (0, EuclideanSpace.single k 1)
    (hliftWeak R (DR k) k (hDR k)) hRwithT
  simpa only [heq] using hDR k

theorem ae_hasWeakPartialDeriv_time_derivative_of_weighted_source
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F R : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K T DF : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (J : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
      Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hsecond : ∀ i k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => H i k (t, x)) (fun x => K i (t, x)) Ω)
    (hthird : ∀ i j k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => J i j k (t, x)) (fun x => H i j (t, x)) Ω)
    (hFspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => DF k (t, x)) (fun x => F (t, x)) Ω)
    (htime : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, U p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ p, R p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (hKtime : ∀ k (φ : ℝ × EuStd → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, K k p * fderiv ℝ φ p (1, 0)
        ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        -∫ p, T k p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (hformula :
      let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
      let A := fun i j (p : ℝ × EuStd) =>
        MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
      R =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)] fun p => (ρ p)⁻¹ *
        ((∑ i, ∑ j, (A i j p * H i j p +
          fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p)) +
            F p - fderiv ℝ ρ p (1, 0) * U p)) :
    ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => T k (t, x)) (fun x => R (t, x)) Ω := by
  classical
  let μ := volume.restrict (Icc a b)
  let ν := μ.prod (volume.restrict Ω)
  let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
  let A := fun i j (p : ℝ × EuStd) =>
    MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
  let DA := fun i j (p : ℝ × EuStd) =>
    fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)
  let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    image_mono interior_subset
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α Subset.rfl i j
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hOt)
  have hρinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (ρ p)⁻¹) (D.regular ×ˢ O) :=
    hρ.inv (fun p hp =>
      (MetricExtension.densityOnEuclid_pos (G.metric p.1) α (hOt hp.2)).ne')
  have hDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (DA i j) (D.regular ×ˢ O) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun t x => A i j (t, x)) D.regular_isOpen.uniqueDiffOn hO
      (hA i j)).clm_apply contDiffOn_const
  have hρt : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p => fderiv ℝ ρ p (1, 0)) (D.regular ×ˢ O) :=
    (hρ.fderiv_of_isOpen (D.regular_isOpen.prod hO) (by simp)).clm_apply contDiffOn_const
  have hlift (f : ℝ × EuStd → ℝ) (hf : ContinuousOn f (D.regular ×ˢ O)) : MemLp f ∞ ν := by
    have hm := (hf.mono (Set.prod_mono hreg hΩs)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm
  let ι := (Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN)) ⊕
    ((Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN)) ⊕ Bool)
  let Y : ι → Lp ℝ 2 ν :=
    Sum.elim (fun ij => H ij.1 ij.2) (Sum.elim (fun ij => K ij.1) (fun z => if z then F else U))
  let DY : ι → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν :=
    Sum.elim (fun ij k => J ij.1 ij.2 k)
      (Sum.elim (fun ij k => H ij.1 k) (fun z k => if z then DF k else K k))
  let B : ι → ℝ × EuStd → ℝ :=
    Sum.elim (fun ij p => (ρ p)⁻¹ * A ij.1 ij.2 p)
      (Sum.elim (fun ij p => (ρ p)⁻¹ * DA ij.1 ij.2 p)
        (fun z p => if z then (ρ p)⁻¹ else -((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0))))
  have hBsmooth (i : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (B i) (D.regular ×ˢ O) := by
    rcases i with ⟨i, j⟩ | (⟨i, j⟩ | z)
    · exact hρinv.mul (hA i j)
    · exact hρinv.mul (hDA i j)
    · cases z
      · exact (hρinv.mul hρt).neg
      · exact hρinv
  have hB (i : ι) : MemLp (B i) ∞ ν := hlift _ (hBsmooth i).continuousOn
  have hDB (i : ι) (k : Fin (Module.finrank ℝ EuN)) :
      MemLp (fun p => fderiv ℝ (fun x => B i (p.1, x)) p.2
        (EuclideanSpace.single k 1)) ∞ ν :=
    hlift _ ((DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun t x => B i (t, x)) D.regular_isOpen.uniqueDiffOn hO
      (hBsmooth i)).clm_apply contDiffOn_const).continuousOn
  have hBslice (i : ι) : ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => B i (t, x)) Ω := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hBsmooth i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨hreg ht, hΩs (subset_closure hx)⟩)
  have hY (i : ι) (k : Fin (Module.finrank ℝ EuN)) :
      ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
        (fun x => DY i k (t, x)) (fun x => Y i (t, x)) Ω := by
    rcases i with ⟨i, j⟩ | (⟨i, j⟩ | z)
    · exact hthird i j k
    · exact hsecond i k
    · cases z
      · exact hspatial k
      · exact hFspatial k
  have hRsum : R =ᵐ[ν] fun p => ∑ i, B i p * Y i p := by
    filter_upwards [hformula] with p hp
    change R p = (ρ p)⁻¹ *
      ((∑ i, ∑ j, (A i j p * H i j p + DA i j p * K i p)) +
        F p - fderiv ℝ ρ p (1, 0) * U p) at hp
    rw [hp]
    exact weakDensityMixedDerivative_indexedSum (fun (V : Lp ℝ 2 ν) p => V p)
      (fun p => (ρ p)⁻¹) (fun p => fderiv ℝ ρ p (1, 0)) F U A DA H K p
  obtain ⟨DR, hDR, _, _, _, _⟩ :=
    Sobolev.Euclidean.exists_lp_spatial_weak_partials_of_ae_eq_finite_sum
      hΩ R Y DY B hB hDB hBslice hY hRsum
  exact weakDensityMixedDerivative_commute hΩ U R K T DR hspatial htime hKtime hDR

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
local instance WeakDensityThirdDerivative.instMeasurableSpaceEuclideanSpaceRealFinFinrank_differentialGeometry : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_third_weak_derivative_of_weighted_weak_equation
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (DF : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => DF k (t, x)) (fun x => F (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ R : Lp ℝ 2 ν,
      ∃ J : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ T : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
        (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv j (fun x => H i j (t, x)) (fun x => K i (t, x)) Ω₀) ∧
        (∀ i j k, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv k (fun x => J i j k (t, x)) (fun x => H i j (t, x)) Ω₀) ∧
        (∀ᵐ t ∂volume.restrict (Icc c d),
          Sobolev.Euclidean.MemWkp 3 2 (fun x => U (t, x)) Ω₀) ∧
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
        (R =ᵐ[ν] fun p => (ρ p)⁻¹ *
          ((∑ i, ∑ j, (A i j p * H i j p +
            fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p)) +
              F p - fderiv ℝ ρ p (1, 0) * U p)) ∧
        ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, K k p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, T k p * φ p ∂ν := by
  intro ν ρ A
  classical
  by_cases hcd : c ≤ d
  swap
  · have hμzero : volume.restrict (Icc c d) = 0 := by
      rw [Icc_eq_empty_of_lt (lt_of_not_ge hcd), Measure.restrict_empty]
    have hνzero : ν = 0 := by
      dsimp only [ν]
      rw [hμzero, Measure.zero_prod]
    refine ⟨(fun _ _ => 0), 0, (fun _ _ _ => 0), (fun _ => 0), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [hμzero, ae_zero, Filter.eventually_bot]
    · intro i j k
      simp only [hμzero, ae_zero, Filter.eventually_bot]
    · simp only [hμzero, ae_zero, Filter.eventually_bot]
    · intro φ hφ hφc hφs
      simp only [hνzero, integral_zero_measure, neg_zero]
    · simp only [Filter.EventuallyEq, hνzero, ae_zero, Filter.eventually_bot]
    · intro k φ hφ hφc hφs
      simp only [hνzero, integral_zero_measure, neg_zero]
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₁ex := hΩ₀c.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hΩ₀Ω)
  choose Ω₁ hΩ₁ hΩ₀₁ hΩ₁Ω using hΩ₁ex
  have hΩ₁c : IsCompact (closure Ω₁) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₁Ω.trans subset_closure)
  have hΩ₁s := hΩ₁Ω.trans (subset_closure.trans hΩs)
  let c₁ := (a + c) / 2
  let d₁ := (d + b) / 2
  have hac₁ : a < c₁ := (lt_div_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    ((mul_two a).trans_lt (add_lt_add_right hac a))
  have hc₁c : c₁ < c := (div_lt_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    ((add_lt_add_left hac c).trans_eq (mul_two c).symm)
  have hdd₁ : d < d₁ := (lt_div_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    ((mul_two d).trans_lt (add_lt_add_right hdb d))
  have hd₁b : d₁ < b := (div_lt_iff₀ (show (0 : ℝ) < 2 from zero_lt_two)).2
    ((add_lt_add_left hdb b).trans_eq (mul_two b).symm)
  have hc₁d₁ : c₁ < d₁ := hc₁c.trans_le (hcd.trans hdd₁.le)
  have hI₁ : Icc c₁ d₁ ⊆ Icc a b := Icc_subset_Icc hac₁.le hd₁b.le
  have hI₀ : Icc c d ⊆ Icc c₁ d₁ := Icc_subset_Icc hc₁c.le hdd₁.le
  have hIoo : Ioo c d ⊆ Ioo c₁ d₁ := fun _ ht => ⟨hc₁c.trans ht.1, ht.2.trans hdd₁⟩
  have hsub₁ : Ω₁ ⊆ Ω := subset_closure.trans hΩ₁Ω
  have hsub₀ : Ω₀ ⊆ Ω₁ := subset_closure.trans hΩ₀₁
  let μ₁ := volume.restrict (Icc c₁ d₁)
  let ν₁ := μ₁.prod (volume.restrict Ω₁)
  have hν₁ : ν₁ ≤ (volume.restrict (Icc a b)).prod (volume.restrict Ω) :=
    Measure.prod_mono (Measure.restrict_mono hI₁ le_rfl) (Measure.restrict_mono hsub₁ le_rfl)
  have hμ₀ : volume.restrict (Icc c d) ≤ μ₁ := Measure.restrict_mono hI₀ le_rfl
  have hν₀ : ν ≤ ν₁ := Measure.prod_mono hμ₀ (Measure.restrict_mono hsub₀ le_rfl)
  have hgrad :=
    exists_local_lp_weak_gradient_equation_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak DF hFspatial
        hac₁ hd₁b hΩ₁ hΩ₁Ω
  choose H₁ R₁ S₁ hH₁ hHcomm hR₁ hRformula hSformula hSeq using hgrad
  have hK₁ (i) : MemLp (K i) 2 ν₁ := (Lp.memLp (K i)).mono_measure hν₁
  let V := fun i => (hK₁ i).toLp (K i)
  have hV (i) : V i =ᵐ[ν₁] K i := (hK₁ i).coeFn_toLp
  have hVweak (i k) : ∀ᵐ t ∂μ₁, DeGiorgi.HasWeakPartialDeriv i
      (fun x => H₁ i k (t, x)) (fun x => V k (t, x)) Ω₁ :=
    ((hHcomm i k).and (Measure.ae_ae_of_ae_prod (hV k))).mono fun t ht =>
      Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae hΩ₁ i
        (Filter.EventuallyEq.symm ht.2) ht.1
  have hVeq (k) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c₁ d₁ ×ˢ Ω₁) :
      (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν₁) =
        (∑ j, ∫ p, (∑ i, A i j p * H₁ i k p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν₁) -
          ∫ p, S₁ k p * φ p ∂ν₁ := by
    calc
      _ = ∫ p, ρ p * K k p * fderiv ℝ φ p (1, 0) ∂ν₁ :=
        integral_congr_ae ((Filter.EventuallyEq.rfl.mul (hV k)).mul Filter.EventuallyEq.rfl)
      _ = _ := hSeq k φ hφ hφc hφs
  have hex (k) := exists_local_lp_time_weak_derivative_of_weighted_weak_equation
    hG hc₁d₁ (hI₁.trans hreg) α hΩ₁ hΩ₁c hΩ₁s
      (V k) (S₁ k) (fun i => H₁ i k) (fun i => hVweak i k) (hVeq k)
      hc₁c hdd₁ hΩ₀ hΩ₀₁
  let J₁ := fun k => (hex k).choose
  let T := fun k => (hex k).choose_spec.choose
  have hJ₁ (i j k) := (hex i).choose_spec.choose_spec.1 j k
  have hVtwo (k) := (hex k).choose_spec.choose_spec.2.1
  have hT (k) := (hex k).choose_spec.choose_spec.2.2.2
  have hHmem (i j) : MemLp (H₁ i j) 2 ν := (Lp.memLp (H₁ i j)).mono_measure hν₀
  let H := fun i j => (hHmem i j).toLp (H₁ i j)
  have hHrep (i j) : H i j =ᵐ[ν] H₁ i j := (hHmem i j).coeFn_toLp
  have hRmem : MemLp R₁ 2 ν := (Lp.memLp R₁).mono_measure hν₀
  let R := hRmem.toLp R₁
  have hRrep : R =ᵐ[ν] R₁ := hRmem.coeFn_toLp
  let J := fun i j k => J₁ j i k
  have hH (i j) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => K i (t, x)) Ω₀ :=
    (((hH₁ i j).filter_mono (ae_mono hμ₀)).and
      (Measure.ae_ae_of_ae_prod (hHrep i j))).mono fun t ht =>
        (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub₀ ht.1).congr_ae
          Filter.EventuallyEq.rfl (Filter.EventuallyEq.symm ht.2)
  have hJ (i j k) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
      (fun x => J i j k (t, x)) (fun x => H i j (t, x)) Ω₀ :=
    ((hJ₁ j i k).and (Measure.ae_ae_of_ae_prod (hHrep i j))).mono fun t ht =>
      Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae hΩ₀ k
        (Filter.EventuallyEq.symm ht.2) ht.1
  have hV₀ (k) : V k =ᵐ[ν] K k := (hV k).filter_mono (ae_mono hν₀)
  have hKtwo (k) : ∀ᵐ t ∂volume.restrict (Icc c d),
      Sobolev.Euclidean.MemWkp 2 2 (fun x => K k (t, x)) Ω₀ :=
    ((hVtwo k).and (Measure.ae_ae_of_ae_prod (hV₀ k))).mono fun t ht =>
      (Sobolev.Euclidean.MemWkp_congr_ae (by norm_num) hΩ₀ ht.2).mp ht.1
  have hUmem : MemLp U 2 ν := (Lp.memLp U).mono_measure (hν₀.trans hν₁)
  have hfirst (i) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv i
      (fun x => K i (t, x)) (fun x => U (t, x)) Ω₀ :=
    ((hspatial i).filter_mono
      (ae_mono (hμ₀.trans (Measure.restrict_mono hI₁ le_rfl)))).mono fun t ht =>
        DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ (hsub₀.trans hsub₁) ht
  have hUthree : ∀ᵐ t ∂volume.restrict (Icc c d),
      Sobolev.Euclidean.MemWkp 3 2 (fun x => U (t, x)) Ω₀ :=
    ((hUmem.prodMk_left (by norm_num)).and
      ((ae_all_iff.mpr hKtwo).and (ae_all_iff.mpr hfirst))).mono fun t ht =>
        Sobolev.Euclidean.memWkp_succ_of_hasWeakPartialDeriv (by norm_num) hΩ₀
          ht.1 ht.2.1 ht.2.2
  have hrestrict (f ψ : ℝ × EuStd → ℝ) (hs : tsupport ψ ⊆ Icc c d ×ˢ Ω₀) :
      (∫ p, f p * ψ p ∂ν₁) = ∫ p, f p * ψ p ∂ν := by
    dsimp only [ν₁, ν, μ₁]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Icc.prod hΩ₁.measurableSet) (Set.prod_mono hI₀ hsub₀)
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp.2 (hs h)), mul_zero]
  refine ⟨H, R, J, T, hH, hJ, hUthree, ?_, ?_, ?_⟩
  · intro φ hφ hφc hφs
    have hs : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
      hφs.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hd : tsupport (fun p => fderiv ℝ φ p (1, 0)) ⊆ Icc c d ×ˢ Ω₀ :=
      (tsupport_fderiv_apply_subset ℝ (1, 0)).trans hs
    calc
      _ = ∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν₁ :=
        (hrestrict U (fun p => fderiv ℝ φ p (1, 0)) hd).symm
      _ = -∫ p, R₁ p * φ p ∂ν₁ :=
        hR₁ φ hφ hφc (hφs.trans (Set.prod_mono hIoo hsub₀))
      _ = -∫ p, R₁ p * φ p ∂ν := congrArg Neg.neg (hrestrict R₁ φ hs)
      _ = _ := congrArg Neg.neg
        (integral_congr_ae ((Filter.EventuallyEq.symm hRrep).mul Filter.EventuallyEq.rfl))
  · filter_upwards [hRrep, hRformula.filter_mono (ae_mono hν₀),
      ae_all_iff.mpr fun i => ae_all_iff.mpr (hHrep i)] with p hp hformula hHp
    refine hp.trans (hformula.trans ?_)
    apply congrArg (fun z : ℝ => (ρ p)⁻¹ * (z + F p - fderiv ℝ ρ p (1, 0) * U p))
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun z : ℝ => A i j p * z +
        fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p)
        (hHp i j).symm
  · intro k φ hφ hφc hφs
    calc
      _ = ∫ p, V k p * fderiv ℝ φ p (1, 0) ∂ν :=
        integral_congr_ae ((Filter.EventuallyEq.symm (hV₀ k)).mul Filter.EventuallyEq.rfl)
      _ = _ := hT k φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
local instance WeakDensityMixedRegularity.instMeasurableSpaceEuclideanSpaceRealFinFinrank_differentialGeometry : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_mixed_weak_derivative_of_weighted_weak_equation
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (DF : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => DF k (t, x)) (fun x => F (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ R : Lp ℝ 2 ν,
      ∃ J : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ T : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
        (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv j (fun x => H i j (t, x)) (fun x => K i (t, x)) Ω₀) ∧
        (∀ i j k, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv k (fun x => J i j k (t, x)) (fun x => H i j (t, x)) Ω₀) ∧
        (∀ᵐ t ∂volume.restrict (Icc c d),
          Sobolev.Euclidean.MemWkp 3 2 (fun x => U (t, x)) Ω₀) ∧
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
        (R =ᵐ[ν] fun p => (ρ p)⁻¹ *
          ((∑ i, ∑ j, (A i j p * H i j p +
            fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p)) +
              F p - fderiv ℝ ρ p (1, 0) * U p)) ∧
        (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, K k p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, T k p * φ p ∂ν) ∧
        ∀ k, ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
          (fun x => T k (t, x)) (fun x => R (t, x)) Ω₀ := by
  intro ν ρ A
  classical
  obtain ⟨H, R, J, T, hH, hJ, hUthree, hUtime, hRformula, hKtime⟩ :=
    exists_local_lp_third_weak_derivative_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak DF hFspatial hac hdb hΩ₀ hΩ₀Ω
  refine ⟨H, R, J, T, hH, hJ, hUthree, hUtime, hRformula, hKtime, ?_⟩
  let μ := volume.restrict (Icc c d)
  have hI : Icc c d ⊆ Icc a b := fun _ ht => ⟨hac.le.trans ht.1, ht.2.trans hdb.le⟩
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hμ : μ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI le_rfl
  have hν : ν ≤ (volume.restrict (Icc a b)).prod (volume.restrict Ω) :=
    Measure.prod_mono hμ (Measure.restrict_mono hsub le_rfl)
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hUmem : MemLp U 2 ν := (Lp.memLp U).mono_measure hν
  have hFmem : MemLp F 2 ν := (Lp.memLp F).mono_measure hν
  have hKmem (k) : MemLp (K k) 2 ν := (Lp.memLp (K k)).mono_measure hν
  have hDFmem (k) : MemLp (DF k) 2 ν := (Lp.memLp (DF k)).mono_measure hν
  let U₀ := hUmem.toLp U
  let F₀ := hFmem.toLp F
  let K₀ := fun k => (hKmem k).toLp (K k)
  let DF₀ := fun k => (hDFmem k).toLp (DF k)
  have hUrep : U₀ =ᵐ[ν] U := hUmem.coeFn_toLp
  have hFrep : F₀ =ᵐ[ν] F := hFmem.coeFn_toLp
  have hKrep (k) : K₀ k =ᵐ[ν] K k := (hKmem k).coeFn_toLp
  have hDFrep (k) : DF₀ k =ᵐ[ν] DF k := (hDFmem k).coeFn_toLp
  have hspatial₀ (k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => K₀ k (t, x)) (fun x => U₀ (t, x)) Ω₀ := by
    filter_upwards [(hspatial k).filter_mono (ae_mono hμ),
      Measure.ae_ae_of_ae_prod hUrep, Measure.ae_ae_of_ae_prod (hKrep k)] with t ht hu hk
    exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht).congr_ae
      (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hk)
  have hH₀ (i j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => K₀ i (t, x)) Ω₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (hKrep i)] with t ht hk
    exact ht.congr_ae (Filter.EventuallyEq.symm hk) Filter.EventuallyEq.rfl
  have hFspatial₀ (k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => DF₀ k (t, x)) (fun x => F₀ (t, x)) Ω₀ := by
    filter_upwards [(hFspatial k).filter_mono (ae_mono hμ),
      Measure.ae_ae_of_ae_prod hFrep, Measure.ae_ae_of_ae_prod (hDFrep k)] with t ht hf hdf
    exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht).congr_ae
      (Filter.EventuallyEq.symm hf) (Filter.EventuallyEq.symm hdf)
  have hUtime₀ (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, U₀ p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν := by
    calc
      _ = ∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν := by
        exact integral_congr_ae (hUrep.mono fun p hp =>
          congrArg (fun z : ℝ => z * fderiv ℝ φ p (1, 0)) hp)
      _ = _ := hUtime φ hφ hφc hφs
  have hKtime₀ (k) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, K₀ k p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, T k p * φ p ∂ν := by
    calc
      _ = ∫ p, K k p * fderiv ℝ φ p (1, 0) ∂ν := by
        exact integral_congr_ae ((hKrep k).mono fun p hp =>
          congrArg (fun z : ℝ => z * fderiv ℝ φ p (1, 0)) hp)
      _ = _ := hKtime k φ hφ hφc hφs
  have hRformula₀ : R =ᵐ[ν] fun p => (ρ p)⁻¹ *
      ((∑ i, ∑ j, (A i j p * H i j p +
        fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K₀ i p)) +
          F₀ p - fderiv ℝ ρ p (1, 0) * U₀ p) := by
    filter_upwards [hRformula, hUrep, hFrep, ae_all_iff.mpr hKrep] with p hp hu hf hk
    simpa only [hu, hf, hk] using hp
  exact ae_hasWeakPartialDeriv_time_derivative_of_weighted_source
    hG (hI.trans hreg) α hΩ₀ hΩ₀c hΩ₀s U₀ F₀ R K₀ T DF₀ H J
      hspatial₀ hH₀ hJ hFspatial₀ hUtime₀ hKtime₀ hRformula₀

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

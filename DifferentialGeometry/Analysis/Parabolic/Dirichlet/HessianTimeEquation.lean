module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.GradientSourceRegularity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.DifferentiatedEquation
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.CutoffTimeEquation
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.HessianTimeDual

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem IsWeakEvolutionSolution.exists_lp_weak_hessian_equation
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
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)}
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
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let B := fun i (p : ℝ × EuStd) =>
      DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I_hs) α (X p.1) i
        ((toEuclidean (E := EuN)).symm p.2)
    let τ := fun (p : ℝ × EuStd) => traceTimeDerivMetric (I := I_hs) G.metric p.1
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2))
    let C := fun i (p : ℝ × EuStd) => ρ p * B i p
    let C₀ := fun (p : ℝ × EuStd) => ρ p * ((1 / 2 : ℝ) * τ p - a p.1)
    ∃ R : Lp ℝ 2 ν,
      ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ F : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i j, H i j = H j i) ∧
      (∀ k, F k =ᵐ[ν] fun p => ∑ s,
        gradientSourceCoefficient ρ A C C₀ k s p *
          gradientSourceField (fun p => U p) (fun i p => V i p)
            (fun i j p => H i j p) (fun p => R p) k s p) ∧
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F k p * φ p ∂ν) ∧
      ∃ K : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ DR : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ DF : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
        (∀ i j l, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv l
          (fun z => K i j l (t, z)) (fun z => H i j (t, z)) Ω₀) ∧
        (∀ j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
          (fun z => DR j (t, z)) (fun z => R (t, z)) Ω₀) ∧
        (∀ k j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
          (fun z => DF k j (t, z)) (fun z => F k (t, z)) Ω₀) ∧
        (∀ k j, DF k j =ᵐ[ν] fun p => ∑ s,
          (gradientSourceCoefficient ρ A C C₀ k s p *
            gradientSourceField (fun p => V j p) (fun i p => H i j p)
              (fun i l p => K i l j p) (fun p => DR j p) k s p +
            fderiv ℝ (fun x => gradientSourceCoefficient ρ A C C₀ k s (p.1, x)) p.2
              (EuclideanSpace.single j 1) *
              gradientSourceField (fun p => U p) (fun i p => V i p)
                (fun i l p => H i l p) (fun p => R p) k s p)) ∧
        (∀ k, ∀ᵐ t ∂μ, MemWkp 1 2 (fun x => F k (t, x)) Ω₀) ∧
        (∀ k, MemLp (fun t => (iteratedWeakSobolevNorm 1 2
          (fun x => F k (t, x)) Ω₀).toReal) 2 μ) ∧
        (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
          (∫ p, V k p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, DR k p * φ p ∂ν) ∧
        (∀ k i l, K k i l = K k l i) ∧
        ∃ S : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
          (∀ k l, S k l =ᵐ[ν] fun p => DF k l p +
            (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single l 1) * K k i j p +
              fderiv ℝ (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single l 1)) p
                (0, EuclideanSpace.single j 1) * H k i p)) -
            (fderiv ℝ ρ p (0, EuclideanSpace.single l 1) * DR k p +
              fderiv ℝ (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single l 1)) p (1, 0) * V k p)) ∧
          ∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
            (∫ p, ρ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
              (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
                fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, S k l p * φ p ∂ν := by
  intro μ ν ρ A U V B τ C C₀
  classical
  have : IsLocallyFiniteMeasure ν := inferInstance
  obtain ⟨R, H, F, hbase⟩ :=
    hu.exists_lp_weak_gradient_equation_with_source_spatial_derivative hXcont hacont
      α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω
  have hR := hbase.1
  have hH := hbase.2.1
  have hHsym := hbase.2.2.1
  have hFormula := hbase.2.2.2.1
  have hF := hbase.2.2.2.2.1
  obtain ⟨K, DR, DF, hderivatives⟩ := hbase.2.2.2.2.2
  have hK := hderivatives.1
  have hDR := hderivatives.2.1
  have hDF := hderivatives.2.2.1
  have hDFformula := hderivatives.2.2.2.1
  have hFW := hderivatives.2.2.2.2.1
  have hFLp := hderivatives.2.2.2.2.2
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hmeasure
  have hV (i) : MemLp (V i) 2 ν := (Lp.memLp (V i)).mono_measure hmeasure
  have hfirst (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => V i (t, z)) (fun z => U (t, z)) Ω₀ := by
    filter_upwards [(hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp q α
      hΩ hΩc hΩs (timeMeasure T) i u).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
    exact ht.restrict hΩ₀ hsub
  have hsecond (k i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => H k i (t, z)) (fun z => V k (t, z)) Ω₀ := by
    have hc := ae_restrict_of_ae (s := Icc t₀ t₁)
      (dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs (timeMeasure T) k u)
    filter_upwards [hH k i, hc] with t ht hct
    exact hasWeakPartialDeriv_congr_ae i
      (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hsub hct)) ht
  have hspace (i) : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
      (∫ p, U p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, V i p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      (hU.locallyIntegrable (by norm_num)) ((hV i).locallyIntegrable (by norm_num)) i
      (hfirst i) φ hφ hφc (hφs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have htime (k) : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
      (∫ p, V k p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, DR k p * φ p ∂ν := by
    intro φ hφ hφc hφs
    have hc := Sobolev.integral_weak_deriv_fderiv_comm
      (0, EuclideanSpace.single k 1) (1, 0) (hspace k) hR hφ hφc hφs
    exact hc.trans (integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp R).locallyIntegrable (by norm_num))
      ((Lp.memLp (DR k)).locallyIntegrable (by norm_num)) k (hDR k) φ hφ hφc
      (hφs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl)))
  have hKsym (k i l) : K k i l = K k l i := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable (K k i l)).measurable
        (Lp.stronglyMeasurable (K k l i)).measurable)).mpr
    filter_upwards [hH k i, hH k l, hK k i l, hK k l i,
      (Lp.memLp (K k i l)).prodMk_left (by norm_num),
      (Lp.memLp (K k l i)).prodMk_left (by norm_num)] with t hi hl hil hli hilLp hliLp
    exact Sobolev.ae_eq_of_weak_second_deriv_comm hΩ₀ (ae_restrict_mem hΩ₀.measurableSet)
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) hi hl hil hli
      (hilLp.locallyIntegrable (by norm_num)) (hliLp.locallyIntegrable (by norm_num))
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (subset_closure.trans (hΩs.trans (image_mono interior_subset))))
  have hAall (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ Ω) :=
    Dirichlet.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩs) i j
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  have hlift (f : ℝ × EuStd → ℝ) (hc : ContinuousOn f (D.regular ×ˢ Ω)) : MemLp f ∞ ν := by
    have hb := (hc.mono (_root_.Set.prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hb
    exact hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hPO : Ioo t₀ t₁ ×ˢ Ω₀ ⊆ D.regular ×ˢ Ω :=
    _root_.Set.prod_mono (fun t ht => hreg ⟨ht₀.le.trans ht.1.le, ht.2.le.trans ht₁.le⟩) hsub
  have hHint (k i) : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
      (∫ p, V k p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, H k i p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((hV k).locallyIntegrable (by norm_num))
      ((Lp.memLp (H k i)).locallyIntegrable (by norm_num)) i (hsecond k i) φ hφ hφc
      (hφs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have hKint (k i j) : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
      (∫ p, H k i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) =
        -∫ p, K k i j p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp (H k i)).locallyIntegrable (by norm_num))
      ((Lp.memLp (K k i j)).locallyIntegrable (by norm_num)) j (hK k i j) φ hφ hφc
      (hφs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  have hDFint (k l) : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
      (∫ p, F k p * fderiv ℝ φ p (0, EuclideanSpace.single l 1) ∂ν) =
        -∫ p, DF k l p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      ((Lp.memLp (F k)).locallyIntegrable (by norm_num))
      ((Lp.memLp (DF k l)).locallyIntegrable (by norm_num)) l (hDF k l) φ hφ hφc
      (hφs.trans (_root_.Set.prod_mono (subset_univ _) Subset.rfl))
  choose S hSformula hS using fun k l => by
    have hDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => fderiv ℝ (A i j) p (0, EuclideanSpace.single l 1))
        (D.regular ×ˢ Ω) :=
      ((hAall i j).fderiv_of_isOpen (D.regular_isOpen.prod hΩ) (by simp)).clm_apply
        contDiffOn_const
    have hDDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => fderiv ℝ
          (fun y => fderiv ℝ (A i j) y (0, EuclideanSpace.single l 1)) p
            (0, EuclideanSpace.single j 1)) (D.regular ×ˢ Ω) :=
      ((hDA i j).fderiv_of_isOpen (D.regular_isOpen.prod hΩ) (by simp)).clm_apply
        contDiffOn_const
    have hDρ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => fderiv ℝ ρ p (0, EuclideanSpace.single l 1)) (D.regular ×ˢ Ω) :=
      (hρall.fderiv_of_isOpen (D.regular_isOpen.prod hΩ) (by simp)).clm_apply
        contDiffOn_const
    have hTDρ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p => fderiv ℝ
          (fun y => fderiv ℝ ρ y (0, EuclideanSpace.single l 1)) p (1, 0))
        (D.regular ×ˢ Ω) :=
      (hDρ.fderiv_of_isOpen (D.regular_isOpen.prod hΩ) (by simp)).clm_apply
        contDiffOn_const
    exact exists_lp_differentiated_equation
      (isOpen_Ioo.prod hΩ₀) hPO hρall hAall
      (hV k) (H k) (K k) (DR k) (F k) (DF k) (hHint k) (hKint k) (htime k)
      (hDFint k) l
      (fun i j => hlift _ (hDA i j).continuousOn)
      (fun i j => hlift _ (hDDA i j).continuousOn)
      (hlift _ hDρ.continuousOn) (hlift _ hTDρ.continuousOn) (hF k)
  refine ⟨R, H, F, hR, hH, hHsym, hFormula, hF, K, DR, DF, hK, hDR, hDF,
    hDFformula, hFW, hFLp, htime, hKsym, S, hSformula, ?_⟩
  intro k l φ hφ hφc hφs
  simpa only [hKsym k _ l] using hS k l φ hφ hφc hφs

theorem IsWeakEvolutionSolution.exists_lp_weak_hessian_equation_fixed_density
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
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)}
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
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ K : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ S : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i j, H i j = H j i) ∧
      (∀ i j l, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv l
        (fun z => K i j l (t, z)) (fun z => H i j (t, z)) Ω₀) ∧
      (∀ k i l, K k i l = K k l i) ∧
      (∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, S k l p * φ p ∂ν) ∧
      (∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * S k l p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * H k l p)) * φ p ∂ν) := by
  intro μ ν ρ σ r A
  classical
  have hex := hu.exists_lp_weak_hessian_equation hXcont hacont α hΩ hΩc hΩs hXsmooth
      ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω
  obtain ⟨_, H, _, hbase⟩ := hex
  have hH := hbase.2.1
  have hHsym := hbase.2.2.1
  let hKbase := hbase.2.2.2.2.2
  obtain ⟨K, _, _, hderivatives⟩ := hKbase
  have hK := hderivatives.1
  have hKsym := hderivatives.2.2.2.2.2.2.2.1
  let hSbase := hderivatives.2.2.2.2.2.2.2.2
  obtain ⟨S, _, hS⟩ := hSbase
  refine ⟨H, K, S, hH, hHsym, hK, hKsym, hS, ?_⟩
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ Elliptic.chartTargetEuclid (I := I_hs) α :=
    subset_closure.trans (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  have hσmem : MemLp σ ∞ ν := by
    have hs : MemLp (Elliptic.densityOnEuclid (I := I_hs) q α) ∞ (volume.restrict Ω₀) :=
      ((Elliptic.densityOnEuclid_contDiffOn q α).continuousOn.mono
        (hΩ₀Ω.trans hchart)).memLp_top_of_subset_isCompact hΩ₀c hΩ₀.measurableSet subset_closure
    exact hs.comp_snd μ
  have hJ : Ioo t₀ t₁ ⊆ D.regular :=
    fun t ht => hreg ⟨ht₀.le.trans ht.1.le, ht.2.le.trans ht₁.le⟩
  intro k l φ hφ hφc hφs
  exact integral_fixed_density_eq_of_weighted_identity hG q α isOpen_Ioo hJ hΩ₀
    (hsub.trans hchart) ((hσmem.fun_mul (r := 2) (Lp.memLp (H k l))).locallyIntegrable (by norm_num))
    ((Lp.memLp (S k l)).locallyIntegrable (by norm_num))
    (fun ψ => ∑ i, ∑ j, ∫ p, A i j p * K k l i p *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν) (hS k l) hφ hφc hφs

theorem IsWeakEvolutionSolution.exists_lp_cutoff_hessian_source_dual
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
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)}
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
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ K : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ S : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i j, H i j = H j i) ∧
      (∀ i j l, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv l
        (fun z => K i j l (t, z)) (fun z => H i j (t, z)) Ω₀) ∧
      (∀ k i l, K k i l = K k l i) ∧
      (∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, S k l p * φ p ∂ν) ∧
      (∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * S k l p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * H k l p)) * φ p ∂ν) ∧
      let C := fun k l p => (r p)⁻¹ * S k l p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * H k l p)
      let P := fun k l j p => ∑ i, A i j p * K k l i p
      let Q := fun k l j p => ∑ i, (η p.2 / r p) * A i j p * K k l i p
      let B := fun k l p => η p.2 * C k l p -
        ∑ i, ∑ j, A i j p * K k l i p *
          fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      (∀ k l, MemLp (C k l) 2 ν) ∧ (∀ k l j, MemLp (P k l j) 2 ν) ∧
      (∀ k l j, MemLp (Q k l j) 2 ν) ∧ (∀ k l, MemLp (B k l) 2 ν) ∧
      (∀ j, MemLp (fun p => fderiv ℝ (fun z : ℝ × EuStd => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) ∞ ν) ∧
      ∀ k l, ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
        ∀ τ : Lp ℝ 2 μ, ∀ v : H1ComplDirichlet q,
          (∫ t, τ t * ℓ t v ∂μ) =
            (∫ p, τ p.1 * B k l p * H1ComplDirichletToLp q v
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
            ∑ j, ∫ p, τ p.1 * Q k l j p *
              dirichletLocalWeakPartialLp q α hΩ₀
                (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
                (hΩ₀Ω.trans (subset_closure.trans hΩs)) j v p.2 ∂ν := by
  intro μ ν ρ σ r A
  classical
  obtain ⟨H, K, S, hH, hHsym, hK, hKsym, hS, hfixed⟩ :=
    hu.exists_lp_weak_hessian_equation_fixed_density hXcont hacont α hΩ hΩc hΩs
      hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω
  refine ⟨H, K, S, hH, hHsym, hK, hKsym, hS, hfixed, ?_⟩
  intro C P Q B
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ Elliptic.chartTargetEuclid (I := I_hs) α :=
    subset_closure.trans (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hchart)
  have hσall : ContDiffOn ℝ (⊤ : ℕ∞) σ (D.regular ×ˢ Ω) :=
    (Elliptic.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun p hp => hchart hp.2)
  have hσne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : σ p ≠ 0 :=
    (Elliptic.densityOnEuclid_pos q α (hchart hp)).ne'
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : ρ p ≠ 0 :=
    (Elliptic.densityOnEuclid_pos (G.metric p.1) α (hchart hp)).ne'
  have hrall : ContDiffOn ℝ (⊤ : ℕ∞) r (D.regular ×ˢ Ω) :=
    hρall.div hσall (fun p hp => hσne p hp.2)
  have hrne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (hρne p hp.2) (hσne p hp.2)
  have hAall (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ Ω) :=
    Dirichlet.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩs) i j
  have hηall : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuStd => η p.2) (D.regular ×ˢ Ω) :=
    (hη.comp contDiff_snd).contDiffOn
  have hlift (f : ℝ × EuStd → ℝ) (hc : ContinuousOn f (D.regular ×ˢ Ω)) : MemLp f ∞ ν := by
    have hb := (hc.mono (_root_.Set.prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hb
    exact hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hrinv : MemLp (fun p => (r p)⁻¹) ∞ ν := hlift _ (hrall.inv hrne).continuousOn
  have hrt : MemLp (fun p => fderiv ℝ r p (1, 0)) ∞ ν :=
    hlift _ ((hrall.fderiv_of_isOpen (m := (⊤ : ℕ∞)) (D.regular_isOpen.prod hΩ) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hσmem : MemLp σ ∞ ν := hlift _ hσall.continuousOn
  have hηmem : MemLp (fun p : ℝ × EuStd => η p.2) ∞ ν := hlift _ hηall.continuousOn
  have hAmem (i j) : MemLp (A i j) ∞ ν := hlift _ (hAall i j).continuousOn
  have hC (k l) : MemLp (C k l) 2 ν :=
    (hrinv.fun_mul (r := 2) (Lp.memLp (S k l))).sub
      ((hrinv.fun_mul (r := ∞) hrt).fun_mul (r := 2)
        (hσmem.fun_mul (r := 2) (Lp.memLp (H k l))))
  have hP (k l j) : MemLp (P k l j) 2 ν := by
    apply memLp_finsetSum
    intro i _
    exact (hAmem i j).fun_mul (r := 2) (Lp.memLp (K k l i))
  have hQ (k l j) : MemLp (Q k l j) 2 ν := by
    apply memLp_finsetSum
    intro i _
    convert (Lp.memLp (K k l i)).mul (r := 2) ((hAmem i j).mul (r := ∞) (hrinv.mul (r := ∞) hηmem)) using 1
    ext p
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hdηr (j) : MemLp (fun p => fderiv ℝ (fun z : ℝ × EuStd => η z.2 / r z) p
      (0, EuclideanSpace.single j 1)) ∞ ν :=
    hlift _ (((hηall.div hrall hrne).fderiv_of_isOpen (m := (⊤ : ℕ∞)) (D.regular_isOpen.prod hΩ)
      (by simp)).clm_apply contDiffOn_const).continuousOn
  have hB (k l) : MemLp (B k l) 2 ν := by
    apply (hηmem.fun_mul (r := 2) (hC k l)).sub
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact ((hAmem i j).fun_mul (r := 2) (Lp.memLp (K k l i))).fun_mul (r := 2) (hdηr j)
  refine ⟨hC, hP, hQ, hB, hdηr, ?_⟩
  intro k l
  exact exists_lp_chart_source_sub_divergence_dual α hΩ₀ hΩ₀c hΩ₀s (hB k l) (hQ k l)

private theorem integrable_cutoff_product
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f g h : X → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g (∞ : ℝ≥0∞) ν)
    (hh : MemLp h (∞ : ℝ≥0∞) ν) :
    Integrable (fun p => g p * f p * h p) ν := by
  refine Integrable.congr
    (((hf.mul (r := 2) hg).mul (r := 2) hh).integrable (by norm_num)) ?_
  filter_upwards [] with p
  simp only [Pi.mul_apply]
  ring

private theorem integral_matrix_flux
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {ι : Type*} [Fintype ι]
    (A : ι → ι → X → ℝ) (K : ι → Lp ℝ 2 ν) (d : ι → X → ℝ)
    (hA : ∀ i j, MemLp (A i j) (∞ : ℝ≥0∞) ν)
    (hd : ∀ j, MemLp (d j) (∞ : ℝ≥0∞) ν) :
    (∑ j, ∫ p, (∑ i, A i j p * K i p) * d j p ∂ν) =
      ∑ i, ∑ j, ∫ p, A i j p * K i p * d j p ∂ν := by
  classical
  have hin (i j) : Integrable (fun p => A i j p * K i p * d j p) ν :=
    (((hA i j).fun_mul (r := 2) (Lp.memLp (K i))).fun_mul (r := 2)
      (hd j)).integrable (by norm_num)
  have heach (j) : (∫ p, (∑ i, A i j p * K i p) * d j p ∂ν) =
      ∑ i, ∫ p, A i j p * K i p * d j p ∂ν := by
    simp only [Finset.sum_mul]
    exact integral_finsetSum _ (fun i _ => hin i j)
  simp_rw [heach]
  exact Finset.sum_comm

omit [T2Space M] [CompactSpace M] in
private theorem integral_chart_cutoff_tensor_test
    {q : SmoothRiemannianMetric I_hs M}
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {T : ℝ} (hreg : Icc (0 : ℝ) T ⊆ D.regular)
    (α : M) {Ω : Set EuStd} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {t₀ t₁ : ℝ} (ht₀ : 0 ≤ t₀) (ht₁ : t₁ ≤ T)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω₀) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
    ∀ (V : Lp ℝ 2 ν) (K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν) (C : ℝ × EuStd → ℝ),
      let P := fun j p => ∑ i, A i j p * K i p
      let Q := fun j p => ∑ i, (η p.2 / r p) * A i j p * K i p
      let B := fun p => η p.2 * C p - ∑ i, ∑ j, A i j p * K i p *
        fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      MemLp C 2 ν → (∀ j, MemLp (P j) 2 ν) → (∀ j, MemLp (Q j) 2 ν) →
      (∀ j, MemLp (fun p => fderiv ℝ (fun z : ℝ × EuStd => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) ∞ ν) →
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * V p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
              ∫ p, C p * φ p ∂ν) →
      ∀ (z : SmoothScalarDirichlet q) (τ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) τ → HasCompactSupport τ → tsupport τ ⊆ Ioo t₀ t₁ →
        let ψ := fun x => z.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))
        (∫ p, deriv τ p.1 * (η p.2 * (σ p * V p)) * ψ p.2 ∂ν) =
          (∑ j, ∫ p, τ p.1 * Q j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν) -
            ∫ p, τ p.1 * B p * ψ p.2 ∂ν := by
  intro μ ν ρ σ r A V K C P Q B hC hP hQ hdηr hfixed
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart := (show Ω ⊆ closure Ω from subset_closure).trans
    (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hηc : HasCompactSupport η :=
    hΩ₀c.of_isClosed_subset (isClosed_tsupport _) (hηs.trans subset_closure)
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hchart)
  have hσall : ContDiffOn ℝ (⊤ : ℕ∞) σ (D.regular ×ˢ Ω) :=
    (Elliptic.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun p hp => hchart hp.2)
  have hσne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : σ p ≠ 0 :=
    (Elliptic.densityOnEuclid_pos q α (hchart hp)).ne'
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : ρ p ≠ 0 :=
    (Elliptic.densityOnEuclid_pos (G.metric p.1) α (hchart hp)).ne'
  have hrall := hρall.div hσall (fun p hp => hσne p hp.2)
  have hrne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (hρne p hp.2) (hσne p hp.2)
  have hAmem (i j) : MemLp (A i j) (∞ : ℝ≥0∞) ν := by
    have hc := Dirichlet.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩs) i j
    have hb := (hc.continuousOn.mono (_root_.Set.prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hb
    exact hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hSsub : Ioo t₀ t₁ ×ˢ Ω₀ ⊆ D.regular ×ˢ Ω := by
    intro p hp
    exact ⟨hreg ⟨ht₀.trans hp.1.1.le, hp.1.2.le.trans ht₁⟩, hsub hp.2⟩
  have hr := hrall.mono hSsub
  intro z τ hτ hτc hτs ψ
  let U : Set EuStd := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hU : IsOpen U := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hψU : ContDiffOn ℝ (⊤ : ℕ∞) ψ U := by
    apply (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn α z.smooth).comp
      (toEuclidean (E := EuN)).symm.contDiff.contDiffOn
    rintro y ⟨x, hx, rfl⟩
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using interior_subset hx
  have hψ := hψU.mono (subset_closure.trans hΩ₀s)
  have hψmem :=
    (hψU.continuousOn.mono hΩ₀s).memLp_top_of_subset_isCompact
      (μ := volume) hΩ₀c hΩ₀.measurableSet subset_closure
  have hdψmem (j) : MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1)) (∞ : ℝ≥0∞)
      (volume.restrict Ω₀) :=
    ((((hψU.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (g := fun _ => EuclideanSpace.single j 1) contDiffOn_const).continuousOn).mono hΩ₀s).memLp_top_of_subset_isCompact hΩ₀c hΩ₀.measurableSet subset_closure
  have hτmem := hτ.continuous.memLp_top_of_hasCompactSupport hτc μ
  have hηmem :=
    hη.continuous.memLp_top_of_hasCompactSupport hηc (volume.restrict Ω₀)
  have hQeq (j) (p : ℝ × EuStd) : (η p.2 / r p) * P j p = Q j p := by
    simp only [P, Q, Finset.mul_sum, mul_assoc]
  have hBeq (p : ℝ × EuStd) : (η p.2 * C p - ∑ j, P j p * fderiv ℝ
      (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) = B p := by
    simp only [P, B, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hmain (j) : Integrable (fun p => τ p.1 * ((η p.2 / r p) * P j p) *
      fderiv ℝ ψ p.2 (EuclideanSpace.single j 1)) ν := by
    simp_rw [hQeq]
    exact integrable_cutoff_product (hQ j)
      (hτmem.comp_fst (volume.restrict Ω₀)) ((hdψmem j).comp_snd μ)
  have herr (j) : Integrable (fun p => τ p.1 * (P j p * fderiv ℝ
      (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) * ψ p.2) ν :=
    integrable_cutoff_product ((hP j).fun_mul (r := 2) (hdηr j))
      (hτmem.comp_fst (volume.restrict Ω₀)) (hψmem.comp_snd μ)
  have hsource : Integrable (fun p => τ p.1 * (η p.2 * C p) * ψ p.2) ν :=
    integrable_cutoff_product ((hηmem.comp_snd μ).fun_mul (r := 2) hC)
      (hτmem.comp_fst (volume.restrict Ω₀)) (hψmem.comp_snd μ)
  have hmem : ∀ᵐ p ∂ν, p.1 ∈ Icc t₀ t₁ ∧ p.2 ∈ Ω₀ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hΩ₀.measurableSet)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    filter_upwards [ae_restrict_mem hΩ₀.measurableSet] with x hx
    exact ⟨ht, hx⟩
  have hgood : ∀ᵐ p ∂ν, DifferentiableAt ℝ ψ p.2 ∧ DifferentiableAt ℝ r p ∧ r p ≠ 0 := by
    filter_upwards [hmem] with p hp
    have hpS : p ∈ D.regular ×ˢ Ω :=
      ⟨hreg ⟨ht₀.trans hp.1.1, hp.1.2.trans ht₁⟩, hsub hp.2⟩
    exact ⟨(hψ.contDiffAt (hΩ₀.mem_nhds hp.2)).differentiableAt (by simp),
      (hrall.contDiffAt ((D.regular_isOpen.prod hΩ).mem_nhds hpS)).differentiableAt (by simp),
      hrne p hpS⟩
  have hweak : ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
      (∫ p, (σ p * V p) * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * φ p ∂ν := by
    intro φ hφ hφc hφs
    have hφrs : tsupport (fun z => φ z / r z) ⊆ Ioo t₀ t₁ ×ˢ Ω₀ := by
      simpa only [div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := φ) (g := fun z => (r z)⁻¹)).trans hφs
    have hφr : ContDiff ℝ (⊤ : ℕ∞) (fun z => φ z / r z) :=
      (hφ.contDiffOn.div hr (fun p hp => hrne p (hSsub hp))).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hΩ₀) hφrs
    have hφrc : HasCompactSupport (fun z => φ z / r z) := by
      exact hφc.isCompact.of_isClosed_subset (isClosed_tsupport _) (by
        simpa only [div_eq_mul_inv] using
          (tsupport_mul_subset_left (f := φ) (g := fun z => (r z)⁻¹)))
    have hdφ (j) : MemLp (fun p => fderiv ℝ (fun z => φ z / r z) p
        (0, EuclideanSpace.single j 1)) (∞ : ℝ≥0∞) ν :=
      ((hφr.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
        (hφrc.fderiv_apply ℝ (0, EuclideanSpace.single j 1)) ν
    have heq := integral_matrix_flux A K _ hAmem hdφ
    exact (hfixed φ hφ hφc hφs).trans
      (congrArg (fun a : ℝ => a - ∫ p, C p * φ p ∂ν) heq.symm)
  have he := integral_fixed_density_tensor_test (fun j => EuclideanSpace.single j 1)
    hΩ₀ hη hηc hηs hψ hgood hweak hτ hτc hτs hmain herr hsource
  simpa only [hQeq, hBeq] using he

theorem IsWeakEvolutionSolution.exists_timeH1_cutoff_hessian_dual_deriv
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
      |traceTimeDerivMetric (I := I_hs) G.metric t x| ≤ Bv}
    {f₀ : Lp ℝ 2
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q)}
    {u : timeL2 (H1ComplDirichlet q) T}
    (α : M) {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuclideanSpace ℝ (Fin n)) '' interior (extChartAt I_hs α).target)
    (hu : IsWeakEvolutionSolution hG hT hreg X a Bx Bv
      (fun t ht => hX t ⟨ht.1, ht.2.le⟩) htrace f₀ u)
    (hXsmooth : ContMDiffOn (𝓘(ℝ, ℝ).prod I_hs) ((I_hs).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
      (fun p : ℝ × M => Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2))
      (D.regular ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I_hs) α).baseSet))
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T) (ht₀₁ : t₀ < t₁)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηs : tsupport η ⊆ Ω₀) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ K : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ S : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ i j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j (fun z => H i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i j, H i j = H j i) ∧
      (∀ i j l, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv l
        (fun z => K i j l (t, z)) (fun z => H i j (t, z)) Ω₀) ∧
      (∀ k i l, K k i l = K k l i) ∧
      (∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, S k l p * φ p ∂ν) ∧
      (∀ k l (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * H k l p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * K k l i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * S k l p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * H k l p)) * φ p ∂ν) ∧
      let C := fun k l p => (r p)⁻¹ * S k l p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * H k l p)
      let Q := fun k l j p => ∑ i, (η p.2 / r p) * A i j p * K k l i p
      let B := fun k l p => η p.2 * C k l p -
        ∑ i, ∑ j, A i j p * K k l i p *
          fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      (∀ k l j, MemLp (Q k l j) 2 ν) ∧ (∀ k l, MemLp (B k l) 2 ν) ∧
      ∃ v : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Lp (H1ComplDirichlet q) 2 μ,
        (∀ k l, ∀ᵐ t ∂μ,
          (H1ComplDirichletToLp q (v k l t) : M → ℝ) =ᵐ[
            Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I_hs) (M := M) q]
            chartPullback I_hs α (fun z => η z * H k l (t, z))) ∧
        ∀ k l, ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
          ∃ w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (t₁ - t₀),
            (∀ τ : Lp ℝ 2 μ, ∀ z : H1ComplDirichlet q,
              (∫ t, τ t * ℓ t z ∂μ) =
                (∫ p, τ p.1 * B k l p * H1ComplDirichletToLp q z
                  ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
                ∑ j, ∫ p, τ p.1 * Q k l j p *
                  dirichletLocalWeakPartialLp q α hΩ₀
                    (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
                    (hΩ₀Ω.trans (subset_closure.trans hΩs)) j z p.2 ∂ν) ∧
            (∀ᵐ s ∂timeMeasure (t₁ - t₀), ∀ z : H1ComplDirichlet q,
              w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v k l (t₀ + s)))
                (H1ComplDirichletToLp q z)) ∧
            w.deriv =ᵐ[timeMeasure (t₁ - t₀)] (fun s => ℓ (t₀ + s)) ∧
            ∀ ζ : timeH1 (H1ComplDirichlet q) (t₁ - t₀),
              ζ.toFun 0 = 0 → ζ.toFun (t₁ - t₀) = 0 →
              (∫ s, inner ℝ (H1ComplDirichletToLp q (v k l (t₀ + s)))
                (H1ComplDirichletToLp q (ζ.deriv s)) ∂timeMeasure (t₁ - t₀)) +
                (∫ s, ℓ (t₀ + s) (ζ.toFun s) ∂timeMeasure (t₁ - t₀)) = 0 := by
  intro μ ν ρ σ r A
  refine (hu.exists_lp_cutoff_hessian_source_dual hXcont hacont α hΩ hΩc hΩs hXsmooth
    ht₀ ht₁ ht₀₁.le hΩ₀ hΩ₀Ω hη).elim fun H hHK => ?_
  refine hHK.elim fun K hKS => ?_
  refine hKS.elim fun S hdata => ?_
  have hH := hdata.1
  have hfixed := hdata.2.2.2.2.2.1
  refine ⟨H, K, S, hH, hdata.2.1, hdata.2.2.1, hdata.2.2.2.1,
    hdata.2.2.2.2.1, hfixed, ?_⟩
  intro C Q B
  have hsource := hdata.2.2.2.2.2.2
  have hC := hsource.1
  have hP := hsource.2.1
  have hQ := hsource.2.2.1
  have hB := hsource.2.2.2.1
  have hdηr := hsource.2.2.2.2.1
  have hdual := hsource.2.2.2.2.2
  refine (hu.exists_timeH1_cutoff_hessian_mass_dual hXcont hacont
    α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω hη hηs H hH).elim fun v hvmass => ?_
  have hv := hvmass.1
  have hmass := hvmass.2
  refine ⟨hQ, hB, v, hv, ?_⟩
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  intro k l
  refine (hdual k l).elim fun ℓ hℓ => ?_
  refine (hmass k l).elim fun w hw => ?_
  have hd : w.deriv =ᵐ[timeMeasure (t₁ - t₀)] fun s => ℓ (t₀ + s) :=
    deriv_ae_eq_of_cutoff_tensor_identity α hΩ₀ hΩ₀c hΩ₀s hη hηs ht₀₁ μ
      (Measure.restrict_restrict_of_subset (Icc_subset_Icc ht₀.le ht₁.le))
      (H k l) (v k l) w ℓ (Q k l) (B k l) (hv k l) hw hℓ
      (integral_chart_cutoff_tensor_test (q := q) (G := G) (T := T) hG hreg α hΩ hΩc hΩs ht₀.le ht₁.le hΩ₀ hΩ₀Ω
        hη hηs (H k l) (K k l) (C k l) (hC k l) (hP k l) (hQ k l) hdηr (hfixed k l))
  refine ⟨ℓ, w, hℓ, hw, hd, ?_⟩
  intro ζ hζ0 hζ1
  exact integral_timeH1_test_of_mass_dual ht₀₁.le
    ((innerSL ℝ).bilinearComp (H1ComplDirichletToLp q) (H1ComplDirichletToLp q))
    (fun t => v k l t) w (fun t => ℓ t) hw hd ζ hζ0 hζ1

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

module

public import DifferentialGeometry.Analysis.Integration.Lp.SpatialDerivative
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.InteriorRegularity
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientDerivativeBounds
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.SpatialCommutator
public import DifferentialGeometry.Analysis.Parabolic.WeakEquationDensity

public section

section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Integration.Measure.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem potentialCoefficient_family_fderiv_memLp_top
    {D : TimeInterval.RealTimeInterval} {G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {J : Set ℝ} (hJc : IsCompact J) (hJ : J ⊆ D.regular) (α : M)
    {Ω : Set EuclN} (hΩ : MeasurableSet Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := E) '' interior (extChartAt I α).target)
    {a : ℝ → ℝ} (ha : ContinuousOn a J) (v : EuclN) (μ : Measure (ℝ × EuclN)) :
    MemLp (fun p : ℝ × EuclN => fderiv ℝ (fun y =>
      Elliptic.densityOnEuclid (I := I) (G.metric p.1) α y *
        ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I) G.metric p.1
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) - a p.1)) p.2 v)
      ∞ (μ.restrict (J ×ˢ Ω)) := by
  let U := toEuclidean (E := E) '' interior (extChartAt I α).target
  let ρ := fun p : ℝ × EuclN => Elliptic.densityOnEuclid (I := I) (G.metric p.1) α p.2
  let τ := fun p : ℝ × EuclN => traceTimeDerivMetric (I := I) G.metric p.1
    ((extChartAt I α).symm ((toEuclidean (E := E)).symm p.2))
  let Q := fun p : ℝ × EuclN => ρ p * ((1 / 2 : ℝ) * τ p)
  have hU : IsOpen U := (toEuclidean (E := E)).isOpenMap _ isOpen_interior
  have hρ : ContDiffOn ℝ ∞ ρ (D.regular ×ˢ U) :=
    (densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (image_mono interior_subset))
  have hτ : ContDiffOn ℝ ∞ τ (D.regular ×ˢ U) :=
    traceTimeDerivMetric_comp_chartInverse_contDiffOn hG Subset.rfl α Subset.rfl
  have hQ : ContDiffOn ℝ ∞ Q (D.regular ×ˢ U) :=
    hρ.mul ((contDiffOn_const (c := (1 / 2 : ℝ))).mul hτ)
  have hDρ : MemLp (fun p : ℝ × EuclN =>
      fderiv ℝ (fun y => ρ (p.1, y)) p.2 v) ∞ (μ.restrict (J ×ˢ Ω)) :=
    DifferentialGeometry.Analysis.memLp_top_spatial_fderiv_of_contDiffOn
      (E := EuclN) (F := ℝ) (b := ρ) (S := D.regular) (U := U)
      D.regular_isOpen hU (hρ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      hJc hΩ hΩc hJ hΩs v μ
  have hDQ : MemLp (fun p : ℝ × EuclN =>
      fderiv ℝ (fun y => Q (p.1, y)) p.2 v) ∞ (μ.restrict (J ×ˢ Ω)) :=
    DifferentialGeometry.Analysis.memLp_top_spatial_fderiv_of_contDiffOn
      (E := EuclN) (F := ℝ) (b := Q) (S := D.regular) (U := U)
      D.regular_isOpen hU (hQ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))
      hJc hΩ hΩc hJ hΩs v μ
  have haMem : MemLp (fun p : ℝ × EuclN => a p.1) ∞ (μ.restrict (J ×ˢ Ω)) := by
    have hcont : ContinuousOn (fun p : ℝ × EuclN => a p.1) (J ×ˢ closure Ω) :=
      ha.comp continuousOn_fst (fun _ hp => hp.1)
    exact hcont.memLp_top_of_subset_isCompact (hJc.prod hΩc)
      (hJc.measurableSet.prod hΩ) (_root_.Set.prod_mono Subset.rfl subset_closure)
  have hmain : MemLp (fun p : ℝ × EuclN =>
      fderiv ℝ (fun y => Q (p.1, y)) p.2 v -
        a p.1 * fderiv ℝ (fun y => ρ (p.1, y)) p.2 v) ∞
      (μ.restrict (J ×ˢ Ω)) :=
    hDQ.sub (haMem.mul hDρ)
  have heq (p : ℝ × EuclN) (hp : p ∈ J ×ˢ closure Ω) :
      fderiv ℝ (fun y => ρ (p.1, y) * ((1 / 2 : ℝ) * τ (p.1, y) - a p.1)) p.2 v =
        fderiv ℝ (fun y => Q (p.1, y)) p.2 v -
          a p.1 * fderiv ℝ (fun y => ρ (p.1, y)) p.2 v := by
    have hr : ContDiffOn ℝ ∞ (fun y => ρ (p.1, y)) U :=
      hρ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hJ hp.1, hy⟩)
    have hq : ContDiffOn ℝ ∞ (fun y => Q (p.1, y)) U :=
      hQ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨hJ hp.1, hy⟩)
    have hr' := (hr.contDiffAt (hU.mem_nhds (hΩs hp.2))).differentiableAt (by simp)
    have hq' := (hq.contDiffAt (hU.mem_nhds (hΩs hp.2))).differentiableAt (by simp)
    have hf : (fun y => ρ (p.1, y) * ((1 / 2 : ℝ) * τ (p.1, y) - a p.1)) =
        (fun y => Q (p.1, y) - a p.1 * ρ (p.1, y)) := by
      funext y
      dsimp only [Q]
      ring
    rw [hf, fderiv_fun_sub hq' (hr'.const_mul _), fderiv_const_mul hr']
    rfl
  have hmeas : AEStronglyMeasurable (fun p : ℝ × EuclN => fderiv ℝ (fun y =>
      Elliptic.densityOnEuclid (I := I) (G.metric p.1) α y *
        ((1 / 2 : ℝ) * traceTimeDerivMetric (I := I) G.metric p.1
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) - a p.1)) p.2 v)
      (μ.restrict (J ×ˢ Ω)) := by
    apply hmain.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem (hJc.measurableSet.prod hΩ)] with p hp
    exact (heq p ⟨hp.1, subset_closure hp.2⟩).symm
  exact hmain.congr_norm hmeas (by
    filter_upwards [ae_restrict_mem (hJc.measurableSet.prod hΩ)] with p hp
    rw [heq p ⟨hp.1, subset_closure hp.2⟩])

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end

section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

private theorem exists_lp_product_source
    {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (k : Fin d)
    {c u v : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : MemLp c ∞ (μ.prod (volume.restrict Ω)))
    (hDc : MemLp (fun p => fderiv ℝ (fun x => c (p.1, x)) p.2
      (EuclideanSpace.single k 1)) ∞ (μ.prod (volume.restrict Ω)))
    (hs : ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => c (t, x)) Ω)
    (hu : MemLp u 2 (μ.prod (volume.restrict Ω)))
    (hv : MemLp v 2 (μ.prod (volume.restrict Ω)))
    (hw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun x => v (t, x)) (fun x => u (t, x)) Ω) :
    ∃ F : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ univ ×ˢ Ω →
        (∫ p, c p * u p * fderiv ℝ φ p (0, EuclideanSpace.single k 1)
          ∂μ.prod (volume.restrict Ω)) =
          -(∫ p, F p * φ p ∂μ.prod (volume.restrict Ω)) := by
  let U := hu.toLp u
  let V := hv.toLp v
  have hU : U =ᵐ[μ.prod (volume.restrict Ω)] u := hu.coeFn_toLp
  have hV : V =ᵐ[μ.prod (volume.restrict Ω)] v := hv.coeFn_toLp
  have hweak : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => V (t, x)) (fun x => U (t, x)) Ω := by
    filter_upwards [hw, Measure.ae_ae_of_ae_prod hU, Measure.ae_ae_of_ae_prod hV]
      with t ht hut hvt
    intro φ hφ hφc hφs
    calc
      _ = ∫ x in Ω, u (t, x) * fderiv ℝ φ x (EuclideanSpace.single k 1) := by
        apply integral_congr_ae
        filter_upwards [hut] with x hx
        rw [hx]
      _ = -(∫ x in Ω, v (t, x) * φ x) := ht φ hφ hφc hφs
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hvt] with x hx
        rw [hx]
  refine (DifferentialGeometry.Analysis.Sobolev.Euclidean.exists_lp_product_weakPartial
    (by norm_num) hΩ k U V hc hDc hs hweak).elim fun F hFdata => ?_
  obtain ⟨-, hF⟩ := hFdata
  refine ⟨F, ?_⟩
  intro φ hφ hφc hφs
  have heq := DifferentialGeometry.Analysis.Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
    ((hc.fun_mul (r := 2) (Lp.memLp U)).locallyIntegrable (by norm_num))
    ((Lp.memLp F).locallyIntegrable (by norm_num)) k hF φ hφ hφc hφs
  refine (integral_congr_ae ?_).trans heq
  filter_upwards [hU] with p hp
  simp only [hp]

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.Measure.Family

private theorem memLp_restrict_time_product
    {d : ℕ} {T t₀ t₁ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {p : ℝ≥0∞}
    (hf : MemLp f p ((volume.prod volume).restrict (Icc (0 : ℝ) T ×ˢ Ω))) :
    MemLp f p (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω)) := by
  rw [← Measure.prod_restrict] at hf
  exact hf.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)

private theorem contDiffOn_comp_prodMk_const
    {d : ℕ} {J : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (J ×ˢ Ω)) (ht : t ∈ J) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => f (t, x)) Ω :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy => ⟨ht, hy⟩

private theorem memLp_restrict_time_product_of_continuousOn
    {d : ℕ} {T t₀ t₁ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a : ℝ → ℝ}
    (hacont : ContinuousOn a (Icc (0 : ℝ) T)) (hΩc : IsCompact (closure Ω))
    (hΩm : MeasurableSet Ω) :
    MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) => a p.1) ∞
      (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω)) := by
  have hc := hacont.comp continuousOn_fst (fun _ hp => hp.1 : MapsTo Prod.fst
    (Icc (0 : ℝ) T ×ˢ closure Ω) (Icc (0 : ℝ) T))
  exact memLp_restrict_time_product (hc.memLp_top_of_subset_isCompact
    (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩm)
    (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume))

private theorem exists_lp_sum_source
    {d : ℕ} {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (k : Fin d)
    {v : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : ∀ i, MemLp (v i) 2 (μ.prod (volume.restrict Ω)))
    (hv₀ : MemLp v₀ 2 (μ.prod (volume.restrict Ω)))
    (F : Fin d → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (F₀ : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hF : ∀ i (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ univ ×ˢ Ω →
        (∫ p, v i p * fderiv ℝ φ p (0, EuclideanSpace.single k 1)
          ∂μ.prod (volume.restrict Ω)) =
          -(∫ p, F i p * φ p ∂μ.prod (volume.restrict Ω)))
    (hF₀ : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ univ ×ˢ Ω →
        (∫ p, v₀ p * fderiv ℝ φ p (0, EuclideanSpace.single k 1)
          ∂μ.prod (volume.restrict Ω)) =
          -(∫ p, F₀ p * φ p ∂μ.prod (volume.restrict Ω))) :
    ∃ H : Lp ℝ 2 (μ.prod (volume.restrict Ω)),
      ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ univ ×ˢ Ω →
          (∫ p, ((∑ i, v i p) + v₀ p) * fderiv ℝ φ p (0, EuclideanSpace.single k 1)
            ∂μ.prod (volume.restrict Ω)) =
            -(∫ p, H p * φ p ∂μ.prod (volume.restrict Ω)) := by
  classical
  let f := fun p : ℝ × EuclideanSpace ℝ (Fin d) => (∑ i, F i p) + F₀ p
  have hf : MemLp f 2 (μ.prod (volume.restrict Ω)) :=
    (memLp_finsetSum Finset.univ fun i _ => Lp.memLp (F i)).add (Lp.memLp F₀)
  refine ⟨hf.toLp f, ?_⟩
  intro φ hφ hφc hφs
  let dφ := fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
    fderiv ℝ φ p (0, EuclideanSpace.single k 1)
  have hdφ : Continuous dφ :=
    (hφ.continuous_fderiv (by simp : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const
  have hdφc : HasCompactSupport dφ := hφc.fderiv_apply (𝕜 := ℝ) (0, EuclideanSpace.single k 1)
  have hI (i) : Integrable (fun p => v i p * dφ p) (μ.prod (volume.restrict Ω)) :=
    ((hv i).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport hdφ hdφc
  have hI₀ : Integrable (fun p => v₀ p * dφ p) (μ.prod (volume.restrict Ω)) :=
    (hv₀.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport hdφ hdφc
  have hFI (i) : Integrable (fun p => F i p * φ p) (μ.prod (volume.restrict Ω)) :=
    ((Lp.memLp (F i)).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hφ.continuous hφc
  have hFI₀ : Integrable (fun p => F₀ p * φ p) (μ.prod (volume.restrict Ω)) :=
    ((Lp.memLp F₀).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
      hφ.continuous hφc
  calc
    _ = (∑ i, ∫ p, v i p * dφ p ∂μ.prod (volume.restrict Ω)) +
        ∫ p, v₀ p * dφ p ∂μ.prod (volume.restrict Ω) := by
      simp_rw [add_mul, Finset.sum_mul]
      rw [integral_add (integrable_finsetSum _ (fun i _ => hI i)) hI₀,
        integral_finsetSum _ (fun i _ => hI i)]
    _ = -(∫ p, f p * φ p ∂μ.prod (volume.restrict Ω)) := by
      dsimp only [dφ]
      simp_rw [hF _ φ hφ hφc hφs, hF₀ φ hφ hφc hφs]
      simp only [f, add_mul, Finset.sum_mul]
      rw [integral_add (integrable_finsetSum _ (fun i _ => hFI i)) hFI₀,
        integral_finsetSum _ (fun i _ => hFI i)]
      simp only [Finset.sum_neg_distrib, neg_add_rev]
      ring
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with p hp
      rw [hp]

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem IsWeakEvolutionSolution.exists_lp_weakPartial_localLowerSource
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
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    (k : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ρ := fun (p : ℝ × EuStd) =>
      Elliptic.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let B := fun i (p : ℝ × EuStd) =>
      DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I_hs) α (X p.1) i
        ((toEuclidean (E := EuN)).symm p.2)
    let τ := fun (p : ℝ × EuStd) => traceTimeDerivMetric (I := I_hs) G.metric p.1
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2))
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    let L := fun p => (∑ i, (ρ p * B i p) * V i p) +
      (ρ p * ((1 / 2 : ℝ) * τ p - a p.1)) * U p
    ∃ F : Lp ℝ 2 (μ.prod (volume.restrict Ω₀)),
      ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ univ ×ˢ Ω₀ →
        (∫ p, L p * fderiv ℝ φ p (0, EuclideanSpace.single k 1) ∂μ.prod (volume.restrict Ω₀)) =
          -(∫ p, F p * φ p ∂μ.prod (volume.restrict Ω₀)) := by
  intro μ ρ B τ U V L
  classical
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hmeasure : μ.prod (volume.restrict Ω₀) ≤
      (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp U 2 (μ.prod (volume.restrict Ω₀)) := (Lp.memLp U).mono_measure hmeasure
  have hV (i) : MemLp (V i) 2 (μ.prod (volume.restrict Ω₀)) :=
    (Lp.memLp (V i)).mono_measure hmeasure
  choose DV hDV using hu.exists_ae_hasWeakPartialDeriv_localWeakPartial_on hXcont hacont
    α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω
  have hVweak (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => DV i k (t, x)) (fun x => V i (t, x)) Ω₀ := by
    have hc := ae_restrict_of_ae (s := Icc t₀ t₁)
      (dirichletLocalSpacetimeWeakPartialLp_coeFn q α hΩ hΩc hΩs (timeMeasure T) i u)
    filter_upwards [hDV i k, hc] with t ht hct
    have he : (fun x => V i (t, x)) =ᵐ[volume.restrict Ω₀]
        dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t) :=
      ae_restrict_of_ae_restrict_of_subset hsub hct
    exact DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae
      k he.symm ht
  have hUweak : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => V k (t, x)) (fun x => U (t, x)) Ω₀ := by
    have ht := ae_restrict_of_ae (s := Icc t₀ t₁)
      (hasWeakPartialDeriv_dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) k u)
    filter_upwards [ht] with t ht
    exact ht.restrict hΩ₀ hsub
  have hρ : MemLp ρ ∞ (μ.prod (volume.restrict Ω₀)) :=
    memLp_restrict_time_product (Dirichlet.densityOnEuclid_family_memLp_top hG
      isCompact_Icc hreg α hΩ₀.measurableSet hΩ₀c
      (hΩ₀s.trans (image_mono interior_subset)) (volume.prod volume))
  have hB (i) : MemLp (B i) ∞ (μ.prod (volume.restrict Ω₀)) :=
    memLp_restrict_time_product
      (Dirichlet.chartCoeffOnE_comp_toEuclidean_symm_family_memLp_top X isCompact_Icc
        measurableSet_Icc α (hXcont.mono (_root_.Set.prod_mono Subset.rfl (subset_univ _)))
        hΩ₀.measurableSet hΩ₀c (hΩ₀s.trans (image_mono interior_subset)) i (volume.prod volume))
  have hτ : MemLp τ ∞ (μ.prod (volume.restrict Ω₀)) :=
    memLp_restrict_time_product (Dirichlet.traceTimeDerivMetric_comp_chartInverse_memLp_top
      hG isCompact_Icc hreg α hΩ₀.measurableSet hΩ₀c
      (hΩ₀s.trans (image_mono interior_subset)) (volume.prod volume))
  have ha : MemLp (fun p : ℝ × EuStd => a p.1) ∞ (μ.prod (volume.restrict Ω₀)) :=
    memLp_restrict_time_product_of_continuousOn hacont hΩ₀c hΩ₀.measurableSet
  let C := fun i (p : ℝ × EuStd) => ρ p * B i p
  let C₀ := fun p : ℝ × EuStd => ρ p * ((1 / 2 : ℝ) * τ p - a p.1)
  have hC (i) : MemLp (C i) ∞ (μ.prod (volume.restrict Ω₀)) := hρ.fun_mul (r := ∞) (hB i)
  have hC₀ : MemLp C₀ ∞ (μ.prod (volume.restrict Ω₀)) := hρ.fun_mul (r := ∞) ((hτ.const_mul (1 / 2 : ℝ)).sub ha)
  have hDC (i) : MemLp (fun p => fderiv ℝ (fun x => C i (p.1, x)) p.2 (EuclideanSpace.single k 1))
      ∞ (μ.prod (volume.restrict Ω₀)) :=
    memLp_restrict_time_product
      (Dirichlet.densityOnEuclid_mul_chartCoeffOnE_family_fderiv_memLp_top hG isCompact_Icc
        hreg α X hXsmooth hΩ₀.measurableSet hΩ₀c hΩ₀s i
        (EuclideanSpace.single k 1) (volume.prod volume))
  have hDC₀ : MemLp (fun p => fderiv ℝ (fun x => C₀ (p.1, x)) p.2 (EuclideanSpace.single k 1))
      ∞ (μ.prod (volume.restrict Ω₀)) :=
    memLp_restrict_time_product (Dirichlet.potentialCoefficient_family_fderiv_memLp_top
      hG isCompact_Icc hreg α hΩ₀.measurableSet hΩ₀c hΩ₀s hacont
      (EuclideanSpace.single k 1) (volume.prod volume))
  have hmem : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) T :=
    ae_restrict_of_ae (s := Icc t₀ t₁) (ae_restrict_mem measurableSet_Icc)
  have hρs : ContDiffOn ℝ ∞ ρ (D.regular ×ˢ Ω₀) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (_root_.Set.prod_mono Subset.rfl (subset_closure.trans (hΩ₀s.trans (image_mono interior_subset))))
  have hCs (i) : ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => C i (t, x)) Ω₀ := by
    have hBs := (Dirichlet.chartCoeffOnE_comp_toEuclidean_symm_family_contDiffOn X α hXsmooth i).mono
      (_root_.Set.prod_mono Subset.rfl (subset_closure.trans (hΩ₀s.trans (image_mono interior_subset))))
    filter_upwards [hmem] with t ht
    exact contDiffOn_comp_prodMk_const (hρs.mul hBs) (hreg ht)
  have hC₀s : ∀ᵐ t ∂μ, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => C₀ (t, x)) Ω₀ := by
    have hτs := Dirichlet.traceTimeDerivMetric_comp_chartInverse_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩ₀s)
    filter_upwards [hmem] with t ht
    have hr := contDiffOn_comp_prodMk_const hρs (hreg ht)
    have hτt := contDiffOn_comp_prodMk_const hτs (hreg ht)
    exact hr.mul (((contDiffOn_const (c := (1 / 2 : ℝ))).mul hτt).sub (contDiffOn_const (c := a t)))
  choose F hF using fun i => exists_lp_product_source hΩ₀ k (hC i) (hDC i) (hCs i) (hV i)
    (Lp.memLp (DV i k)) (hVweak i)
  refine (exists_lp_product_source hΩ₀ k hC₀ hDC₀ hC₀s hU (hV k) hUweak).elim fun F₀ hF₀ => ?_
  exact exists_lp_sum_source k (fun i => (hC i).fun_mul (r := 2) (hV i))
    (hC₀.fun_mul (r := 2) hU) F F₀ hF hF₀

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Integration.Measure.Family

section

variable {𝕜 Z E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem fderiv_prodMk_right {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt 𝕜 f p) :
    fderiv 𝕜 (fun x => f (p.1, x)) p.2 =
      (fderiv 𝕜 f p).comp (ContinuousLinearMap.inr 𝕜 Z E) := by
  exact (hf.hasFDerivAt.comp p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))).fderiv

theorem fderiv_prodMk_right_apply {f : Z × E → F} {p : Z × E}
    (hf : DifferentiableAt 𝕜 f p) (v : E) :
    fderiv 𝕜 (fun x => f (p.1, x)) p.2 v = fderiv 𝕜 f p (0, v) := by
  rw [fderiv_prodMk_right hf]
  rfl

end

private theorem weak_gradient_equation_of_scalar_identities
    {lhs flux main error div lower lowerSource correction source : ℝ}
    (hcomm : lhs = flux + lower + correction)
    (hsplit : flux = main + error)
    (hdiv : error = -div)
    (hlower : lower = -lowerSource)
    (hsource : source = div + lowerSource - correction) :
    lhs = main - source := by
  rw [hcomm, hsplit, hdiv, hlower, hsource]
  ring

theorem spatial_gradient_integral_of_memLp
    {Y ι : Type*} [MeasurableSpace Y] [Fintype ι]
    {ν : Measure Y} [IsFiniteMeasure ν]
    (A dA : ι → ι → Y → ℝ) (H V dφ : ι → Y → ℝ)
    (φ corr : Y → ℝ) (Fdiv Flower : Lp ℝ 2 ν)
    (hA : ∀ i j, MemLp (A i j) ∞ ν)
    (hdA : ∀ i j, MemLp (dA i j) ∞ ν)
    (hH : ∀ i, MemLp (H i) 2 ν) (hV : ∀ i, MemLp (V i) 2 ν)
    (hdφ : ∀ j, MemLp (dφ j) ∞ ν) (hφ : MemLp φ ∞ ν)
    (hcorr : MemLp corr 2 ν)
    (hf : MemLp (fun p => Fdiv p + Flower p - corr p) 2 ν)
    {l b : ℝ}
    (hcomm : l = (∑ i, ∑ j, ∫ p, (A i j p * H i p + dA i j p * V i p) * dφ j p ∂ν) +
      b + ∫ p, corr p * φ p ∂ν)
    (hdiv : (∑ i, ∑ j, ∫ p, dA i j p * V i p * dφ j p ∂ν) =
      -(∫ p, Fdiv p * φ p ∂ν))
    (hlower : b = -(∫ p, Flower p * φ p ∂ν)) :
    l = (∑ i, ∑ j, ∫ p, A i j p * H i p * dφ j p ∂ν) -
      ∫ p, (hf.toLp (fun p => Fdiv p + Flower p - corr p)) p * φ p ∂ν := by
  classical
  have hmainI (i j) : Integrable (fun p => A i j p * H i p * dφ j p) ν :=
    (((hA i j).fun_mul (r := 2) (hH i)).fun_mul (r := 2) (hdφ j)).integrable (by norm_num)
  have herrorI (i j) : Integrable (fun p => dA i j p * V i p * dφ j p) ν :=
    (((hdA i j).fun_mul (r := 2) (hV i)).fun_mul (r := 2) (hdφ j)).integrable (by norm_num)
  have hsplit : (∑ i, ∑ j, ∫ p, (A i j p * H i p + dA i j p * V i p) * dφ j p ∂ν) =
      (∑ i, ∑ j, ∫ p, A i j p * H i p * dφ j p ∂ν) +
      (∑ i, ∑ j, ∫ p, dA i j p * V i p * dφ j p ∂ν) := by
    simp_rw [add_mul, integral_add (hmainI _ _) (herrorI _ _), Finset.sum_add_distrib]
  have hint (g : Y → ℝ) (hg : MemLp g 2 ν) : Integrable (fun p => g p * φ p) ν :=
    (hg.fun_mul (r := 2) hφ).integrable (by norm_num)
  have hFeq : (∫ p, (hf.toLp (fun p => Fdiv p + Flower p - corr p)) p * φ p ∂ν) =
      (∫ p, Fdiv p * φ p ∂ν) + (∫ p, Flower p * φ p ∂ν) - ∫ p, corr p * φ p ∂ν := by
    calc
      _ = ∫ p, (Fdiv p + Flower p - corr p) * φ p ∂ν := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with p hp
        rw [hp]
      _ = _ := by
        have hsumint : Integrable (fun p => Fdiv p * φ p + Flower p * φ p) ν :=
          (hint _ (Lp.memLp Fdiv)).add (hint _ (Lp.memLp Flower))
        simp only [sub_mul, add_mul]
        rw [integral_sub hsumint (hint _ hcorr),
          integral_add (hint _ (Lp.memLp Fdiv)) (hint _ (Lp.memLp Flower))]
  exact weak_gradient_equation_of_scalar_identities hcomm hsplit hdiv hlower hFeq

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

theorem IsWeakEvolutionSolution.exists_lp_weak_gradient_equation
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
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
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
    ∃ R : Lp ℝ 2 ν, ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ F : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
      (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t,z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i k, H i k = H k i) ∧
      ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F k p * φ p ∂ν := by
  intro μ ν ρ A U V
  classical
  obtain ⟨R, H, hR, hH, hHsym, hcomm⟩ :=
    hu.exists_lp_weak_gradient_commutator (q := q) (G := G) (u := u) hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  let : IsFiniteMeasure μ := inferInstance
  let : IsFiniteMeasure ν := inferInstance
  let : SFinite μ := inferInstance
  let : SFinite ν := inferInstance
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hmeasure
  have hV (i) : MemLp (V i) 2 ν := (Lp.memLp (V i)).mono_measure hmeasure
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (Dirichlet.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl (subset_closure.trans (hΩs.trans (image_mono interior_subset))))
  have hAall (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ Ω) :=
    Dirichlet.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩs) i j
  have hlift (f : ℝ × EuStd → ℝ) (hc : ContinuousOn f (D.regular ×ˢ Ω)) : MemLp f ∞ ν := by
    have hb := (hc.mono (_root_.Set.prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (_root_.Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hb
    exact hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hAmem (i j) : MemLp (A i j) ∞ ν := hlift _ (hAall i j).continuousOn
  have hmem : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) T ×ˢ Ω₀ := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hΩ₀.measurableSet)).mpr
    filter_upwards [ae_restrict_of_ae (s := Icc t₀ t₁)
      (ae_restrict_mem measurableSet_Icc : ∀ᵐ t ∂timeMeasure T, t ∈ Icc (0 : ℝ) T)] with t ht
    exact (ae_restrict_mem hΩ₀.measurableSet).mono fun z hz => ⟨ht, hz⟩
  have hex (k : Fin (Module.finrank ℝ EuN)) : ∃ F : Lp ℝ 2 ν,
      ∀ (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F p * φ p ∂ν := by
    obtain ⟨Fdiv, hFdiv⟩ := hu.exists_lp_divergence_coefficient_fderiv_localWeakPartial
      (q := q) (G := G) (u := u) hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω k
    obtain ⟨Flower, hFlower⟩ := hu.exists_lp_weakPartial_localLowerSource
      (q := q) (G := G) (u := u) hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω k
    let Dρ := fun p => fderiv ℝ ρ p (0, EuclideanSpace.single k 1)
    let DDρ := fun p => fderiv ℝ Dρ p (1, 0)
    have hDρc : ContDiffOn ℝ (⊤ : ℕ∞) Dρ (D.regular ×ˢ Ω) :=
      (hρall.fderiv_of_isOpen (D.regular_isOpen.prod hΩ) (by simp)).clm_apply contDiffOn_const
    have hDDρc : ContDiffOn ℝ (⊤ : ℕ∞) DDρ (D.regular ×ˢ Ω) :=
      (hDρc.fderiv_of_isOpen (D.regular_isOpen.prod hΩ) (by simp)).clm_apply contDiffOn_const
    have hDρ := hlift _ hDρc.continuousOn
    have hDDρ := hlift _ hDDρc.continuousOn
    let C := fun p => Dρ p * R p + DDρ p * U p
    have hC : MemLp C 2 ν := (hDρ.fun_mul (r := 2) (Lp.memLp R)).add (hDDρ.fun_mul (r := 2) hU)
    let f := fun p => Fdiv p + Flower p - C p
    have hf : MemLp f 2 ν := ((Lp.memLp Fdiv).add (Lp.memLp Flower)).sub hC
    refine ⟨hf.toLp f, ?_⟩
    intro φ hφ hφc hφs
    have hφu := hφs.trans (Set.prod_mono (subset_univ _) Subset.rfl)
    have hb := hcomm k φ hφ hφc hφs
    have hlower := hFlower φ hφ hφc hφu
    have hdiv := hFdiv φ hφ hφc hφu
    have hdiv' : (∑ i, ∑ j, ∫ p, fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) * V i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) = -(∫ p, Fdiv p * φ p ∂ν) := by
      rw [hdiv, neg_neg]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      apply integral_congr_ae
      filter_upwards [hmem] with p hp
      have hpa : p ∈ D.regular ×ˢ Ω := ⟨hreg hp.1, hsub hp.2⟩
      have hdiff : DifferentiableAt ℝ (A i j) p :=
        ((hAall i j).contDiffAt ((D.regular_isOpen.prod hΩ).mem_nhds hpa)).differentiableAt (by simp)
      exact congrArg (fun z => z * V i p * fderiv ℝ φ p (0, EuclideanSpace.single j 1))
        (fderiv_prodMk_right_apply hdiff (EuclideanSpace.single k 1)).symm
    have hDAmem (i j) : MemLp (fun p => fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1)) ∞ ν :=
      hlift _ (((hAall i j).fderiv_of_isOpen (m := (⊤ : ℕ∞)) (D.regular_isOpen.prod hΩ)
        (by simp)).clm_apply contDiffOn_const).continuousOn
    have hdmem (j) : MemLp (fun p => fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ∞ ν :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
        (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1)) ν
    have hφLp : MemLp φ ∞ ν := hφ.continuous.memLp_top_of_hasCompactSupport hφc ν
    change (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) = _
    exact spatial_gradient_integral_of_memLp A
      (fun i j p => fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1))
      (fun i p => H k i p) (fun i p => V i p)
      (fun j p => fderiv ℝ φ p (0, EuclideanSpace.single j 1)) φ C Fdiv Flower
      hAmem hDAmem (fun i => Lp.memLp (H k i)) hV hdmem hφLp hC hf hb hdiv' hlower
  choose F hF using hex
  exact ⟨R, H, F, hR, hH, hHsym, hF⟩

theorem IsWeakEvolutionSolution.exists_lp_weak_gradient_equation_fixed_density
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
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => Elliptic.densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      Elliptic.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
    let U := dirichletLocalSpacetimeLp q α hΩ.measurableSet hΩc
      (hΩs.trans (image_mono interior_subset)) (timeMeasure T) u
    let V := fun i => dirichletLocalSpacetimeWeakPartialLp q α hΩ hΩc hΩs (timeMeasure T) i u
    ∃ R : Lp ℝ 2 ν, ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ F : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
      (∀ i k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k (fun z => H i k (t,z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) ∧
      (∀ i k, H i k = H k i) ∧
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, ρ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F k p * φ p ∂ν) ∧
      ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * F k p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * V k p)) * φ p ∂ν := by
  intro μ ν ρ σ r A U V
  classical
  obtain ⟨R, H, F, hR, hH, hHsym, hF⟩ :=
    hu.exists_lp_weak_gradient_equation (q := q) (G := G) (u := u) hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω
  refine ⟨R, H, F, hR, hH, hHsym, hF, ?_⟩
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ Elliptic.chartTargetEuclid (I := I_hs) α :=
    subset_closure.trans (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  let : IsFiniteMeasure μ := inferInstance
  let : IsFiniteMeasure ν := inferInstance
  let : SFinite μ := inferInstance
  let : SFinite ν := inferInstance
  let : IsLocallyFiniteMeasure ν := inferInstance
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hV (k) : MemLp (V k) 2 ν := (Lp.memLp (V k)).mono_measure hmeasure
  have hσmem : MemLp σ ∞ ν := by
    have hs : MemLp (Elliptic.densityOnEuclid (I := I_hs) q α) ∞ (volume.restrict Ω₀) :=
      ((Elliptic.densityOnEuclid_contDiffOn q α).continuousOn.mono
        (hΩ₀Ω.trans hchart)).memLp_top_of_subset_isCompact hΩ₀c hΩ₀.measurableSet subset_closure
    exact hs.comp_snd μ
  have hJ : Ioo t₀ t₁ ⊆ D.regular :=
    fun t ht => hreg ⟨ht₀.le.trans ht.1.le, ht.2.le.trans ht₁.le⟩
  intro k φ hφ hφc hφs
  exact integral_fixed_density_eq_of_weighted_identity hG q α isOpen_Ioo hJ hΩ₀
    (hsub.trans hchart) ((hσmem.fun_mul (r := 2) (hV k)).locallyIntegrable (by norm_num))
    ((Lp.memLp (F k)).locallyIntegrable (by norm_num))
    (fun ψ => ∑ i, ∑ j, ∫ p, A i j p * H k i p *
      fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂ν) (hF k) hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

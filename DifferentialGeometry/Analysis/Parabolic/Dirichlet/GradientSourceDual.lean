import DifferentialGeometry.Analysis.Parabolic.Dirichlet.SpatialGradientEquation
import DifferentialGeometry.Analysis.Elliptic.WithBoundary.DirichletChartSourceDual
import DifferentialGeometry.Analysis.Parabolic.Dirichlet.GradientH1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure

private theorem fderiv_spatial_cutoff_mul
    {d : ℕ} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : Differentiable ℝ η) (hφ : Differentiable ℝ φ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun z => η z.2 * φ z) p (1, 0) = η p.2 * fderiv ℝ φ p (1, 0) := by
  have h := (((hη p.2).hasFDerivAt).comp p hasFDerivAt_snd).mul ((hφ p).hasFDerivAt)
  change fderiv ℝ (η ∘ Prod.snd * φ) p (1, 0) = _
  rw [h.fderiv]
  simp

private theorem integral_cutoff_weak_equation
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    (hΩ : IsOpen Ω) {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))}
    {r W C : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioo a b ×ˢ Ω))
    (hrne : ∀ p ∈ Ioo a b ×ˢ Ω, r p ≠ 0)
    (hC : LocallyIntegrable (fun p => η p.2 * C p) ν)
    (hQ : ∀ j, LocallyIntegrable (fun p => (η p.2 / r p) * P j p) ν)
    (hB : ∀ j, LocallyIntegrable (fun p => P j p * fderiv ℝ
      (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) ν)
    (hweak : ∀ (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, W p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * φ p ∂ν)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, η p.2 * W p * fderiv ℝ φ p (1, 0) ∂ν) =
      (∑ j, ∫ p, ((η p.2 / r p) * P j p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
      ∫ p, (η p.2 * C p - ∑ j, P j p * fderiv ℝ (fun z => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
  classical
  let f := fun z : ℝ × EuclideanSpace ℝ (Fin d) => η z.2 / r z
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f (Ioo a b ×ˢ Ω) :=
    (hη.comp contDiff_snd).contDiffOn.div hr hrne
  have hd (p : ℝ × EuclideanSpace ℝ (Fin d)) (j) :
      fderiv ℝ (fun z => η z.2 * φ z / r z) p (0, EuclideanSpace.single j 1) =
        f p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) +
          fderiv ℝ f p (0, EuclideanSpace.single j 1) * φ p := by
    have heq : (fun z => η z.2 * φ z / r z) = fun z => f z * φ z := by
      funext z
      dsimp [f]
      ring
    rw [heq]
    by_cases hp : p ∈ tsupport φ
    · have hf := (hfs.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds (hφs hp))).differentiableAt (by simp)
      change fderiv ℝ (f * φ) p (0, EuclideanSpace.single j 1) = _
      rw [(hf.hasFDerivAt.mul ((hφ.differentiable (by simp)) p).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    · have he := image_eq_zero_of_notMem_tsupport hp
      have heφ : fderiv ℝ φ p = 0 := fderiv_of_notMem_tsupport ℝ hp
      have hp' : p ∉ tsupport (fun z => f z * φ z) := fun h => hp (tsupport_mul_subset_right h)
      rw [fderiv_of_notMem_tsupport ℝ hp', he, heφ]
      simp
  have hmain (j) : Integrable (fun p => (f p * P j p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ν :=
    (hQ j).integrable_smul_right_of_hasCompactSupport
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))
  have herr (j) : Integrable (fun p => (P j p * fderiv ℝ f p (0, EuclideanSpace.single j 1)) * φ p) ν :=
    (hB j).integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hc : Integrable (fun p => (η p.2 * C p) * φ p) ν :=
    hC.integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have heach (j) : (∫ p, P j p * fderiv ℝ (fun z => η z.2 * φ z / r z) p
      (0, EuclideanSpace.single j 1) ∂ν) =
      (∫ p, (f p * P j p) * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) +
      ∫ p, (P j p * fderiv ℝ f p (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
    rw [← integral_add (hmain j) (herr j)]
    apply integral_congr_ae
    filter_upwards with p
    rw [hd]
    ring
  have hw := hweak (fun z => η z.2 * φ z) ((hη.comp contDiff_snd).mul hφ)
    hφc.mul_left (tsupport_mul_subset_right.trans hφs)
  have hleft : (∫ p, W p * fderiv ℝ (fun z => η z.2 * φ z) p (1, 0) ∂ν) =
      ∫ p, η p.2 * W p * fderiv ℝ φ p (1, 0) ∂ν := by
    apply integral_congr_ae
    filter_upwards with p
    rw [fderiv_spatial_cutoff_mul (hη.differentiable (by simp)) (hφ.differentiable (by simp))]
    ring
  have hsource : (∫ p, C p * (η p.2 * φ p) ∂ν) = ∫ p, (η p.2 * C p) * φ p ∂ν := by
    apply integral_congr_ae
    filter_upwards with p
    ring
  have hs : (∫ p, (η p.2 * C p - ∑ j, P j p * fderiv ℝ f p
      (0, EuclideanSpace.single j 1)) * φ p ∂ν) =
      (∫ p, (η p.2 * C p) * φ p ∂ν) - ∑ j, ∫ p, (P j p * fderiv ℝ f p
      (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
    simp_rw [sub_mul, Finset.sum_mul]
    rw [integral_sub hc (integrable_finsetSum _ (fun j _ => herr j)), integral_finsetSum _ (fun j _ => herr j)]
  rw [hleft, hsource] at hw
  simp_rw [heach, Finset.sum_add_distrib] at hw
  rw [hs]
  linarith


variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private theorem cutoffMemLp
    {d : ℕ} (T t₀ t₁ : ℝ)
    (Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (Dreg : Set ℝ)
    {r σ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hDreg : IsOpen Dreg) (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀) (hΩ₀c : IsCompact (closure Ω₀))
    (hΩ₀Ω : closure Ω₀ ⊆ Ω) (hreg : Icc (0 : ℝ) T ⊆ Dreg)
    (hrall : ContDiffOn ℝ (⊤ : ℕ∞) r (Dreg ×ˢ Ω))
    (hrne : ∀ p ∈ Dreg ×ˢ Ω, r p ≠ 0)
    (hσall : ContDiffOn ℝ (⊤ : ℕ∞) σ (Dreg ×ˢ Ω))
    (hηall : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) => η p.2) (Dreg ×ˢ Ω))
    (hAall : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (Dreg ×ˢ Ω)) :
    MemLp (fun p => (r p)⁻¹) ∞ (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)) ∧
      MemLp (fun p => fderiv ℝ r p (1, 0)) ∞ (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)) ∧
      MemLp σ ∞ (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)) ∧
      MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) => η p.2) ∞ (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀)) ∧
      (∀ i j, MemLp (A i j) ∞ (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀))) ∧
      (∀ j, MemLp (fun p => fderiv ℝ (fun z : ℝ × EuclideanSpace ℝ (Fin d) => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) ∞ (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀))) := by
  let ν := (((timeMeasure T).restrict (Icc t₀ t₁)).prod (volume.restrict Ω₀))
  have hlift (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (hc : ContinuousOn f (Dreg ×ˢ Ω)) : MemLp f ∞ ν := by
    have hb := (hc.mono (prod_mono hreg hΩ₀Ω)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hb
    exact hb.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact ⟨hlift _ (hrall.inv hrne).continuousOn,
    hlift _ ((hrall.fderiv_of_isOpen (m := (⊤ : ℕ∞)) (hDreg.prod hΩ) (by simp)).clm_apply
      contDiffOn_const).continuousOn,
    hlift _ hσall.continuousOn, hlift _ hηall.continuousOn,
    fun i j => hlift _ (hAall i j).continuousOn,
    fun j => hlift _ (((hηall.div hrall hrne).fderiv_of_isOpen (m := (⊤ : ℕ∞))
      (hDreg.prod hΩ) (by simp)).clm_apply contDiffOn_const).continuousOn⟩

theorem IsWeakEvolutionSolution.exists_lp_cutoff_gradient_source_dual
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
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
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => MetricExtension.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => MetricExtension.densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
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
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * F k p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * V k p)) * φ p ∂ν) ∧
      let C := fun k p => (r p)⁻¹ * F k p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * V k p)
      let Q := fun k j p => ∑ i, (η p.2 / r p) * A i j p * H k i p
      let B := fun k p => η p.2 * C k p -
        ∑ i, ∑ j, A i j p * H k i p *
          fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      (∀ k j, MemLp (Q k j) 2 ν) ∧ (∀ k, MemLp (B k) 2 ν) ∧
      ∀ k, ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
        ∀ τ : Lp ℝ 2 μ, ∀ v : H1ComplDirichlet q,
          (∫ t, τ t * ℓ t v ∂μ) =
            (∫ p, τ p.1 * B k p * H1ComplDirichletToLp q v
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
            ∑ j, ∫ p, τ p.1 * Q k j p *
              dirichletLocalWeakPartialLp q α hΩ₀
                (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
                (hΩ₀Ω.trans (subset_closure.trans hΩs)) j v p.2 ∂ν := by
  intro μ ν ρ σ r A U V
  classical
  obtain ⟨R, H, F, hprops⟩ :=
    hu.exists_lp_weak_gradient_equation_fixed_density hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω
  refine ⟨R, H, F, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2, ?_⟩
  intro C Q B
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    subset_closure.trans (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hmeasure : ν ≤ (timeMeasure T).prod (volume.restrict Ω) :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  have hV (k) : MemLp (V k) 2 ν := (Lp.memLp (V k)).mono_measure hmeasure
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hchart)
  have hσall : ContDiffOn ℝ (⊤ : ℕ∞) σ (D.regular ×ˢ Ω) :=
    (MetricExtension.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun p hp => hchart hp.2)
  have hσne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : σ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos q α (hchart hp)).ne'
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : ρ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos (G.metric p.1) α (hchart hp)).ne'
  have hAall (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ Ω) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩs) i j
  have hηall : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuStd => η p.2) (D.regular ×ˢ Ω) :=
    (hη.comp contDiff_snd).contDiffOn
  have hrall : ContDiffOn ℝ (⊤ : ℕ∞) r (D.regular ×ˢ Ω) :=
    hρall.div hσall (fun p hp => hσne p hp.2)
  have hrne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (hρne p hp.2) (hσne p hp.2)
  have hfacts := cutoffMemLp T t₀ t₁ Ω Ω₀ D.regular D.regular_isOpen hΩ hΩ₀ hΩ₀c hΩ₀Ω
    hreg hrall hrne hσall hηall hAall
  have hrinv := hfacts.1
  have hrt := hfacts.2.1
  have hσmem := hfacts.2.2.1
  have hηmem := hfacts.2.2.2.1
  have hAmem := hfacts.2.2.2.2.1
  have hdηr := hfacts.2.2.2.2.2
  have hC (k) : MemLp (C k) 2 ν :=
    (hrinv.fun_mul (r := 2) (Lp.memLp (F k))).sub
      ((hrinv.fun_mul (r := ∞) hrt).fun_mul (r := 2)
        (hσmem.fun_mul (r := 2) (hV k)))
  have hQ (k j) : MemLp (Q k j) 2 ν := by
    apply memLp_finsetSum
    intro i _
    simpa only [div_eq_mul_inv] using
      ((hηmem.fun_mul (r := ∞) hrinv).fun_mul (r := ∞) (hAmem i j)).fun_mul
        (r := 2) (Lp.memLp (H k i))
  have hB (k) : MemLp (B k) 2 ν := by
    apply (hηmem.fun_mul (r := 2) (hC k)).sub
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact ((hAmem i j).fun_mul (r := 2) (Lp.memLp (H k i))).fun_mul (r := 2) (hdηr j)
  refine ⟨hQ, hB, ?_⟩
  intro k
  exact exists_lp_chart_source_sub_divergence_dual α hΩ₀ hΩ₀c hΩ₀s (hB k) (hQ k)

private theorem integral_cutoff_matrix_weak_equation_of_memLp
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {W C r : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {H : Fin d → Lp ℝ 2 ν} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioo a b ×ˢ Ω))
    (hrne : ∀ p ∈ Ioo a b ×ˢ Ω, r p ≠ 0)
    (hAmem : ∀ i j, MemLp (A i j) ∞ ν)
    (hdηr : ∀ j, MemLp (fun p => fderiv ℝ (fun z => η z.2 / r z) p
      (0, EuclideanSpace.single j 1)) ∞ ν)
    (hQmem : ∀ j, MemLp (fun p => ∑ i, (η p.2 / r p) * A i j p * H i p) 2 ν)
    (hBmem : MemLp (fun p => η p.2 * C p - ∑ i, ∑ j, A i j p * H i p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) 2 ν)
    (hfixed : ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, W p * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ i, ∑ j, ∫ p, A i j p * H i p *
          fderiv ℝ (fun z => ψ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
        ∫ p, C p * ψ p ∂ν)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, η p.2 * W p * fderiv ℝ φ p (1, 0) ∂ν) =
      (∑ j, ∫ p, (∑ i, (η p.2 / r p) * A i j p * H i p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
      ∫ p, (η p.2 * C p - ∑ i, ∑ j, A i j p * H i p *
        fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
  classical
  let P := fun j p => ∑ i, A i j p * H i p
  have hP (j) : MemLp (P j) 2 ν := by
    apply memLp_finsetSum
    intro i _
    exact (hAmem i j).fun_mul (r := 2) (Lp.memLp (H i))
  have hE : MemLp (fun p => ∑ i, ∑ j, A i j p * H i p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) 2 ν := by
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact ((hAmem i j).fun_mul (r := 2) (Lp.memLp (H i))).fun_mul (r := 2) (hdηr j)
  have hηC : MemLp (fun p => η p.2 * C p) 2 ν := by
    convert hBmem.add hE using 1
    ext p
    exact (sub_add_cancel _ _).symm
  have hpQ (j) : LocallyIntegrable (fun p => η p.2 / r p * P j p) ν := by
    have hm : MemLp (fun p => η p.2 / r p * P j p) 2 ν := by
      simpa only [P, Finset.mul_sum, mul_assoc] using hQmem j
    exact (hm.integrable (by norm_num)).locallyIntegrable
  have hpB (j) : LocallyIntegrable (fun p => P j p * fderiv ℝ
      (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) ν :=
    (((hP j).fun_mul (r := 2) (hdηr j)).integrable (by norm_num)).locallyIntegrable
  have hw : ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, W p * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => ψ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * ψ p ∂ν := by
    intro ψ hψ hψc hψs
    have hψrs : tsupport (fun z => ψ z / r z) ⊆ Ioo a b ×ˢ Ω := by
      simpa only [div_eq_mul_inv] using
        (tsupport_mul_subset_left (f := ψ) (g := fun z => (r z)⁻¹)).trans hψs
    have hψr : ContDiff ℝ (⊤ : ℕ∞) (fun z => ψ z / r z) :=
      (hψ.contDiffOn.div hr hrne).contDiff_of_tsupport_subset
        (isOpen_Ioo.prod hΩ) hψrs
    have hψrc : HasCompactSupport (fun z => ψ z / r z) := by
      exact hψc.isCompact.of_isClosed_subset (isClosed_tsupport _) (by
        simpa only [div_eq_mul_inv] using
          (tsupport_mul_subset_left (f := ψ) (g := fun z => (r z)⁻¹)))
    have hdψ (j) : MemLp (fun p => fderiv ℝ (fun z => ψ z / r z) p
        (0, EuclideanSpace.single j 1)) ∞ ν :=
      ((hψr.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
        (hψrc.fderiv_apply ℝ (0, EuclideanSpace.single j 1)) ν
    have hin (i j) : Integrable (fun p => A i j p * H i p *
        fderiv ℝ (fun z => ψ z / r z) p (0, EuclideanSpace.single j 1)) ν :=
      ((((hAmem i j).fun_mul (r := 2) (Lp.memLp (H i))).fun_mul (r := 2)
        (hdψ j)).integrable (by norm_num))
    have heach (j) : (∫ p, P j p * fderiv ℝ (fun z => ψ z / r z) p
        (0, EuclideanSpace.single j 1) ∂ν) =
        ∑ i, ∫ p, A i j p * H i p * fderiv ℝ (fun z => ψ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν := by
      simp only [P, Finset.sum_mul]
      exact integral_finsetSum _ (fun i _ => hin i j)
    simp_rw [heach]
    rw [Finset.sum_comm]
    exact hfixed ψ hψ hψc hψs
  have he := integral_cutoff_weak_equation hΩ hη hr hrne
    ((hηC.integrable (by norm_num)).locallyIntegrable) hpQ hpB hw
    φ hφ hφc hφs
  have hQeq (j) (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      (η p.2 / r p) * P j p = ∑ i, (η p.2 / r p) * A i j p * H i p := by
    simp only [P, Finset.mul_sum, mul_assoc]
  have hBeq (p : ℝ × EuclideanSpace ℝ (Fin d)) :
      (η p.2 * C p - ∑ j, P j p * fderiv ℝ (fun z => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) =
      η p.2 * C p - ∑ i, ∑ j, A i j p * H i p *
        fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1) := by
    simp only [P, Finset.sum_mul]
    rw [Finset.sum_comm]
  simpa only [hQeq, hBeq] using he

private theorem integral_cutoff_matrix_weak_equation
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {a b : ℝ}
    {ν : Measure (ℝ × EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {W C r : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {A : Fin d → Fin d → ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {H : Fin d → Lp ℝ 2 ν} {η : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : IsOpen Ω) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r (Ioo a b ×ˢ Ω))
    (hrne : ∀ p ∈ Ioo a b ×ˢ Ω, r p ≠ 0)
    (hAmem : ∀ i j, MemLp (A i j) ∞ ν) (hC : MemLp C 2 ν)
    (hηmem : MemLp (fun p : ℝ × EuclideanSpace ℝ (Fin d) => η p.2) ∞ ν)
    (hrinv : MemLp (fun p => (r p)⁻¹) ∞ ν)
    (hdηr : ∀ j, MemLp (fun p => fderiv ℝ (fun z => η z.2 / r z) p
      (0, EuclideanSpace.single j 1)) ∞ ν)
    (hfixed : ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, W p * fderiv ℝ ψ p (1, 0) ∂ν) =
        (∑ i, ∑ j, ∫ p, A i j p * H i p *
          fderiv ℝ (fun z => ψ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
        ∫ p, C p * ψ p ∂ν)
    (φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo a b ×ˢ Ω) :
    (∫ p, η p.2 * W p * fderiv ℝ φ p (1, 0) ∂ν) =
      (∑ j, ∫ p, (∑ i, (η p.2 / r p) * A i j p * H i p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
      ∫ p, (η p.2 * C p - ∑ i, ∑ j, A i j p * H i p *
        fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) * φ p ∂ν := by
  have hQ (j) : MemLp (fun p => ∑ i, (η p.2 / r p) * A i j p * H i p) 2 ν := by
    apply memLp_finsetSum
    intro i _
    simpa only [div_eq_mul_inv] using
      ((hηmem.fun_mul (r := ∞) hrinv).fun_mul (r := ∞) (hAmem i j)).fun_mul
        (r := 2) (Lp.memLp (H i))
  have hB : MemLp (fun p => η p.2 * C p - ∑ i, ∑ j, A i j p * H i p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) 2 ν := by
    apply (hηmem.fun_mul (r := 2) hC).sub
    apply memLp_finsetSum
    intro i _
    apply memLp_finsetSum
    intro j _
    exact ((hAmem i j).fun_mul (r := 2) (Lp.memLp (H i))).fun_mul (r := 2) (hdηr j)
  exact integral_cutoff_matrix_weak_equation_of_memLp hΩ hη hr hrne hAmem hdηr
    hQ hB hfixed φ hφ hφc hφs

theorem IsWeakEvolutionSolution.exists_lp_cutoff_gradient_weak_equation
    {q : SmoothRiemannianMetric I_hs M}
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    {hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric}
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
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht₁ : t₁ < T)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))}
    (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    let μ := (timeMeasure T).restrict (Icc t₀ t₁)
    let ν := μ.prod (volume.restrict Ω₀)
    let ρ := fun (p : ℝ × EuStd) => MetricExtension.densityOnEuclid (I := I_hs) (G.metric p.1) α p.2
    let σ := fun (p : ℝ × EuStd) => MetricExtension.densityOnEuclid (I := I_hs) q α p.2
    let r := fun p => ρ p / σ p
    let A := fun i j (p : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (I := I_hs) (G.metric p.1) α i j p.2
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
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, σ p * V k p * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ i, ∑ j, ∫ p, A i j p * H k i p *
            fderiv ℝ (fun z => φ z / r z) p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, ((r p)⁻¹ * F k p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) *
            (σ p * V k p)) * φ p ∂ν) ∧
      let C := fun k p => (r p)⁻¹ * F k p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * V k p)
      let Q := fun k j p => ∑ i, (η p.2 / r p) * A i j p * H k i p
      let B := fun k p => η p.2 * C k p -
        ∑ i, ∑ j, A i j p * H k i p *
          fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      (∀ k j, MemLp (Q k j) 2 ν) ∧ (∀ k, MemLp (B k) 2 ν) ∧
      (∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo t₀ t₁ ×ˢ Ω₀ →
        (∫ p, η p.2 * (σ p * V k p) * fderiv ℝ φ p (1, 0) ∂ν) =
          (∑ j, ∫ p, Q k j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, B k p * φ p ∂ν) ∧
      ∀ k, ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
        ∀ τ : Lp ℝ 2 μ, ∀ v : H1ComplDirichlet q,
          (∫ t, τ t * ℓ t v ∂μ) =
            (∫ p, τ p.1 * B k p * H1ComplDirichletToLp q v
              ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
            ∑ j, ∫ p, τ p.1 * Q k j p *
              dirichletLocalWeakPartialLp q α hΩ₀
                (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
                (hΩ₀Ω.trans (subset_closure.trans hΩs)) j v p.2 ∂ν := by
  intro μ ν ρ σ r A U V
  classical
  obtain ⟨R, H, F, hprops⟩ :=
    hu.exists_lp_cutoff_gradient_source_dual hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω hη
  refine ⟨R, H, F, hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.1, ?_⟩
  intro C Q B
  have hfixed := hprops.2.2.2.2.1
  have hQmem := hprops.2.2.2.2.2.1
  have hBmem := hprops.2.2.2.2.2.2.1
  have hdual := hprops.2.2.2.2.2.2.2
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hchart : Ω ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    subset_closure.trans (hΩs.trans (image_mono interior_subset))
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hρall : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ Ω) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hchart)
  have hσall : ContDiffOn ℝ (⊤ : ℕ∞) σ (D.regular ×ˢ Ω) :=
    (MetricExtension.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun p hp => hchart hp.2)
  have hσne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : σ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos q α (hchart hp)).ne'
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ Ω) : ρ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos (G.metric p.1) α (hchart hp)).ne'
  have hAall (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ Ω) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
      (subset_closure.trans hΩs) i j
  have hηall : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuStd => η p.2) (D.regular ×ˢ Ω) :=
    (hη.comp contDiff_snd).contDiffOn
  have hrall : ContDiffOn ℝ (⊤ : ℕ∞) r (D.regular ×ˢ Ω) :=
    hρall.div hσall (fun p hp => hσne p hp.2)
  have hrne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (hρne p hp.2) (hσne p hp.2)
  have hfacts := cutoffMemLp T t₀ t₁ Ω Ω₀ D.regular D.regular_isOpen hΩ hΩ₀ hΩ₀c hΩ₀Ω
    hreg hrall hrne hσall hηall hAall
  have hAmem := hfacts.2.2.2.2.1
  have hdηr := hfacts.2.2.2.2.2
  refine ⟨hQmem, hBmem, ?_, hdual⟩
  intro k φ hφ hφc hφs
  let : IsFiniteMeasure (volume.restrict Ω₀) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩ₀c.measure_lt_top
  have hSsub : Ioo t₀ t₁ ×ˢ Ω₀ ⊆ D.regular ×ˢ Ω := by
    intro p hp
    exact ⟨hreg ⟨ht₀.le.trans hp.1.1.le, hp.1.2.le.trans ht₁.le⟩, hsub hp.2⟩
  exact integral_cutoff_matrix_weak_equation_of_memLp hΩ₀ hη (hrall.mono hSsub)
    (fun p hp => hrne p (hSsub hp)) hAmem hdηr
    (hQmem k) (hBmem k) (hfixed k) φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

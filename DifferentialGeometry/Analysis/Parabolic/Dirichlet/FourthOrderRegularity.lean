module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.HessianTimeEquation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakDerivativeRestriction
public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalSobolevTimeNorm

@[expose] public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Elliptic.WithBoundary
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Sobolev.Chart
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

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem IsWeakEvolutionSolution.exists_timeH1_cutoff_hessian_scalar_source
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
      let C := fun k l p => (r p)⁻¹ * S k l p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * H k l p)
      let B := fun k l p => η p.2 * C k l p -
        ∑ i, ∑ j, A i j p * K k l i p *
          fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
      let P := fun i j (p : ℝ × EuStd) =>
        (σ p * Elliptic.invGramOnEuclid (G.metric p.1) α i j p.2) *
          fderiv ℝ η p.2 (EuclideanSpace.single i 1)
      ∃ v : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Lp (H1ComplDirichlet q) 2 μ,
        (∀ k l, ∀ᵐ t ∂μ,
          (H1ComplDirichletToLp q (v k l t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
            chartPullback I_hs α (fun z => η z * H k l (t, z))) ∧
        ∀ k l, ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
          ∃ w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (t₁ - t₀),
          ∃ β : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
          ∃ f : Lp ℝ 2 ν,
            (∀ᵐ s ∂timeMeasure (t₁ - t₀), ∀ z : H1ComplDirichlet q,
              w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v k l (t₀ + s)))
                (H1ComplDirichletToLp q z)) ∧
            w.deriv =ᵐ[timeMeasure (t₁ - t₀)] (fun s => ℓ (t₀ + s)) ∧
            (∀ z : Lp (H1ComplDirichlet q) 2 μ,
              (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
                ∫ t, (∑ i, ∑ j, ∫ y in Ω₀,
                  dirichletLocalWeakPartialLp q α hΩ₀
                    (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
                    (hΩ₀Ω.trans (subset_closure.trans hΩs)) i (v k l t) y *
                    (Elliptic.densityOnEuclid q α y *
                      Elliptic.invGramOnEuclid (G.metric t) α i j y) *
                    dirichletLocalWeakPartialLp q α hΩ₀
                      (hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure))
                      (hΩ₀Ω.trans (subset_closure.trans hΩs)) j (z t) y) ∂μ) ∧
            (f =ᵐ[ν] fun p => B k l p - ∑ i, ∑ j,
              (P i j p * K k l j p +
                fderiv ℝ (fun x => P i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * H k l p)) ∧
            (∀ z : Lp (H1ComplDirichlet q) 2 μ,
              (∫ t, β t (z t) ∂μ) =
                ∫ t, (∫ x in Ω₀, f (t, x) * H1ComplDirichletToLp q (z t)
                  ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))) ∂μ) := by
  intro μ ν ρ σ r A
  classical
  refine (hu.exists_timeH1_cutoff_hessian_dual_deriv hXcont hacont α hΩ hΩc hΩs hXsmooth
    ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω hη hηs).elim fun H hHKS => ?_
  refine hHKS.elim fun K hKS => ?_
  refine hKS.elim fun S hdata => ?_
  rcases hdata with ⟨hH, hHsym, hK, hKsym, hS, _, hsource⟩
  refine ⟨H, K, S, hH, hHsym, hK, hKsym, hS, ?_⟩
  intro C B P
  let Q := fun k l j p => ∑ i, (η p.2 / r p) * A i j p * K k l i p
  obtain ⟨hQ, hB, v, hv, htime⟩ := hsource
  refine ⟨v, hv, ?_⟩
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  intro k l
  refine (htime k l).elim fun ℓ ht => ?_
  refine ht.elim fun w htdata => ?_
  rcases htdata with ⟨hℓ, hw, hd, _⟩
  refine ⟨ℓ, w, ?_⟩
  have hflux := ae_cutoff_flux_eq_density_ratio q G.metric α hΩ₀ hΩ₀c hΩ₀s
    (H k l) (fun j p => K k l j p) (Lp.memLp (H k l)) (fun j => Lp.memLp (K k l j))
    (fun t => v k l t) (hv k l) (hK k l) hη
  refine (exists_lp_scalar_source_of_cutoff_flux q hG
    isCompact_Icc hreg α hΩ₀ hΩ₀c hΩ₀s (μ := μ) Measure.restrict_le_self
    (H k l) (K k l) (v k l) ℓ hη hηs (hK k l) (Q k l) (B k l)
    (hQ k l) (hB k l) hℓ hflux).elim fun β hβ => ?_
  refine hβ.elim fun f hfdata => ?_
  exact ⟨β, f, hw, hd, hfdata.2⟩

private theorem ae_eq_weakPartialLp_of_restrict
    {d : ℕ} {μ ν : Measure ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUV : U ⊆ V) (hνμ : ν ≤ μ) (i : Fin d)
    (F : Lp ℝ 2 (μ.prod (volume.restrict V)))
    (G : Lp ℝ 2 (ν.prod (volume.restrict U)))
    {f g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun z => F (t, z)) (f t) V)
    (hG : ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
      (fun z => G (t, z)) (g t) U)
    (hfg : ∀ᵐ t ∂ν, f t =ᵐ[volume.restrict U] g t) :
    ∀ᵐ t ∂ν, (fun z => F (t, z)) =ᵐ[volume.restrict U] fun z => G (t, z) := by
  exact DifferentialGeometry.Analysis.Sobolev.ae_eq_of_hasWeakPartialDeriv_of_ae_eq
    hU hUV hνμ i hF hG hfg

theorem IsWeakEvolutionSolution.exists_local_fourth_weak_derivative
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
    let μ₀ := (timeMeasure T).restrict (Icc t₀ t₁)
    ∀ H₀ : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
      (∀ i j, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv j
        (fun z => H₀ i j (t, z))
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (u t)) Ω₀) →
      ∀ K₀ : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
          Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
        (∀ i j k, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv k
          (fun z => K₀ i j k (t, z)) (fun z => H₀ i j (t, z)) Ω₀) →
        ∃ L : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
            Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
            Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
          ∀ i j k l, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv l
            (fun z => L i j k l (t, z)) (fun z => K₀ i j k (t, z)) Ω₀ := by
  intro μ₀ H₀ hH₀ K₀ hK₀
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
  have hs₀ : 0 < s₀ := by dsimp [s₀]; linarith only [ht₀]
  have hs₁ : s₁ < T := by dsimp [s₁]; linarith only [ht₁]
  have hs₀t₀ : s₀ < t₀ := by dsimp [s₀]; linarith only [ht₀]
  have ht₁s₁ : t₁ < s₁ := by dsimp [s₁]; linarith only [ht₁]
  have hs₀₁ : s₀ < s₁ := lt_of_lt_of_le hs₀t₀ (ht₀₁.trans ht₁s₁.le)
  have hI : Icc s₀ s₁ ⊆ Icc (0 : ℝ) T :=
    Icc_subset_Icc hs₀.le hs₁.le
  have htarget : Icc t₀ t₁ ⊆ Icc s₀ s₁ :=
    Icc_subset_Icc hs₀t₀.le ht₁s₁.le
  let μ := (timeMeasure T).restrict (Icc s₀ s₁)
  have hμ : μ = volume.restrict (Icc s₀ s₁) :=
    timeMeasure_restrict_Icc_eq_volume_restrict_Icc hI
  obtain ⟨H, K, S, hH, _, hK, _, _, v, hrep, htime⟩ :=
    hu.exists_timeH1_cutoff_hessian_scalar_source hXcont hacont α hΩ hΩc hΩs
      hXsmooth hs₀ hs₁ hs₀₁ hΩ₁ hΩ₁Ω hη hηs
  have hμ₀ : μ₀ = volume.restrict (Icc t₀ t₁) :=
    timeMeasure_restrict_Icc_eq_volume_restrict_Icc
      (Icc_subset_Icc ht₀.le ht₁.le)
  have hμrestrict : (volume.restrict (Icc s₀ s₁)).restrict (Icc t₀ t₁) = μ₀ := by
    rw [Measure.restrict_restrict_of_subset htarget, hμ₀]
  have hμrestrict' : μ.restrict (Icc t₀ t₁) = μ₀ := by
    rw [hμ, hμrestrict]
  have hLexist (i j) : ∃ L : Fin (Module.finrank ℝ EuN) →
        Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ₀.prod (volume.restrict Ω₀)),
      ∀ k l, ∀ᵐ t ∂μ₀, DeGiorgi.HasWeakPartialDeriv l
        (fun z => L k l (t, z))
        (dirichletLocalWeakPartialLp q α hΩ₁ hΩ₁c hΩ₁s k (v i j t)) Ω₀ := by
    obtain ⟨ℓ, w, β, f, hwmass, hwderiv, hpair, hf, hsource⟩ := htime i j
    have hexL := exists_local_dirichlet_second_weak_derivative_of_timeH1_of_measure_eq_volume
      hG hs₀₁.le (hI.trans hreg) q α hΩ₁ hΩ₁c hΩ₁s hs₀t₀ ht₁s₁ hμ
      (v i j) f ℓ β w hwmass hwderiv hpair hsource hΩ₀ hΩ₀₁
    rw [hμrestrict] at hexL
    obtain ⟨L, hL, _⟩ := hexL
    exact ⟨L, hL⟩
  choose L hL using hLexist
  have hsub₀₁ : Ω₀ ⊆ Ω₁ := subset_closure.trans hΩ₀₁
  have hμle : μ₀ ≤ μ := by
    rw [← hμrestrict']
    exact Measure.restrict_le_self
  have hHeq (i j) : ∀ᵐ t ∂μ₀,
      (fun z => H i j (t, z)) =ᵐ[volume.restrict Ω₀] fun z => H₀ i j (t, z) := by
    filter_upwards [(hH i j).filter_mono (ae_mono hμle), hH₀ i j,
      ((Lp.memLp (H i j)).prodMk_left (by norm_num)).filter_mono (ae_mono hμle),
      (Lp.memLp (H₀ i j)).prodMk_left (by norm_num)] with t ht ht₀ hm hm₀
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀
      (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub₀₁ ht) ht₀
      ((hm.mono_measure (Measure.restrict_mono hsub₀₁ le_rfl)).locallyIntegrable (by norm_num))
      (hm₀.locallyIntegrable (by norm_num))
  have hKeq (i j k) : ∀ᵐ t ∂μ₀,
      (fun z => K i j k (t, z)) =ᵐ[volume.restrict Ω₀] fun z => K₀ i j k (t, z) := by
    filter_upwards [(hK i j k).filter_mono (ae_mono hμle), hK₀ i j k, hHeq i j,
      ((Lp.memLp (K i j k)).prodMk_left (by norm_num)).filter_mono (ae_mono hμle),
      (Lp.memLp (K₀ i j k)).prodMk_left (by norm_num)] with t ht ht₀ he hm hm₀
    exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ₀
      (hasWeakPartialDeriv_congr_ae k he
        (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub₀₁ ht)) ht₀
      ((hm.mono_measure (Measure.restrict_mono hsub₀₁ le_rfl)).locallyIntegrable (by norm_num))
      (hm₀.locallyIntegrable (by norm_num))
  have hηderiv : ∀ z ∈ Ω₀, fderiv ℝ η z = 0 := by
    intro z hz
    have heq : η =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (hΩ₀.mem_nhds hz) fun y hy => hηone' y hy
    simpa only [fderiv_const_apply] using heq.fderiv_eq (𝕜 := ℝ)
  have halign (i j k) : ∀ᵐ t ∂μ₀,
      (dirichletLocalWeakPartialLp q α hΩ₁ hΩ₁c hΩ₁s k (v i j t) : EuStd → ℝ)
        =ᵐ[volume.restrict Ω₀] fun z => K i j k (t, z) := by
    have hformula := ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul
      q α hΩ₁ hΩ₁c hΩ₁s (fun t => v i j t) (hrep i j)
      (Lp.memLp (H i j)) (Lp.memLp (K i j k)) k (hK i j k) hη
    filter_upwards [hformula.filter_mono (ae_mono hμle)] with t ht
    have ht' := ht.filter_mono (ae_mono (Measure.restrict_mono hsub₀₁ le_rfl))
    filter_upwards [ht', ae_restrict_mem hΩ₀.measurableSet] with z hz hzm
    simpa only [hηone' z hzm, hηderiv z hzm, zero_apply,
      one_mul, zero_mul, add_zero] using hz
  refine ⟨L, ?_⟩
  intro i j k l
  filter_upwards [hL i j k l, halign i j k, hKeq i j k] with t ht ha he
  exact hasWeakPartialDeriv_congr_ae l (ha.trans he) ht

theorem IsWeakEvolutionSolution.ae_memWkp_four_and_memLp_wkpNorm_interior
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
      MemWkp 4 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀) ∧
      MemLp (fun t => (iteratedWeakSobolevNorm 4 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀).toReal)
        2 (volume.restrict (Icc t₀ t₁)) := by
  let μ := (timeMeasure T).restrict (Icc t₀ t₁)
  have hμ : μ = volume.restrict (Icc t₀ t₁) :=
    timeMeasure_restrict_Icc_eq_volume_restrict_Icc
      (Icc_subset_Icc ht₀.le ht₁.le)
  obtain ⟨H, hH, _⟩ := hu.exists_lp_symmetric_weak_second_deriv
    hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ hΩ₀ hΩ₀Ω
  obtain ⟨K, hK⟩ := hu.exists_local_third_weak_derivative
    hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω H hH
  obtain ⟨L, hL⟩ := hu.exists_local_fourth_weak_derivative
    hXcont hacont α hΩ hΩc hΩs hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω H hH K hK
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞) := by norm_num
  have hKreg (i j k) := ae_memWkp_one_and_memLp_wkpNorm_of_weak_partials
    hΩ₀ hp hp_top (Lp.memLp (K i j k))
    (fun l => Lp.memLp (L i j k l)) (hL i j k)
  have hHreg (i j) := ae_memWkp_succ_and_memLp_wkpNorm_of_weak_partials (m := 1)
    hΩ₀ hp hp_top (Lp.memLp (H i j))
    (fun k => (hKreg i j k).1) (fun k => (hKreg i j k).2) (hK i j)
  rw [← hμ]
  exact ae_memWkp_add_two_and_memLp_wkpNorm_chartInverse_of_weak_second_partials
    q α hΩ hΩc hΩs hΩ₀ (subset_closure.trans hΩ₀Ω)
    ((Lp.memLp u).mono_measure Measure.restrict_le_self) (fun i j p => H i j p) hH
    (fun i j => (hHreg i j).1) (fun i j => (hHreg i j).2)

theorem IsWeakEvolutionSolution.ae_memWkp_four_interior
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
      MemWkp 4 2
        (fun z => H1ComplDirichletToLp q (u t)
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm z))) Ω₀ :=
  (hu.ae_memWkp_four_and_memLp_wkpNorm_interior hXcont hacont α hΩ hΩc hΩs
    hXsmooth ht₀ ht₁ ht₀₁ hΩ₀ hΩ₀Ω).1

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

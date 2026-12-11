module

public import DifferentialGeometry.Analysis.Parabolic.Dirichlet.LocalCoefficientRegularity
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.WeakDerivativeWeight
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


theorem integral_fixed_density_eq_of_weighted_identity
    {D : TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (q : SmoothRiemannianMetric I M) (α : M)
    {J : Set ℝ} (hJ : IsOpen J) (hJD : J ⊆ D.regular)
    {Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hΩ : IsOpen Ω) (hΩs : Ω ⊆ chartTargetEuclid (I := I) α)
    {ν : Measure (ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))} {U F : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ}
    (hU : LocallyIntegrable (fun p => densityOnEuclid (I := I) q α p.2 * U p) ν)
    (hF : LocallyIntegrable F ν) (L : ((ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) → ℝ) → ℝ)
    (hweak : ∀ φ : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ J ×ˢ Ω →
      (∫ p, densityOnEuclid (I := I) (g p.1) α p.2 * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        L φ - ∫ p, F p * φ p ∂ν)
    {φ : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ J ×ˢ Ω) :
    let σ := fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) q α p.2
    let r := fun p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) => densityOnEuclid (I := I) (g p.1) α p.2 / σ p
    (∫ p, σ p * U p * fderiv ℝ φ p (1, 0) ∂ν) = L (fun p => φ p / r p) -
      ∫ p, ((r p)⁻¹ * F p - ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)) * φ p ∂ν := by
  intro σ r
  let G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamilyOn (I := I) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnection (g t)
      metricCompatible := fun t => leviCivitaConnection_isMetricCompatible (g t) }
  have hρ := (Dirichlet.densityOnEuclid_family_contDiffOn (G := G) hG hJD α).mono
    (prod_mono Subset.rfl hΩs)
  have hσ : ContDiffOn ℝ (⊤ : ℕ∞) σ (J ×ˢ Ω) :=
    (densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn (fun p hp => hΩs hp.2)
  have hσne (p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (hp : p ∈ J ×ˢ Ω) : σ p ≠ 0 :=
    (densityOnEuclid_pos q α (hΩs hp.2)).ne'
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r (J ×ˢ Ω) := hρ.div hσ hσne
  have hrne (p : ℝ × (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) (hp : p ∈ J ×ˢ Ω) : r p ≠ 0 :=
    div_ne_zero (densityOnEuclid_pos (g p.1) α (hΩs hp.2)).ne' (hσne p hp)
  apply Sobolev.integral_fderiv_eq_of_weighted_identity
    (hJ.prod hΩ) (1, 0) hU hF hr hrne L
  · intro ψ hψ hψc hψs
    have heq : (∫ p, r p * (σ p * U p) * fderiv ℝ ψ p (1, 0) ∂ν) =
        ∫ p, densityOnEuclid (I := I) (g p.1) α p.2 * U p * fderiv ℝ ψ p (1, 0) ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with p
      by_cases hp : p ∈ J ×ˢ Ω
      · dsimp only [r]
        field_simp [hσne p hp]
      · have hd : fderiv ℝ ψ p = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hp (hψs h))
        simp only [hd, zero_apply, mul_zero]
    rw [heq]
    exact hweak ψ hψ hψc hψs
  · exact hφ
  · exact hφc
  · exact hφs

end DifferentialGeometry.Analysis.Parabolic

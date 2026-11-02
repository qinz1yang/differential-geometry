import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.UniformConvergence
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.VaryingMetricAreaR7A
import DifferentialGeometry.Analysis.InnerProductSpace.UniformQuadraticForm
import DifferentialGeometry.Geometry.Metric.ChartConvergence

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_pos_quadratic_lower (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {C' : Set E} (hC' : IsCompact C') (hCt : C' ⊆ e.target) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ y ∈ C', ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ g.inner (e.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) := by
  let Q : E → E →ₗ[ℝ] E →ₗ[ℝ] ℝ := fun y => chartMetricBilinear g e y
  have hqc : ContinuousOn (fun p : E × E => Q p.1 p.2 p.2) (C' ×ˢ Set.univ) := by
    refine (continuousOn_chart_quadratic g he).mono ?_
    intro p hp
    exact hCt hp.1
  have hqpos : ∀ y ∈ C', ∀ ξ : E, ξ ≠ 0 → 0 < Q y ξ ξ := by
    intro y hy ξ hξ
    have hinj := (bijective_mfderiv_chart_symm he (hCt hy)).1
    have hne : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ ≠ 0 := fun h0 =>
      hξ (hinj (h0.trans ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y).map_zero).symm))
    change 0 < g.inner (e.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
    exact g.pos (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) hne
  obtain ⟨lam, _C, hlam, _hC, hbounds⟩ :=
    DifferentialGeometry.Analysis.exists_uniform_quadratic_form_bounds_of_compact (X := E) (V := E)
      (K := C') hC' hqc hqpos
  exact ⟨lam, hlam, fun y hy ξ => (hbounds y hy ξ).1⟩

theorem relative_metric_tendsto_of_chart_tendsto [T2Space M]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {B : Set M} (hB : IsCompact B)
    (hGn : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ C' : Set E, IsCompact C' →
      C' ⊆ e.target ∩ e.symm ⁻¹' B → ∀ (k : ℕ) (ξ η : E), TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun y => (Gn n).inner (e.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η)))
        (iteratedFDeriv ℝ k (fun y => G.inner (e.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η)))
        atTop C')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ B, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      |(Gn n).inner x v v - G.inner x v v| ≤ ε * G.inner x v v := by
  exact Metric.relative_metric_tendsto_of_chart_tendsto hB hGn hε

theorem area_tendsto_of_chart_metric_tendsto [T2Space M]
    {G : SmoothRiemannianMetric 𝓘(ℝ, E) M} {Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {B : Set M} (hB : IsCompact B)
    (hGn : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ∀ C' : Set E, IsCompact C' →
      C' ⊆ e.target ∩ e.symm ⁻¹' B → ∀ (k : ℕ) (ξ η : E), TendstoUniformlyOn
        (fun n => iteratedFDeriv ℝ k (fun y => (Gn n).inner (e.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η)))
        (iteratedFDeriv ℝ k (fun y => G.inner (e.symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η)))
        atTop C')
    {q : C(closedDisk, M)} (hqB : range q ⊆ B)
    (hqint : IntegrableOn (riemannianAreaDensity G (diskExtension q)) (Metric.closedBall 0 1)) :
    Tendsto (fun n => riemannianDiskArea (Gn n) q) atTop (𝓝 (riemannianDiskArea G q)) :=
  area_tendsto_of_metric_tendsto (fun _ hε => relative_metric_tendsto_of_chart_tendsto hB
    hGn hε) hqB hqint

theorem bilinear_expand (Φ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ξ : E) :
    Φ ξ ξ = ∑ i, ∑ j, (Module.finBasis ℝ E).repr ξ i * (Module.finBasis ℝ E).repr ξ j *
      Φ (Module.finBasis ℝ E i) (Module.finBasis ℝ E j) := by
  exact bilinearForm_expand Φ ξ

theorem bilinear_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (Φ : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ i j, |Φ (Module.finBasis ℝ E i) (Module.finBasis ℝ E j)| ≤ δ) →
    ∀ ξ : E, |Φ ξ ξ| ≤ δ * K ^ 2 * ‖ξ‖ ^ 2 := by
  exact bilinearForm_bound

def chartMetricDiff (H H' : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : OpenPartialHomeomorph M E)
    (y : E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun ξ η : E => H.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η) -
    H'.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η))
    (fun m₁ m₂ η => by
      have hD := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y).map_add m₁ m₂
      erw [hD]
      simp only [map_add, add_apply]
      ring)
    (fun c m η => by
      have hD := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y).map_smul c m
      erw [hD]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring)
    (fun m η₁ η₂ => by
      have hD := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y).map_add η₁ η₂
      erw [hD]
      simp only [map_add]
      ring)
    (fun c m η => by
      have hD := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y).map_smul c η
      erw [hD]
      simp only [map_smul, smul_eq_mul]
      ring)

omit [FiniteDimensional ℝ E] in
theorem chartMetricDiff_apply (H H' : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : OpenPartialHomeomorph M E) (y ξ η : E) :
    chartMetricDiff H H' e y ξ η =
      H.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η) -
      H'.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η) := rfl

theorem chart_relative_estimate (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Gn : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    {C' : Set E} (hC' : IsCompact C') (hCt : C' ⊆ e.target)
    (hconv : ∀ ξ η : E, TendstoUniformlyOn
      (fun n y => (Gn n).inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η))
      (fun y => G.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y η)) atTop C')
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y ∈ C', ∀ ξ : E,
      |(Gn n).inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) -
        G.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)| ≤
      ε * G.inner (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y ξ) := by
  exact chartRelativeEstimate G Gn he hC' hCt hconv hε

omit [FiniteDimensional ℝ E] in
theorem tendstoUniformlyOn_of_iteratedFDeriv_zero_gen {g : ℕ → E → ℝ} {g₀ : E → ℝ}
    {S : Set E}
    (h : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ 0 (g n)) (iteratedFDeriv ℝ 0 g₀)
      atTop S) :
    TendstoUniformlyOn (fun n x => g n x) (fun x => g₀ x) atTop S := by
  exact tendstoUniformlyOn_of_iteratedFDeriv_zero_real h


end DifferentialGeometry.Geometry

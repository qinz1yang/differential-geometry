import Mathlib.MeasureTheory.Function.Jacobian
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.DiskAutomorphismR5
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.SheetContinuationR5
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Uniqueness.FactorRigidity

set_option autoImplicit false
noncomputable section

open Set Filter Function Metric Manifold DifferentialGeometry MeasureTheory ComplexConjugate
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem degree_one_factor_rigidity [T3Space M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ Γ : freeLoop M} {q u : C(closedDisk, M)} (hq : IsMorreyDisk g γ q)
    (hVrank : ∀ W ∈ ball (0 : ℂ) 1,
      Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension q) W))
    {CV : ℝ≥0} (hVLip : ∀ x y, riemannianEDistOf g (diskExtension q x) (diskExtension q y) ≤
      (CV : ℝ≥0∞) * edist x y)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hfiber : ∀ w ∈ closedBall (0 : ℂ) 1, diskExtension q w ∈ range Γ → ‖w‖ = r)
    (hu : IsMorreyDisk g Γ u) (hΓ : IsSmoothEmbeddedLoop (E := E) Γ)
    {CU : ℝ≥0} (hULip : ∀ x y, riemannianEDistOf g (diskExtension u x) (diskExtension u y) ≤
      (CU : ℝ≥0∞) * edist x y)
    (hArea : riemannianArea g (diskExtension u) (ball 0 1) ≤
      riemannianArea g (diskExtension q) (ball 0 r))
    {φ : ℂ → ℂ}
    (han : AnalyticOnNhd ℂ φ (ball 0 1) ∨
      AnalyticOnNhd ℂ (fun z => Complex.conjCLE (φ z)) (ball 0 1))
    (hmaps : MapsTo φ (ball 0 1) (ball 0 r))
    (hfac : ∀ z ∈ ball (0 : ℂ) 1, diskExtension u z = diskExtension q (φ z)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      ((∀ z ∈ ball (0 : ℂ) 1, φ z = (r : ℂ) * diskMobius a c z) ∨
        (∀ z ∈ ball (0 : ℂ) 1, φ z = (r : ℂ) * diskMobius a c (conj z))) := by
  have hULip_used : ∀ x y : ℂ,
      riemannianEDistOf g (diskExtension u x) (diskExtension u y) ≤
        (CU : ℝ≥0∞) * edist x y := hULip
  exact exists_diskMoebius_factor_of_area_le hq.smoothInterior hVrank hVLip hr0 hr1 hfiber
    hu hΓ hArea han hmaps hfac
end DifferentialGeometry.Geometry

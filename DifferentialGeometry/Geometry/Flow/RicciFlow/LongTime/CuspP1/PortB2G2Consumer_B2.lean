import DifferentialGeometry.Geometry.MinimalSurface.Plateau.TransverseHalfDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.GraphAreaStationarity
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ReplacementSeamChart
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.LocalAreaMinimality
import DifferentialGeometry.Topology.Maps.TwoMapLocalCoincidentGerms
import DifferentialGeometry.Topology.Manifold.OpenPartialHomeomorph.InverseRegularity

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold MeasureTheory Metric DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Topology ContDiff Manifold NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem transverse_pair_segment_B2
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u)
    (hdim : Module.finrank ℝ E = 3) {a b : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hb : b ∈ Metric.ball (0 : ℂ) 1)
    (hab : a ≠ b) (heq : diskExtension u a = diskExtension u b)
    (hia : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a))
    (hib : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) b))
    (htrans : Function.Surjective
      ((show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) a).coprod
        (-(show ℂ →L[ℝ] E from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) b)))) :
    ∃ (r : ℝ) (ψ₁ ψ₂ : OpenPartialHomeomorph ℂ ℂ),
      0 < r ∧ ψ₁ 0 = a ∧ ψ₂ 0 = b ∧ Disjoint ψ₁.target ψ₂.target ∧
      ∀ t ∈ Icc (-2 * r) (2 * r),
        diskExtension u (ψ₁ (t : ℂ)) = diskExtension u (ψ₂ (t : ℂ)) := by
  obtain ⟨r, ψ₁, ψ₂, hr, h1, h2, -, -, -, hdisj, hseg, -⟩ :=
    morrey_transverse_paired_halfdisk_flux hu hdim ha hb hab heq hia hib htrans
  exact ⟨r, ψ₁, ψ₂, hr, h1, h2, hdisj, hseg⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem morrey_area_not_lt_of_eqOn_sphere_B2
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {K : ℝ≥0}
    (huLip : ∀ z z', riemannianEDistOf g (u z) (u z') ≤
      (K : ℝ≥0∞) * edist z z')
    {v : ℂ → M} {L : ℝ≥0}
    {b : ℂ} {r : ℝ} (hbr : ‖b‖ + r < 1)
    (hv : ∀ z ∈ closedBall b r, ∀ z' ∈ closedBall b r,
      riemannianEDistOf g (v z) (v z') ≤ (L : ℝ≥0∞) * edist z z')
    (heq : ∀ z ∈ sphere b r, v z = diskExtension u z) :
    ¬ riemannianArea g v (closedBall b r) < riemannianArea g (diskExtension u) (closedBall b r) :=
  not_lt_of_ge (hu.area_closedBall_le_of_eqOn_sphere huLip hbr hv heq)

theorem isOpen_coincident_domain_B2
    {X Y Z : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y]
    [TopologicalSpace Z] [T2Space Z]
    {f : X → Z} {g : Y → Z} (hf : Continuous f) (hg : Continuous g)
    (hlocf : IsLocallyInjective f) (hlocg : IsLocallyInjective g) :
    IsOpen {x : X | ∃ y : Y, f x = g y ∧ Filter.map f (𝓝 x) = Filter.map g (𝓝 y)} := by
  have h := isOpen_fst_image_twoMapCoincidentGerms hf hg hlocf hlocg
  convert h using 1
  ext x
  constructor
  · rintro ⟨y, hxy, hmap⟩
    exact ⟨(x, y), ⟨hxy, hmap⟩, rfl⟩
  · rintro ⟨⟨x', y⟩, ⟨hxy, hmap⟩, rfl⟩
    exact ⟨y, hxy, hmap⟩

end DifferentialGeometry.RicciFlow.LongTime

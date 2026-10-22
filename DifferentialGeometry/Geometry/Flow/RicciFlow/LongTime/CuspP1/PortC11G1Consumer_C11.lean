import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Embeddedness.TwoMapGermClosure
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Restriction.ForwardPhaseScalarContinuationConsumer
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.EqualAreaFoldArc
import DifferentialGeometry.Geometry.MinimalSurface.Boundary.ConormalGraphSide
import DifferentialGeometry.Geometry.MinimalSurface.Boundary.ConormalGraphCauchy
import DifferentialGeometry.Analysis.Elliptic.Planar.BoundaryCauchyUniqueness
import DifferentialGeometry.Analysis.Calculus.Inverse.TwoMapCommonProjection
import DifferentialGeometry.Geometry.HarmonicMap.TwoMapGraphContact

set_option autoImplicit false
noncomputable section

open Set Filter Function Manifold DifferentialGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Geometry DifferentialGeometry.Analysis
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.Within
open DifferentialGeometry.Geometry.ImmersedDiskDivergence.HalfDisk
open scoped Topology ContDiff Manifold NNReal ENNReal ComplexConjugate

namespace DifferentialGeometry.RicciFlow.LongTime

theorem forward_phase_image_germ_pair_C11
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : freeLoop M} {q : C(closedDisk, M)} (hq : IsMorreyDisk G γ q)
    (aOrig : C(closedDisk, M)) {r b : ℝ}
    (hr : 0 < r) (hrb : r < b) (hb : b < 1)
    (hd3 : Module.finrank ℝ E = 3)
    (haOrig : IsMorreyDisk G (diskTrace (affineSubdisk q 0 r)) aOrig)
    (QOriginal A : ℂ → M)
    (hQOriginal : SmoothDiskExtension (E := E) q QOriginal)
    (hA : SmoothDiskExtension (E := E) aOrig A)
    (ψ : ℝ → ℝ) (aForward : C(closedDisk, M)) (φ : ℝ ≃ₜ ℝ)
    (hφ : ContDiff ℝ ∞ (fun t : ℝ => φ t))
    (hp : ∀ t : ℝ, φ (t + 1) = φ t + 1)
    (D : ℂ → ℂ)
    (hbranch : (D = id ∧ aForward = aOrig ∧ ∀ t : ℝ, φ t = ψ t) ∨
      (D = conj ∧ aForward = aOrig.comp ⟨diskReflection, diskReflection.continuous⟩ ∧
        ∀ t : ℝ, φ t = ψ (-t)))
    (F : C(closedDisk, M)) {L : ℝ≥0}
    (hFLip : ∀ z w, riemannianEDistOf G (F z) (F w) ≤ (L : ℝ≥0∞) * edist z w)
    (hFtrace : diskTrace F = diskTrace q)
    (hFarea : riemannianDiskArea G F = riemannianDiskArea G q)
    (t₀ α : ℝ) (χ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    (hseam :
      t₀ ∈ Ioo (0 : ℝ) 1 ∧ 0 < deriv φ t₀ ∧ 0 < α ∧
      (∀ z : ℂ, χ z = r • Complex.diskBoundaryChart
        (diskBoundary (t₀ : loopCircle) : ℂ) (by simp [diskBoundary]) (α • z)) ∧
      Metric.closedBall (0 : ℂ) 1 ⊆ χ.source ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, r / 2 < ‖χ z‖ ∧ ‖χ z‖ < b) ∧
      χ '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) 1 ∧
      let H := ForwardPhaseAnnulus.map r b hφ hp
      let ψAlt : ℂ → ℂ := fun z => (r⁻¹ : ℝ) • χ z
      let ψOuter : ℂ → ℂ := H ∘ χ ∘ conj
      let UAlt : ℂ → M := A ∘ (D ∘ ψAlt)
      let UOuter : ℂ → M := QOriginal ∘ ψOuter
      χ 0 = r • (diskBoundary (t₀ : loopCircle) : ℂ) ∧
      ψAlt 0 = (diskBoundary (t₀ : loopCircle) : ℂ) ∧
      ψOuter 0 = r • (diskBoundary (φ t₀ : loopCircle) : ℂ) ∧
      ContDiffOn ℝ ∞ ψAlt (Metric.ball (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ ψOuter (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ (openHalfDisk 0 (1 / 4) : Set ℂ), Bijective (fderiv ℝ ψAlt z)) ∧
      (∀ z ∈ (openHalfDisk 0 (1 / 4) : Set ℂ), Bijective (fderiv ℝ ψOuter z)) ∧
      MapsTo ψAlt (closedHalfDisk 0 (1 / 4)) (Metric.closedBall (0 : ℂ) 1) ∧
      MapsTo ψAlt (openHalfDisk 0 (1 / 4)) (Metric.ball (0 : ℂ) 1) ∧
      MapsTo ψOuter (closedHalfDisk 0 (1 / 4)) (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ (openHalfDisk 0 (1 / 4) : Set ℂ), r < ‖ψOuter z‖ ∧ ‖ψOuter z‖ < b) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ UAlt (Metric.ball (0 : ℂ) 1) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ UOuter (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ closedHalfDisk 0 (1 / 4), Injective
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) UAlt (closedHalfDisk 0 (1 / 4)) z)) ∧
      (∀ z ∈ closedHalfDisk 0 (1 / 4), Injective
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) UOuter (closedHalfDisk 0 (1 / 4)) z)) ∧
      EqOn (diskExtension F ∘ χ) UAlt (closedHalfDisk 0 (1 / 4)) ∧
      EqOn (diskExtension F ∘ χ ∘ conj) UOuter (closedHalfDisk 0 (1 / 4)) ∧
      (∀ s ∈ Icc (-(1 / 4) : ℝ) (1 / 4), UAlt (s : ℂ) = UOuter (s : ℂ))) :
    ∃ a b : ℂ, a ∈ Metric.ball (0 : ℂ) 1 ∧ b ∈ Metric.ball (0 : ℂ) 1 ∧
      diskExtension (affineSubdisk q 0 r) a = diskExtension aOrig b ∧
      Filter.map (diskExtension (affineSubdisk q 0 r)) (𝓝 a) =
        Filter.map (diskExtension aOrig) (𝓝 b) := by
  obtain ⟨_, -, -, -, _, _, _, -, hA⟩ :=
    IMS03ConsumerAudit.actual_morrey_forward_phase_scalar_continuation
      G hq aOrig hr hrb hb hd3 haOrig QOriginal A hQOriginal hA ψ aForward φ hφ hp D hbranch F
      hFLip hFtrace hFarea t₀ α χ hseam
  obtain ⟨-, -, -, -, -, -, -, -, hB⟩ := hA
  obtain ⟨-, -, -, -, -, -, -, -, hC⟩ := hB
  obtain ⟨-, -, -, -, -, -, -, -, hD⟩ := hC
  obtain ⟨-, -, -, -, -, -, -, _, hE⟩ := hD
  obtain ⟨_, _, -, -, -, -, -, _, hF⟩ := hE
  obtain ⟨_, -, -, -, -, -, -, -, hG⟩ := hF
  obtain ⟨-, -, -, _, -, -, -, -, hH⟩ := hG
  obtain ⟨_, -, -, -, -, -, -, -, hI⟩ := hH
  obtain ⟨_, -, -, h2, h3, h4, h5⟩ := hI
  exact ⟨_, _, h2, h3, h4, h5⟩

end DifferentialGeometry.RicciFlow.LongTime

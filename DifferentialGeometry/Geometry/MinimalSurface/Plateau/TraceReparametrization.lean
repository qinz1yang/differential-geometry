module

public import DifferentialGeometry.Geometry.Measure.Area.AttachmentArea
public import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors

@[expose] public section

noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_disk_trace_eq_area_eq_of_trace_eq_comp [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    {σ : C(loopCircle, loopCircle)} {H : ℝ × loopCircle → M}
    (hH0 : ∀ θ : loopCircle, H (0, θ) = γ (σ θ))
    (hH1 : ∀ θ : loopCircle, H (1, θ) = γ θ)
    {u : C(closedDisk, M)} (htrace : diskTrace u = γ.comp σ)
    (hLip : ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w)
    (hHlip : ∃ K : ℝ≥0, ∀ p q : ℝ × loopCircle,
      riemannianEDistOf g (H p) (H q) ≤ (K : ℝ≥0∞) * edist p q)
    (hHarea : cylinderArea g H = 0) :
    ∃ v ∈ spanningDiskCompetitors g γ, riemannianDiskArea g v = riemannianDiskArea g u := by
  obtain ⟨L, hL⟩ := hLip
  obtain ⟨K, hK⟩ := hHlip
  let U : ℂ → M := diskExtension u
  have hUlip : ∀ z w : ℂ,
      riemannianEDistOf g (U z) (U w) ≤ (L : ℝ≥0∞) * edist z w :=
    diskExtension_riemannian_lipschitz g hL
  have hglue (θ : loopCircle) : U (AddCircle.toCircle θ : ℂ) = H (0, θ) := by
    change diskExtension u (diskBoundary θ) = H (0, θ)
    rw [diskExtension_coe]
    exact (congrArg (fun f : freeLoop M => f θ) htrace).trans (hH0 θ).symm
  obtain ⟨Ka, hKa⟩ := attachDiskAnnulus_riemannian_lipschitz g hUlip hK hglue
  let v : C(closedDisk, M) := ⟨fun z => attachDiskAnnulus U H z,
    (continuous_of_riemannian_lipschitz g hKa).comp continuous_subtype_val⟩
  have hvtrace : diskTrace v = γ := by
    ext θ
    change attachDiskAnnulus U H (AddCircle.toCircle θ : ℂ) = γ θ
    rw [attachDiskAnnulus_boundary, hH1 θ]
  refine ⟨v, ⟨hvtrace, Ka, fun z w => hKa z w⟩, ?_⟩
  rw [riemannianDiskArea_eq_of_extension g v (attachDiskAnnulus U H) (fun _ => rfl),
    attachDiskAnnulus_area g hUlip hK hglue, hHarea, add_zero,
    ← riemannianDiskArea_eq_of_extension g u U (fun z => diskExtension_coe u z)]

end DifferentialGeometry.Geometry

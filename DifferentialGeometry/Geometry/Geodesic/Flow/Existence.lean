import DifferentialGeometry.Geometry.Geodesic.Local.Existence
import DifferentialGeometry.Geometry.Geodesic.Local.Uniqueness

noncomputable section
open Set Filter Bundle Manifold
open scoped Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_unique_geodesic_germ [I.Boundaryless] [CompleteSpace E]
    (g : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    ∃ (γ : ℝ → M) (f : ℝ → TangentBundle I M),
      f 0 = (⟨x, v⟩ : TangentBundle I M) ∧
      (∀ t, (f t).proj = γ t) ∧ γ 0 = x ∧
      IsMIntegralCurveAt f (geodesicVectorFieldChart (I := I) g x) 0 ∧
      ∀ (η : ℝ → M) (h : ℝ → TangentBundle I M),
        h 0 = (⟨x, v⟩ : TangentBundle I M) →
        (∀ t, (h t).proj = η t) →
        IsMIntegralCurveAt h (geodesicVectorFieldChart (I := I) g x) 0 →
        γ =ᶠ[𝓝 (0 : ℝ)] η := by
  obtain ⟨γ, f, hf0, hγf, hγ0, hf, _hgeo⟩ :=
    exists_geodesic_with_initial_velocity_at (I := I) g x v
  have hγf' : ∀ t, (f t).proj = γ t := fun t => congrFun hγf.symm t
  refine ⟨γ, f, hf0, hγf', hγ0, hf, ?_⟩
  intro η h hh0 hηh hh
  have hsource : (f 0).proj ∈ (chartAt H x).source := by
    rw [hf0]
    exact mem_chart_source H x
  have heq := isMIntegralCurveAt_geodesicVectorFieldChart_eventuallyEq
    (I := I) (g := g) (α := x) (t₀ := 0) (f₁ := f) (f₂ := h)
    hsource hf hh (hf0.trans hh0.symm)
  exact heq.mono (fun t ht =>
    (hγf' t).symm.trans ((congrArg Bundle.TotalSpace.proj ht).trans (hηh t)))

end Geodesic
end Riemannian
end Geometry
end DifferentialGeometry

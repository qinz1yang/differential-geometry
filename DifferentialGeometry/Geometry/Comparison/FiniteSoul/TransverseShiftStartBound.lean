module

public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.TransverseShiftBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Manifold Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem dist_transverse_shift_start_le
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) (x : M) (L : ℝ) :
    ∃ ρ > 0, ∀ p : TangentBundle I M, dist x p.proj < ρ → g.inner p.proj p.snd p.snd = 1 →
      ∀ ξ : ℝ → E,
        Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ξ t⟩ : TangentBundle I M)) →
        (∀ t, g.inner (g.geodesicFlow p t).proj (ξ t) (ξ t) = 1) →
        (∀ t, g.inner (g.geodesicFlow p t).proj (ξ t) (g.geodesicFlow p t).snd = 0) →
        ∀ h ∈ Ico 0 ρ, ∀ t ∈ Icc 0 L,
          dist (g.expMap (⟨(g.geodesicFlow p 0).proj, h • ξ 0⟩ : TangentBundle I M))
            (g.expMap (⟨(g.geodesicFlow p t).proj, h • ξ t⟩ : TangentBundle I M)) ≤ t := by
  obtain ⟨ρ, hρ, hb⟩ := dist_transverse_shift_le_dim_two g hr hnorm hsec hdim x L
  refine ⟨ρ, hρ, fun p hxp hp ξ hcont hunit hperp h hh t ht => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, ht.1.trans ht.2⟩
  have := hb p hxp hp ξ hcont hunit hperp h hh 0 h0 t ht
  rwa [zero_sub, abs_neg, abs_of_nonneg ht.1] at this

end DifferentialGeometry.Geometry.FiniteSoul

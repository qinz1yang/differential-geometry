import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulNormalLineBundle
import DifferentialGeometry.Geometry.Comparison.FiniteSoul.SoulSurface
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Metric Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem nonempty_homeomorph_plane_or_normalLineBundle_finite [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) :
    Nonempty (M ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨ ∃ σ : ℤˣ, Nonempty (M ≃ₜ NormalLineBundle σ) := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  obtain ⟨S, -, -, -, hshape, hout⟩ := exists_finite_soul_strict_outward_dim_two g hr hnorm hsec hdim
  exact nonempty_homeomorph_plane_or_normalLineBundle_of_soul g (le_trans (by norm_num) hr) hnorm
    hdim hshape hout

theorem exists_soul_normal_homeomorph_finite [NoncompactSpace M] [ConnectedSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 3 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (hsec : ∀ y : M, ∀ w₁ w₂ : TangentSpace I y, 0 ≤ g.sectionalCurvature y w₁ w₂)
    (hdim : Module.finrank ℝ E = 2) :
    ∃ S : Set M, S.Nonempty ∧ IsCompact S ∧ IsTotallyConvexFinite g S ∧
      ((∃ x, S = {x} ∧ ∃ F : E ≃ₜ M, F 0 = x ∧
          ∀ v, infDist (F v) S = Real.sqrt (g.inner x v v)) ∨
        ∃ (p : TangentBundle I M) (ℓ : ℝ), 0 < ℓ ∧ g.inner p.proj p.snd p.snd = 1 ∧
          g.geodesicFlow p ℓ = p ∧ InjOn (fun t => (g.geodesicFlow p t).proj) (Ico 0 ℓ) ∧
          S = range (fun t => (g.geodesicFlow p t).proj) ∧
          ∃ ν : ℝ → E,
            Continuous (fun t => (⟨(g.geodesicFlow p t).proj, ν t⟩ : TangentBundle I M)) ∧
            (∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (ν t) = 1) ∧
            (∀ t, g.inner (g.geodesicFlow p t).proj (ν t) (g.geodesicFlow p t).snd = 0) ∧
            ∃ σ : ℤˣ, (∀ t, ν (t + ℓ) = ((σ : ℤ) : ℝ) • ν t) ∧
              ∃ F : NormalLineBundle σ ≃ₜ M,
                (∀ t, F (NormalLineBundle.mk σ t 0) = (g.geodesicFlow p (ℓ * t)).proj) ∧
                ∀ q, infDist (F q) S = NormalLineBundle.fiberAbs σ q) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  have hr2 : 2 ≤ r := le_trans (by norm_num) hr
  obtain ⟨S, hSne, hSc, hSconv, hshape, hout⟩ :=
    exists_finite_soul_strict_outward_dim_two g hr hnorm hsec hdim
  refine ⟨S, hSne, hSc, hSconv, ?_⟩
  rcases hshape with ⟨x, rfl⟩ | ⟨p, ℓ, hℓ, hunit, hper, hinj, rfl⟩
  · obtain ⟨F, hF, -⟩ := exists_homeomorph_tangentSpace_exp_of_point_soul g hr2 hnorm x hout
    refine Or.inl ⟨x, rfl, F, ?_, hF⟩
    have h0 := hF 0
    have hz : g.inner x (0 : E) (0 : E) = 0 := by
      have := inner_smul_smul_self_finite g x 0 (0 : E)
      rw [zero_smul, zero_pow two_ne_zero, zero_mul] at this
      exact this
    rw [hz, Real.sqrt_zero, infDist_singleton] at h0
    exact dist_eq_zero.1 h0
  · obtain ⟨ν, hν, hνunit, hνperp, σ, hσ, F, hFd, hF0, -⟩ :=
      exists_homeomorph_normalLineBundle_of_closedGeodesic_soul g hr2 hnorm hdim p hℓ hunit hper hinj
        hout
    exact Or.inr ⟨p, ℓ, hℓ, hunit, hper, hinj, rfl, ν, hν, hνunit, hνperp, σ, hσ, F, hF0, hFd⟩

end DifferentialGeometry.Geometry.FiniteSoul

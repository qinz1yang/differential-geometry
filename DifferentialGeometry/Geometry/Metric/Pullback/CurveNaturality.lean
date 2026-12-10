module

public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.PullbackLocalIso
public import DifferentialGeometry.Geometry.Curvature.Curve

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, F) ∞ N] [T2Space N]

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem riemannianCurveSpeed_comp_localPullMetric
    (G : SmoothRiemannianMetric 𝓘(ℝ, F) N) {f : M → N}
    (hld : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {β : ℝ → M} (s : ℝ)
    (hβ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s) :
    riemannianCurveSpeed G (f ∘ β) s =
      riemannianCurveSpeed (localPullMetric (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) G f hld) β s := by
  have hdf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (β s) :=
    (hld.contMDiff).mdifferentiableAt (by simp)
  unfold riemannianCurveSpeed
  rw [mfderiv_comp s hdf hβ, localPullMetric_inner]
  rfl

variable [BoundarylessManifold 𝓘(ℝ, E) M] [BoundarylessManifold 𝓘(ℝ, F) N]

theorem riemannianCurveCurvature_comp_localPullMetric
    (G : SmoothRiemannianMetric 𝓘(ℝ, F) N) {f : M → N}
    (hld : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) {β : ℝ → M}
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ β)
    (hi : ∀ s, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1 ≠ 0) (s : ℝ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (β s)
        (riemannianCurveCurvature
          (localPullMetric (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) G f hld) β s) =
      riemannianCurveCurvature G (f ∘ β) s := by
  set g' := localPullMetric (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, F)) G f hld with hg'
  have hdf : ∀ u, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (β u) := fun u =>
    (hld.contMDiff).mdifferentiableAt (by simp)
  have hβd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β u := fun u =>
    (hβ u).mdifferentiableAt (by simp)
  have hvel : ∀ u, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (f ∘ β) u 1 =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (β u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β u 1) := fun u => by
    rw [mfderiv_comp u (hdf u) (hβd u)]
    rfl
  have hsp : ∀ u, riemannianCurveSpeed G (f ∘ β) u = riemannianCurveSpeed g' β u := fun u =>
    riemannianCurveSpeed_comp_localPullMetric G hld u (hβd u)
  have hT : riemannianCurveUnitTangent G (f ∘ β) =
      fun u => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f (β u) (riemannianCurveUnitTangent g' β u) := by
    funext u
    unfold riemannianCurveUnitTangent
    rw [hsp u, hvel u, map_smul]
  have hTd : DifferentiableAt ℝ (chartRepAt β (riemannianCurveUnitTangent g' β) s) s :=
    (contDiffAt_chartRepAt_of_section
      ((contMDiff_riemannianCurveUnitTangent g' hβ hi).contMDiffAt (x := s))).differentiableAt
      (by simp)
  have hnat := Connection.ParallelTransport.Naturality.covDerivAlong_map_localPullMetric G hld β (riemannianCurveUnitTangent g' β) s
    (hβ s) hTd
  unfold riemannianCurveCurvature
  rw [hT, ← hsp s, map_smul, hnat]
  rfl

end DifferentialGeometry.Geometry

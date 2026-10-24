import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.CoefficientPullback
import DifferentialGeometry.Analysis.Integration.L2.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.Realization.Basic
import DifferentialGeometry.Geometry.Connection.TensorNabla.Differentiability.Tensor
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.Riemann.Ricci
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic
import DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import DifferentialGeometry.Geometry.Curve.Reparametrization

noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem smoothOn_time_translate {c : CurveMap M} {J K : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (τ : ℝ)
    (hmap : MapsTo (fun t : ℝ => t + τ) K J) :
    CurveMap.SmoothOn (I := I) (fun z t => c z (t + τ)) K := by
  simpa [CurveMap.SmoothOn, CurveMap.lift] using
    (DifferentialGeometry.Geometry.contMDiffOn_comp_affine_time
      (f := fun p : ℝ × ℝ => c.lift p.1 p.2) (J := J) (K := K)
      (c := (1 : ℝ)) (d := τ) (n := ∞) (by simpa using hmap) hc)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem velocity_time_translate {c : CurveMap M} {J K : Set ℝ}
    (τ : ℝ) (hmap : MapsTo (fun t : ℝ => t + τ) K J)
    {x t : ℝ}
    (houter : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c.lift x) J (t + τ))
    (hK : UniqueDiffWithinAt ℝ K t) :
    CurveMap.velocity (I := I) (fun z s => c z (s + τ)) K x t =
      c.velocity (I := I) J x (t + τ) := by
  have hlift : CurveMap.lift (fun z s => c z (s + τ)) x = fun s => c.lift x (s + τ) := rfl
  rw [CurveMap.velocity, CurveMap.velocity, hlift]
  have h := DifferentialGeometry.Geometry.mfderivWithin_comp_affine_apply_one
    (γ := c.lift x) (J := J) (K := K) (c := (1 : ℝ)) (d := τ)
    (by simpa using hmap) hK (by simpa using houter)
  have hfun : (fun s : ℝ => c.lift x (1 * s + τ)) = fun s => c.lift x (s + τ) := by
    funext s
    rw [one_mul]
  have harg : (1 : ℝ) * t + τ = t + τ := by rw [one_mul]
  rw [hfun, harg] at h
  simpa only [one_smul] using h

theorem IsSolutionOn.time_translate {c : CurveMap M}
    {g : ℝ → SmoothRiemannianMetric I M} {J K : Set ℝ}
    (hc : c.IsSolutionOn (I := I) g J) (τ : ℝ)
    (hmap : MapsTo (fun t : ℝ => t + τ) K J) (hK : UniqueDiffOn ℝ K) :
    CurveMap.IsSolutionOn (I := I) (fun z t => c z (t + τ))
      (fun t => g (t + τ)) K := by
  refine ⟨smoothOn_time_translate hc.smooth τ hmap, ?_, ?_⟩
  · intro x t ht
    exact hc.immersed x (t + τ) (hmap ht)
  · intro x t ht
    have htime := (c.time_slice_contMDiffWithinAt J hc.smooth x
      (t + τ) (hmap ht)).mdifferentiableWithinAt (by simp)
    rw [velocity_time_translate τ hmap htime (hK t ht)]
    exact hc.equation x (t + τ) (hmap ht)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem parabolic_equation_time_translate {c : CurveMap M}
    {g : ℝ → SmoothRiemannianMetric I M} {J K : Set ℝ}
    (hc : c.SmoothOn (I := I) J)
    (heq : ∀ x t, t ∈ J → c.velocity (I := I) J x t =
      c.speed g x t ^ (-2 : ℤ) • c.Dx g c.X x t)
    (τ : ℝ) (hmap : MapsTo (fun t : ℝ => t + τ) K J)
    (hK : UniqueDiffOn ℝ K) :
    ∀ x t, t ∈ K →
      CurveMap.velocity (I := I) (fun z s => c z (s + τ)) K x t =
        CurveMap.speed (I := I) (fun z s => c z (s + τ))
            (fun s => g (s + τ)) x t ^ (-2 : ℤ) •
          CurveMap.Dx (I := I) (fun z s => c z (s + τ))
            (fun s => g (s + τ))
            (CurveMap.X (I := I) (fun z s => c z (s + τ))) x t := by
  intro x t ht
  have htime := (c.time_slice_contMDiffWithinAt J hc x
    (t + τ) (hmap ht)).mdifferentiableWithinAt (by simp)
  rw [velocity_time_translate τ hmap htime (hK t ht)]
  exact heq x (t + τ) (hmap ht)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

end

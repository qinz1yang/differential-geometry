module

public import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
public import DifferentialGeometry.Geometry.Connection.SourceSectionPairing
public import DifferentialGeometry.Geometry.Metric.SourceTangent
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem sourceSectionCovariantDerivative_ambient
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : A → M} {z : A}
    (hU : ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) 1 U z)
    (Y : ∀ p : M, TangentSpace 𝓘(ℝ, E) p)
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun p => TotalSpace.mk' E p (Y p))) (v : A) :
    sourceSectionCovariantDerivative g U (fun q => Y (U q)) z v =
      (leviCivitaConnection g) Y (U z) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U z v) := by
  let line : ℝ → A := fun t => z + t • v
  have hl : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t => U (line t)) 0 :=
    (show ContMDiffAt 𝓘(ℝ, A) 𝓘(ℝ, E) 1 U (line 0) by simpa [line] using hU).comp 0
      (hl.contMDiff.contMDiffAt.of_le (by simp))
  have hX : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun p => TotalSpace.mk' E p (Y p)) (U (line 0)) :=
    hY.mdifferentiable (by simp) (U (line 0))
  have hvel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => U (line t)) 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U z v :=
    source_mfderiv_line (I := 𝓘(ℝ, E)) (r := U)
      (hU.mdifferentiableAt (by simp)) v
  have hchain :
      (covDerivAlong (I := 𝓘(ℝ, E)) g (fun t => U (line t))
        (fun t => Y (U (line t))) 0 : E) =
      (leviCivitaConnection g) Y (U (line 0))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => U (line t)) 0 (1 : ℝ)) :=
    Comparison.Variation.Covariant.covDerivAlong_eq_leviCivita_of_eventuallyEq (I := 𝓘(ℝ, E))
      (X := Y) (V := fun t => Y (U (line t)))
      g (fun t => U (line t)) 0 hγ hX (Eventually.of_forall (fun _ => rfl))
  change (covDerivAlong (I := 𝓘(ℝ, E)) g (fun t => U (line t))
    (fun t => Y (U (line t))) 0 : E) = _
  rw [hchain, hvel]
  let B : M → E →L[ℝ] E := fun p => (leviCivitaConnection g) Y p
  change B (U (line 0)) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U z v) =
    B (U z) (mfderiv 𝓘(ℝ, A) 𝓘(ℝ, E) U z v)
  have hline0 : line 0 = z := by simp only [line, zero_smul, add_zero]
  rw [hline0]

end DifferentialGeometry.Geometry

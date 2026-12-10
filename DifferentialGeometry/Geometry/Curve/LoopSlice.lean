module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import DifferentialGeometry.Geometry.VectorField.VelocityExtension

public section

noncomputable section

open Bundle Manifold Set Filter Function
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem contDiff_loopSlice {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) : ContDiff ℝ ∞ (fun r : ℝ => γ r z) := by
  obtain ⟨x, -, hx⟩ := DifferentialGeometry.Geometry.VectorField.exists_lift_mem_Icc z
  have h : ContDiff ℝ ∞ (fun r : ℝ => γ r (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) :=
    hγ.comp (contDiff_id.prodMk contDiff_const)
  simpa only [hx] using h

omit [FiniteDimensional ℝ E] in
theorem hasMFDerivWithinAt_loopSlice_of_deriv_eq {γ : ℝ → ContinuousFreeLoop E}
    {X : ℝ → E → E} {t : ℝ} {z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle} {s : Set ℝ}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (hX : X t (γ t z) = deriv (fun r : ℝ => γ r z) t) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r : ℝ => γ r z) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (γ t z))) := by
  have hdiff : DifferentiableAt ℝ (fun r : ℝ => γ r z) t :=
    ((contDiff_loopSlice hγ z).differentiable (by norm_num)).differentiableAt
  have hd : HasDerivAt (fun r : ℝ => γ r z) (deriv (fun r : ℝ => γ r z) t) t :=
    hdiff.hasDerivAt
  rw [hX]
  exact _root_.HasFDerivWithinAt.hasMFDerivWithinAt hd.hasDerivWithinAt.hasFDerivWithinAt

omit [FiniteDimensional ℝ E] in
theorem fderiv_slice_apply_zero_one_eq_deriv {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (q : ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ => γ p.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) q (0, 1) =
      deriv (fun y : ℝ => γ q.1 (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) q.2 := by
  have hΓ : DifferentiableAt ℝ
      (fun p : ℝ × ℝ => γ p.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) q :=
    (hγ.differentiable (by norm_num)).differentiableAt
  have hin : HasFDerivAt (fun y : ℝ => (q.1, y)) (ContinuousLinearMap.inr ℝ ℝ ℝ) q.2 :=
    hasFDerivAt_prodMk_right q.1 q.2
  have hcomp := hΓ.hasFDerivAt.comp q.2 hin
  have hslice : (fun y : ℝ => γ q.1 (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) =
      (fun p : ℝ × ℝ => γ p.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ∘
        (fun y : ℝ => (q.1, y)) := rfl
  rw [← fderiv_apply_one_eq_deriv
    (f := fun y : ℝ => γ q.1 (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (x := q.2), hslice, hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]

omit [FiniteDimensional ℝ E] in
theorem translation_velocity_eq {a b : ℝ} {v : E}
    {X : ℝ → (p : E) → TangentSpace 𝓘(ℝ, E) p}
    (hX : ∀ t ∈ Ico a b, ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun s : ℝ => (ContinuousMap.const (DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) (s • v))
          (z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) (Ici t) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (t • v)))) :
    ∀ t ∈ Ico a b, ∀ _z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle, X t (t • v) = v := by
  intro t ht z
  have h1 : HasFDerivWithinAt (fun s : ℝ => s • v)
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) (Ici t) t := by
    have hd : HasDerivWithinAt (fun s : ℝ => s • v) v (Ici t) t := by
      simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
    simpa only [← ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] using hd.hasFDerivWithinAt
  have h2 := (hX t ht z).hasFDerivWithinAt
  change HasFDerivWithinAt (fun s : ℝ => s • v)
    ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (t • v))) (Ici t) t at h2
  have hval := congrArg (fun L : ℝ →L[ℝ] E => L 1) ((uniqueDiffWithinAt_Ici t).eq h2 h1)
  change (1 : ℝ) • X t (t • v) = (1 : ℝ) • v at hval
  simpa only [one_smul] using hval

end DifferentialGeometry.Geometry

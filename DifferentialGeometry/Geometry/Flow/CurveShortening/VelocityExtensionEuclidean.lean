module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.LoopFamilyVelocityExtension
public import DifferentialGeometry.Geometry.VectorField.VelocityExtension
public import DifferentialGeometry.Geometry.Bundle.Tangent.SmoothSectionExtension
public import DifferentialGeometry.Geometry.Curve.LoopSlice
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Prod

public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem loopFamilyVelocityExtension_modelSpace (a b : ℝ) (γ : ℝ → ContinuousFreeLoop E)
    (hemb : ∀ t, Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => γ t z))
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    (hi : ∀ q : ℝ × ℝ, Function.Injective (fderiv ℝ (Geometry.VectorField.graphLift γ) q)) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b γ := by
  obtain ⟨X, hX, hXeq⟩ := Geometry.VectorField.exists_contDiff_loopFamilyVelocity a b γ hemb hγ hi
  refine ⟨fun t p => (X t p : TangentSpace 𝓘(ℝ, E) p), ?_, ?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Bundle.contMDiff_tangentSection_of_contDiff hX
  · intro t ht z
    exact DifferentialGeometry.Geometry.hasMFDerivWithinAt_loopSlice_of_deriv_eq hγ (hXeq t (Ico_subset_Icc_self ht) z)
  · intro t ht z
    exact DifferentialGeometry.Geometry.hasMFDerivWithinAt_loopSlice_of_deriv_eq hγ (hXeq t (Ioc_subset_Icc_self ht) z)

omit [FiniteDimensional ℝ E] in
private theorem deriv_loopSlice_ne_zero_of_immersedOn {γ : ℝ → ContinuousFreeLoop E}
    {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J) :
    deriv (fun y : ℝ => γ t (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x ≠ 0 := by
  intro hzero
  refine hi x t ht ?_
  simp only [CurveMap.X, CurveMap.lift, curveOfLoopFamily, mfderiv_eq_fderiv]
  exact hzero

omit [FiniteDimensional ℝ E] in
theorem injective_fderiv_graphLift_of_immersedOn {γ : ℝ → ContinuousFreeLoop E}
    (hγ : ContDiff ℝ ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))
    {J : Set ℝ} (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J)
    {x t : ℝ} (ht : t ∈ J) :
    Function.Injective (fderiv ℝ (Geometry.VectorField.graphLift γ) (t, x)) :=
  DifferentialGeometry.Geometry.VectorField.injective_fderiv_graphLift_of_slice_deriv_ne hγ (deriv_loopSlice_ne_zero_of_immersedOn ht hi)

omit [FiniteDimensional ℝ E] in
private theorem contDiff_translationLoops (v : E) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ =>
      (ContinuousMap.const (DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) (q.1 • v))
        (q.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) := by
  have h : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1 • v) :=
    (contDiff_fst : ContDiff ℝ ∞ (fun q : ℝ × ℝ => q.1)).smul contDiff_const
  simpa only [ContinuousMap.const_apply] using h

omit [FiniteDimensional ℝ E] in
theorem loopFamilyVelocityExtension_translation (a b : ℝ) (v : E) :
    LoopFamilyVelocityExtension (I := 𝓘(ℝ, E)) a b
      (fun t : ℝ => ContinuousMap.const (DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) (t • v)) := by
  refine ⟨fun _ p => (v : TangentSpace 𝓘(ℝ, E) p), ?_, ?_, ?_⟩
  · exact DifferentialGeometry.Geometry.Bundle.contMDiff_tangentSection_of_contDiff (X := fun _ _ => v) contDiff_const
  · intro t ht z
    have hd : HasDerivWithinAt (fun s : ℝ => s • v) v (Ici t) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
    exact _root_.HasFDerivWithinAt.hasMFDerivWithinAt hd.hasFDerivWithinAt
  · intro t ht z
    have hd : HasDerivWithinAt (fun s : ℝ => s • v) v (Iic t) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
    exact _root_.HasFDerivWithinAt.hasMFDerivWithinAt hd.hasFDerivWithinAt

end DifferentialGeometry.Geometry.Flow.CurveShortening

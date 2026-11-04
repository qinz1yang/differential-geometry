module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.LinearAlgebra.Trace
public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Geometry.VectorField.Derivation
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorField.LieBracket
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin

@[expose] public section

namespace DifferentialGeometry.Geometry.Connection.Realization

noncomputable section

open scoped Manifold ContDiff Topology
open _root_.Bundle
open DifferentialGeometry.Geometry.VectorField

section Embedding

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

noncomputable def vectorFieldAction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) : M → ℝ :=
  fun x => mvfderiv (I := I) f x (X x)

noncomputable def vectorFieldActionSmooth
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨vectorFieldAction I M X f, by
    convert (smoothVectorFieldActionSmooth I M X f).2 using 1
    ext x
    rfl⟩

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
theorem contMDiffMap_mdifferentiableAt (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
  f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem vectorFieldActionSmooth_add
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) :
    vectorFieldActionSmooth I M X (f + g) =
      vectorFieldActionSmooth I M X f + vectorFieldActionSmooth I M X g := by
  ext x
  exact congrFun (congrArg DFunLike.coe
    (smoothVectorFieldActionSmooth_add I M X f g)) x

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem vectorFieldActionSmooth_smul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    vectorFieldActionSmooth I M X (c • f) =
      c • vectorFieldActionSmooth I M X f := by
  ext x
  exact congrFun (congrArg DFunLike.coe
    (smoothVectorFieldActionSmooth_smul I M X c f)) x

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem vectorFieldActionSmooth_leibniz
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) :
    vectorFieldActionSmooth I M X (f * g) =
      f * vectorFieldActionSmooth I M X g + g * vectorFieldActionSmooth I M X f := by
  ext x
  exact congrFun (congrArg DFunLike.coe
    (smoothVectorFieldActionSmooth_leibniz I M X f g)) x

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem vectorFieldActionSmooth_map_one_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    vectorFieldActionSmooth I M X 1 = 0 := by
  ext x
  exact congrFun (congrArg DFunLike.coe
    (smoothVectorFieldActionSmooth_map_one_eq_zero I M X)) x

noncomputable def embedDeriv
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ := smoothVectorFieldToDerivation I M X

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem embedDeriv_add
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    embedDeriv I M (X + Y) = embedDeriv I M X + embedDeriv I M Y := by
  exact smoothVectorFieldToDerivation_add I M X Y

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem embedDeriv_smul
    (φ : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    embedDeriv I M (φ • X) = φ • embedDeriv I M X := by
  exact smoothVectorFieldToDerivation_smul I M φ X

noncomputable def embedLinearMap :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ := smoothVectorFieldToDerivationLinearMap I M

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem mfderiv_extChartAt_ne_zero
    {x₀ : M} (v : TangentSpace I x₀) (hv : v ≠ 0) :
    mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀ v ≠ 0 := by
  have hmem : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hinv := isInvertible_mfderiv_extChartAt (I := I) hmem
  intro h
  apply hv
  apply hinv.injective
  rw [h, map_zero]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] in
private theorem mvfderiv_continuousLinearMap_self
    (L : E →L[ℝ] ℝ) (x : E) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv (I := 𝓘(ℝ, E)) L x v =
      L (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x v) := by
  rw [L.mdifferentiableAt.mvfderiv]
  rw [writtenInExtChartAt_model_space, modelWithCornersSelf_coe,
    Set.range_id, fderivWithin_univ]
  rw [L.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]
    [IsManifold I ∞ M] in
private theorem mvfderiv_eq_chartFDeriv
    (h : M → ℝ) (x : M) (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x) :
    mvfderiv (I := I) h x =
      (fderivWithin ℝ (h ∘ (extChartAt I x).symm) (Set.range I)
        (extChartAt I x x)).comp
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).toContinuousLinearMap := by
  ext v
  rw [hh.mvfderiv]
  rw [show writtenInExtChartAt I 𝓘(ℝ, ℝ) x h =
      h ∘ (extChartAt I x).symm from by
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id]
    rfl]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem mfderiv_extChartAt_inverse_model
    (x : M) (z : E) :
    tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x).inverse
          ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, E)) (extChartAt I x x)).symm z)) = z := by
  let d := mfderiv I 𝓘(ℝ, E) (extChartAt I x) x
  have hd : d.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source x)
  have hcoord :
      (tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, E)) (extChartAt I x x)).toContinuousLinearMap.comp d =
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).toContinuousLinearMap := by
    rw [show d = mfderiv I 𝓘(ℝ, E) (extChartAt I x) x from rfl,
      mfderiv_extChartAt_self]
    ext v
    rfl
  have hright (w : TangentSpace 𝓘(ℝ, E) (extChartAt I x x)) :
      d (d.inverse w) = w :=
    ((hd.inverse_apply_eq).mp rfl).symm
  calc
    tangentSpaceModelContinuousLinearEquiv (I := I) x
        (d.inverse ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, E)) (extChartAt I x x)).symm z)) =
      tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, E)) (extChartAt I x x)
          (d (d.inverse ((tangentSpaceModelContinuousLinearEquiv
            (I := 𝓘(ℝ, E)) (extChartAt I x x)).symm z))) := by
              exact (DFunLike.congr_fun hcoord _).symm
    _ = z := by
      rw [hright]
      exact (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, E)) (extChartAt I x x)).apply_symm_apply z

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem mfderivWithin_extChartAt_symm_inverse_model
    (x : M) (v : TangentSpace I x) :
    tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (extChartAt I x x)
        ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I)
          (extChartAt I x x)).inverse v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x v := by
  rw [mfderivWithin_extChartAt_symm_inverse_apply]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem mlieBracket_model
    (X Y : (x : M) → TangentSpace I x) (x : M) :
    let φ := extChartAt I x
    let s := Set.range I
    let V' := VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm X s
    let W' := VectorField.mpullbackWithin 𝓘(ℝ, E) I φ.symm Y s
    let V : E → E := fun y =>
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) y (V' y)
    let W : E → E := fun y =>
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) y (W' y)
    tangentSpaceModelContinuousLinearEquiv (I := I) x
        (VectorField.mlieBracket I X Y x) =
      VectorField.lieBracketWithin ℝ V W s (φ x) := by
  dsimp only
  change tangentSpaceModelContinuousLinearEquiv (I := I) x
      (VectorField.mlieBracketWithin I X Y Set.univ x) = _
  rw [VectorField.mlieBracketWithin_apply]
  change tangentSpaceModelContinuousLinearEquiv (I := I) x
      ((mfderiv I 𝓘(ℝ, E) (extChartAt I x) x).inverse
        ((tangentSpaceModelContinuousLinearEquiv
          (I := 𝓘(ℝ, E)) (extChartAt I x x)).symm
        (VectorField.lieBracketWithin ℝ
          (fun y : E => tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) y
            (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm X
              (Set.range I) y))
          (fun y : E => tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) y
            (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm Y
              (Set.range I) y))
          ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x)))) = _
  rw [mfderiv_extChartAt_inverse_model]
  congr 2
  ext y
  simp only [Set.preimage_univ, Set.univ_inter]

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem embedLinearMap_injective :
    Function.Injective (embedLinearMap I M) := by
  exact (smoothVectorFieldToDerivation_injective_lie I M).1

noncomputable def mlieBracketSection
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := smoothVectorFieldBracket I M X Y

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
theorem embedDeriv_mlieBracket
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    embedDeriv I M (mlieBracketSection I M X Y) f =
      embedDeriv I M X (embedDeriv I M Y f) -
      embedDeriv I M Y (embedDeriv I M X f) := by
  have h := Derivation.congr_fun (smoothVectorFieldToDerivation_bracket I M X Y) f
  rw [Derivation.commutator_apply] at h
  exact h

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
theorem embed_bracket_closed
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∃ Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      embedLinearMap I M Z = ⁅embedLinearMap I M X, embedLinearMap I M Y⁆ := by
  refine ⟨smoothVectorFieldBracket I M X Y, ?_⟩
  apply Derivation.ext; intro f
  rw [Derivation.commutator_apply]
  exact Derivation.congr_fun (smoothVectorFieldToDerivation_bracket I M X Y) f

end Embedding

end

end DifferentialGeometry.Geometry.Connection.Realization

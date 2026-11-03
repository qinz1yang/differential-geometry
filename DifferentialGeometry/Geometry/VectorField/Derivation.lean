module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.RingTheory.Derivation.Basic
public import DifferentialGeometry.Geometry.Bundle.Section

@[expose] public section

namespace DifferentialGeometry.Geometry.VectorField

noncomputable section

open scoped Manifold ContDiff Topology
open _root_.Bundle

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def smoothVectorFieldAction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) : M → ℝ :=
  fun x => mvfderiv (I := I) f x (X x)

noncomputable def smoothVectorFieldActionSmooth
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨smoothVectorFieldAction I M X f, show ContMDiff I 𝓘(ℝ, ℝ) ∞
      (smoothVectorFieldAction I M X f) from by
    intro x₀
    have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := f.2
    have htangent : ContMDiff (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (tangentMap I 𝓘(ℝ, ℝ) f) := by
      apply ContMDiff.contMDiff_tangentMap hf
      simp
    have hcomp : ContMDiffAt I (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x => tangentMap I 𝓘(ℝ, ℝ) f ⟨x, X x⟩) x₀ :=
      (htangent.contMDiffAt).comp x₀ (X.contMDiff.contMDiffAt)
    rw [contMDiffAt_totalSpace] at hcomp
    obtain ⟨_, hfiber⟩ := hcomp
    convert hfiber using 1
    ext x
    simp only [smoothVectorFieldAction, mvfderiv, tangentMap,
      trivializationAt_model_space_apply]
    rfl⟩

omit [IsManifold I ∞ M] in
private theorem contMDiffMap_mdifferentiableAt (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) f x :=
  f.contMDiff.contMDiffAt.mdifferentiableAt (by simp)

theorem smoothVectorFieldActionSmooth_add
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) :
    smoothVectorFieldActionSmooth I M X (f + g) =
      smoothVectorFieldActionSmooth I M X f + smoothVectorFieldActionSmooth I M X g := by
  ext x
  change smoothVectorFieldAction I M X (f + g) x =
    smoothVectorFieldAction I M X f x + smoothVectorFieldAction I M X g x
  unfold smoothVectorFieldAction
  rw [show ((f + g : C^∞⟮I, M; ℝ⟯) : M → ℝ) = (f : M → ℝ) + (g : M → ℝ) from rfl]
  rw [mvfderiv_add (contMDiffMap_mdifferentiableAt I M f x)
    (contMDiffMap_mdifferentiableAt I M g x)]
  simp [add_apply]

theorem smoothVectorFieldActionSmooth_smul
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (c : ℝ) (f : C^∞⟮I, M; ℝ⟯) :
    smoothVectorFieldActionSmooth I M X (c • f) =
      c • smoothVectorFieldActionSmooth I M X f := by
  ext x
  change smoothVectorFieldAction I M X (c • f) x = c * smoothVectorFieldAction I M X f x
  unfold smoothVectorFieldAction
  rw [show ((c • f : C^∞⟮I, M; ℝ⟯) : M → ℝ) = c • (f : M → ℝ) from by
    ext y; simp [Pi.smul_apply, smul_eq_mul]]
  have hf := contMDiffMap_mdifferentiableAt I M f x
  have hmfderiv : mfderiv I 𝓘(ℝ, ℝ) (c • (f : M → ℝ)) x = c • mfderiv I 𝓘(ℝ, ℝ) f x :=
    (hf.hasMFDerivAt.const_smul c).mfderiv
  simp only [mvfderiv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    hmfderiv]
  change (NormedSpace.fromTangentSpace _) ((c • mfderiv I 𝓘(ℝ, ℝ) (f : M → ℝ) x) (X x)) =
    c * (NormedSpace.fromTangentSpace _) ((mfderiv I 𝓘(ℝ, ℝ) (f : M → ℝ) x) (X x))
  simp only [NormedSpace.fromTangentSpace]
  exact smul_eq_mul c _

theorem smoothVectorFieldActionSmooth_leibniz
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) :
    smoothVectorFieldActionSmooth I M X (f * g) =
      f * smoothVectorFieldActionSmooth I M X g + g * smoothVectorFieldActionSmooth I M X f := by
  ext x
  change smoothVectorFieldAction I M X (f * g) x =
    (f : M → ℝ) x * smoothVectorFieldAction I M X g x +
    (g : M → ℝ) x * smoothVectorFieldAction I M X f x
  unfold smoothVectorFieldAction
  have hf := contMDiffMap_mdifferentiableAt I M f x
  have hg := contMDiffMap_mdifferentiableAt I M g x
  rw [show ((f * g : C^∞⟮I, M; ℝ⟯) : M → ℝ) = (f : M → ℝ) • (g : M → ℝ) from by
    ext y; simp [Pi.mul_apply, smul_eq_mul]]
  change (mvfderiv (I := I) ((f : M → ℝ) • (g : M → ℝ)) x) (X x) =
    (f : M → ℝ) x * (mvfderiv (I := I) (g : M → ℝ) x) (X x) +
    (g : M → ℝ) x * (mvfderiv (I := I) (f : M → ℝ) x) (X x)
  rw [mvfderiv_smul hf hg]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

theorem smoothVectorFieldActionSmooth_map_one_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothVectorFieldActionSmooth I M X 1 = 0 := by
  ext x
  change smoothVectorFieldAction I M X 1 x = 0
  unfold smoothVectorFieldAction
  rw [show ((1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) = fun (_ : M) => (1 : ℝ) from by ext; simp]
  rw [show mvfderiv (I := I) (fun (_ : M) => (1 : ℝ)) x (X x) =
    ((NormedSpace.fromTangentSpace (1 : ℝ)).toContinuousLinearMap ∘L
      mfderiv I 𝓘(ℝ, ℝ) (fun (_ : M) => (1 : ℝ)) x) (X x) from rfl]
  simp [mfderiv_const]

noncomputable def smoothVectorFieldToDerivation
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ where
  toLinearMap :=
    { toFun := smoothVectorFieldActionSmooth I M X
      map_add' := smoothVectorFieldActionSmooth_add I M X
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        exact smoothVectorFieldActionSmooth_smul I M X c f }
  leibniz' f g := by
    change smoothVectorFieldActionSmooth I M X (f * g) =
      f • smoothVectorFieldActionSmooth I M X g + g • smoothVectorFieldActionSmooth I M X f
    rw [smoothVectorFieldActionSmooth_leibniz I M X f g]
    simp [smul_eq_mul]
  map_one_eq_zero' := by
    change smoothVectorFieldActionSmooth I M X 1 = 0
    exact smoothVectorFieldActionSmooth_map_one_eq_zero I M X

theorem smoothVectorFieldToDerivation_add
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothVectorFieldToDerivation I M (X + Y) =
      smoothVectorFieldToDerivation I M X + smoothVectorFieldToDerivation I M Y := by
  ext f x
  change smoothVectorFieldAction I M (X + Y) f x =
    smoothVectorFieldAction I M X f x + smoothVectorFieldAction I M Y f x
  simp only [smoothVectorFieldAction, ContMDiffSection.coe_add, Pi.add_apply,
    ContinuousLinearMap.map_add]

theorem smoothVectorFieldToDerivation_smul
    (φ : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    smoothVectorFieldToDerivation I M (φ • X) = φ • smoothVectorFieldToDerivation I M X := by
  ext f x
  change smoothVectorFieldAction I M (φ • X) f x =
    ((φ • smoothVectorFieldToDerivation I M X) f : M → ℝ) x
  simp only [smoothVectorFieldAction]
  rw [show (φ • X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = φ x • X x from by
    simp [ContMDiffSection.coe_smulContMDiffMap]]
  rw [ContinuousLinearMap.map_smul]
  change φ x • mvfderiv (I := I) f x (X x) =
    ((φ • smoothVectorFieldToDerivation I M X) f : M → ℝ) x
  simp only [Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

noncomputable def smoothVectorFieldToDerivationLinearMap :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[C^∞⟮I, M; ℝ⟯]
      Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ where
  toFun := smoothVectorFieldToDerivation I M
  map_add' := smoothVectorFieldToDerivation_add I M
  map_smul' := smoothVectorFieldToDerivation_smul I M

section Bracket

variable [CompleteSpace E]

noncomputable def smoothVectorFieldBracket
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨VectorField.mlieBracket I X Y, by
    have hX := X.contMDiff
    have hY := Y.contMDiff
    have : IsManifold I (minSmoothness ℝ 2) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    have : IsManifold I (minSmoothness ℝ 3) M := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    have : IsManifold I ((⊤ : ℕ∞) + 1) M := by
      have : ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) = ∞ := by
        show ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) = ∞
        simp
      exact this ▸ ‹IsManifold I ∞ M›
    exact ContDiff.mlieBracket_vectorField (I := I) (m := (⊤ : ℕ∞)) (n := (⊤ : ℕ∞))
      hX hY (by
        rw [minSmoothness_of_isRCLikeNormedField]
        show ((⊤ : ℕ∞) + 1 : WithTop ℕ∞) ≤ ∞
        simp)⟩

end Bracket

end

end DifferentialGeometry.Geometry.VectorField

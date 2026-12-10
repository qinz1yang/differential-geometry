module

public import DifferentialGeometry.Geometry.Connection.Realization.Tensor0SCurriedSection
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Evaluation

@[expose] public section

noncomputable section

open scoped Manifold ContDiff Topology
open Bundle
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge

namespace DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S


variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

noncomputable def tensor0SPartialEval {s : ℕ}
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (Y : Π b : M, TangentSpace I b) :
    Π b : M, Tensor0SSpace s I b :=
  fun b => tensor0SCurry (I := I) (M := M) s b (T b) (Y b)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
@[simp] theorem tensor0SPartialEval_apply {s : ℕ}
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (Y : Π b : M, TangentSpace I b) (b : M) :
    tensor0SPartialEval I M T Y b =
      tensor0SCurry (I := I) (M := M) s b (T b) (Y b) := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensor0SPartialEval_eq_curriedSection {s : ℕ}
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (Y : Π b : M, TangentSpace I b) (b : M) :
    tensor0SPartialEval I M T Y b = curriedSection I M T b (Y b) := rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem tensor0SPartialEval_toModel_apply {s : ℕ}
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (Y : Π b : M, TangentSpace I b) (b : M) (v : Fin s → E) :
    Tensor0SSpace.toModel (tensor0SPartialEval I M T Y b) v =
      Tensor0SSpace.toModel (T b) (Fin.cons (Y b) v) := by
  change Tensor0SSpace.toModel
      (tensor0SCurry (I := I) (M := M) s b (T b) (Y b)) v =
    Tensor0SSpace.toModel (T b) (Fin.cons (Y b) v)
  exact Multilinear.Bundle.tensor0S_curry_apply_eval (I := I) (M := M)
    (T := T b) (v0 := Y b) (vs := v)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_tensor0SPartialEval {s : ℕ}
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    (hT : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 1) ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel (s + 1) ℝ E)
        (E := fun x : M => Tensor0SSpace (s + 1) I x) b (T b)))
    (Y : Π b : M, TangentSpace I b)
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun x : M => TangentSpace I x) b (Y b))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun x : M => Tensor0SSpace s I x) b
        (tensor0SPartialEval I M T Y b)) := by
  have hCurried : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
        b (curriedSection I M T b)) :=
    (Connection.Realization.contMDiff_curriedSection_iff_section (I := I) (M := M) T).mp hT
  have hApplied : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun x : M => Tensor0SSpace s I x) b
        (curriedSection I M T b (Y b))) :=
    ContMDiff.clm_bundle_apply (𝕜 := ℝ) (n := (∞ : WithTop ℕ∞))
      (F₁ := E) (F₂ := Tensor0SModel s ℝ E)
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => Tensor0SSpace s I x)
      (IM := I) (IB := I)
      (b := id) (ϕ := fun b : M => curriedSection I M T b)
      (v := fun b : M => Y b) hCurried hY
  exact hApplied

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem contMDiff_tensor0SPartialEval_of_smoothSections {s : ℕ}
    (T :
      letI _h_top : TopologicalSpace (TotalSpace (Tensor0SModel (s + 1) ℝ E)
          (fun x : M => Tensor0SSpace (s + 1) I x)) :=
        tensor0SBundleTopology (s + 1)
      Cₛ^∞⟮I; Tensor0SModel (s + 1) ℝ E,
        (fun x : M => Tensor0SSpace (s + 1) I x)⟯)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel s ℝ E)
        (E := fun x : M => Tensor0SSpace s I x) b
        (tensor0SPartialEval I M (fun b => T b) (fun b => Y b) b)) := by
  let _h_top : TopologicalSpace (TotalSpace (Tensor0SModel (s + 1) ℝ E)
      (fun x : M => Tensor0SSpace (s + 1) I x)) :=
    tensor0SBundleTopology (s + 1)
  exact contMDiff_tensor0SPartialEval (I := I) (M := M) (s := s)
    (T := fun b => T b) T.contMDiff (Y := fun b => Y b) Y.contMDiff



end DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S
end

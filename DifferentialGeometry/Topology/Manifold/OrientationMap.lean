module

public import DifferentialGeometry.Topology.Manifold.Orientation
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Module Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H E' H' E'' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]

theorem orientation_map_trans_symm {A B D : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup D] [Module ℝ D] {m : ℕ} (e : A ≃ₗ[ℝ] B)
    (f : B ≃ₗ[ℝ] D) (o : Orientation ℝ D (Fin m)) :
    Orientation.map (Fin m) (e.trans f).symm o =
      Orientation.map (Fin m) e.symm (Orientation.map (Fin m) f.symm o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl


namespace Orientation

theorem map_trans
    {A F G : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    {ι : Type*} (e : A ≃ₗ[ℝ] F) (f : F ≃ₗ[ℝ] G) (o : _root_.Orientation ℝ A ι) :
    _root_.Orientation.map ι (e.trans f) o =
      _root_.Orientation.map ι f (_root_.Orientation.map ι e o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

end Orientation

theorem exists_orientation_map_comp
  {f : M → N} {g : N → P} {x : M}
  (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J K g (f x))
  {o₁ : Orientation ℝ (TangentSpace I x) (Fin 3)}
  {o₂ : Orientation ℝ (TangentSpace J (f x)) (Fin 3)}
  {o₃ : Orientation ℝ (TangentSpace K (g (f x))) (Fin 3)}
  (h₁ : ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (f x),
    (∀ v, L v = mfderiv I J f x v) ∧ Orientation.map (Fin 3) L o₁ = o₂)
  (h₂ : ∃ L : TangentSpace J (f x) ≃ₗ[ℝ] TangentSpace K (g (f x)),
    (∀ v, L v = mfderiv J K g (f x) v) ∧ Orientation.map (Fin 3) L o₂ = o₃) :
  ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace K ((g ∘ f) x),
    (∀ v, L v = mfderiv I K (g ∘ f) x v) ∧ Orientation.map (Fin 3) L o₁ = o₃ := by
  obtain ⟨L₁, hL₁, ho₁⟩ := h₁
  obtain ⟨L₂, hL₂, ho₂⟩ := h₂
  refine ⟨L₁.trans L₂, fun v => ?_, ?_⟩
  · rw [mfderiv_comp_apply x hg hf, LinearEquiv.trans_apply, hL₂, hL₁]
  · rw [Orientation.map_trans, ho₁, ho₂]

theorem exists_orientation_map_of_preservesOrientation
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (e : M ≃ₘ⟮I, J⟯ N) {oM : ManifoldOrientation I M 3} {oN : ManifoldOrientation J N 3}
    (he : e.preservesOrientation oM oN) (x : M) :
    ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace J (e x),
      (∀ v, L v = mfderiv I J e x v) ∧ Orientation.map (Fin 3) L (oM.orientation x) =
        oN.orientation (e x) :=
  ⟨(e.mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv, fun _ => rfl, he x⟩

theorem exists_orientation_map_subtype_val (U : TopologicalSpace.Opens M) (x : U)
    (o : Orientation ℝ (TangentSpace I (x : M)) (Fin 3)) :
    ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (Subtype.val x : M),
      (∀ v, L v = mfderiv I I (Subtype.val : U → M) x v) ∧ Orientation.map (Fin 3) L o = o :=
  ⟨LinearEquiv.refl ℝ E, fun v => (DifferentialGeometry.mfderiv_subtype_val_apply U x v).symm,
    by induction o using Module.Ray.ind with | h v hv => rfl⟩

theorem orientation_map_eq_of_point_eq
  {x : M} {w w' : N} (hw : w = w')
  (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace J w) (L : TangentSpace I x ≃ₗ[ℝ] TangentSpace J w')
  (h : ∀ v, A v = L v) (o : Orientation ℝ (TangentSpace I x) (Fin 3))
  (oN : (w : N) → Orientation ℝ (TangentSpace J w) (Fin 3))
  (hL : Orientation.map (Fin 3) L o = oN w') : Orientation.map (Fin 3) A o = oN w := by
  subst hw
  obtain rfl : A = L := LinearEquiv.ext h
  exact hL

theorem orientedAt_comp {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {I'' : ModelWithCorners ℝ E'' H''} {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H' B] [TopologicalSpace C] [ChartedSpace H'' C]
    {f : A → B} {g : B → C} {x : A} (hf : MDifferentiableAt I I' f x)
    (hg : MDifferentiableAt I' I'' g (f x)) {oA : Orientation ℝ (TangentSpace I x) (Fin 3)}
    {oB : Orientation ℝ (TangentSpace I' (f x)) (Fin 3)}
    {oC : Orientation ℝ (TangentSpace I'' (g (f x))) (Fin 3)}
    (Hf : ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (f x),
      (∀ v, L v = mfderiv I I' f x v) ∧ Orientation.map (Fin 3) L oA = oB)
    (Hg : ∃ L : TangentSpace I' (f x) ≃ₗ[ℝ] TangentSpace I'' (g (f x)),
      (∀ v, L v = mfderiv I' I'' g (f x) v) ∧ Orientation.map (Fin 3) L oB = oC) :
    ∃ L : TangentSpace I x ≃ₗ[ℝ] TangentSpace I'' (g (f x)),
      (∀ v, L v = mfderiv I I'' (g ∘ f) x v) ∧ Orientation.map (Fin 3) L oA = oC := by
  obtain ⟨L₁, h₁, o₁⟩ := Hf
  obtain ⟨L₂, h₂, o₂⟩ := Hg
  refine ⟨L₁.trans L₂, fun v => ?_, ?_⟩
  · rw [mfderiv_comp x hg hf, ContinuousLinearMap.comp_apply, ← h₁, ← h₂]
    rfl
  · rw [Orientation.map_trans, o₁, o₂]

theorem basis_orientation_ne_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b₀ b₁ : Basis (Fin 2) ℝ V) (hfirst : b₁ 0 = b₀ 0) (hsecond : b₁ 1 = -(b₀ 1)) :
    b₀.orientation ≠ b₁.orientation := by
  intro horientation
  have hdet : b₀.det b₁ = -1 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, hfirst, hsecond]
  have hpos := (b₀.orientation_eq_iff_det_pos b₁).mp horientation
  rw [hdet] at hpos
  norm_num at hpos

end DifferentialGeometry.Topology.Manifold

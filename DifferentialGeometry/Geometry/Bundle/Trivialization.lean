module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Topology.Diffeomorph.Restriction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Manifold TopologicalSpace

open scoped Manifold ContDiff Topology

namespace Diffeomorph

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EN HN} {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N]

def _root_.Diffeomorph.opensCongr {U U' : Opens N} (h : U = U') : U ≃ₘ⟮I, I⟯ U' where
  toFun x := ⟨x.1, by rw [← h]; exact x.2⟩
  invFun y := ⟨y.1, by rw [h]; exact y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U' _).mp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp contMDiff_subtype_val

section Pullback

variable {EN HN EN' HN' : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  [TopologicalSpace HN] [NormedAddCommGroup EN'] [NormedSpace ℝ EN']
  [TopologicalSpace HN'] {I : ModelWithCorners ℝ EN HN} {I' : ModelWithCorners ℝ EN' HN'}
  {Dw Dx Bw Bx F : Type*} [TopologicalSpace Dw] [ChartedSpace HN Dw]
  [TopologicalSpace Dx] [ChartedSpace HN' Dx]
  [TopologicalSpace Bw] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Bw]
  [TopologicalSpace Bx] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Bx]
  [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) F]

def trivializationPullback (πw : C(Dw, Bw)) (πx : C(Dx, Bx))
    (α : Dw ≃ₘ⟮I, I'⟯ Dx) (β : Bw ≃ₘ⟮𝓡 2, 𝓡 2⟯ Bx)
    (hcomm : ∀ x, πx (α x) = β (πw x)) (Q : Opens Bx)
    (Ψ : (Opens.comap πx Q) ≃ₘ⟮I', (𝓡 2).prod (𝓡 1)⟯ (Q × F)) :
    (Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q)) ≃ₘ⟮I, (𝓡 2).prod (𝓡 1)⟯
      ((Opens.comap ⟨β, β.continuous⟩ Q) × F) :=
  (opensCongr (I := I) (show Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q) =
      Opens.comap ⟨α, α.continuous⟩ (Opens.comap πx Q) from
    Opens.ext (Set.ext fun x => by
      change β (πw x) ∈ Q ↔ πx (α x) ∈ Q
      rw [hcomm]))).trans
    ((Diffeomorph.restrict (I := I) (J := I') (M := Dw) (N := Dx) (n := ∞) α
        (U := Opens.comap ⟨α, α.continuous⟩ (Opens.comap πx Q))
        (V := Opens.comap πx Q) (fun _ => Iff.rfl)).trans
      (Ψ.trans ((Diffeomorph.restrict (I := 𝓡 2) (J := 𝓡 2) (M := Bw) (N := Bx) (n := ∞) β
          (U := Opens.comap ⟨β, β.continuous⟩ Q) (V := Q) (fun _ => Iff.rfl)).symm.prodCongr
        (Diffeomorph.refl (𝓡 1) F ∞))))

theorem trivializationPullback_fst (πw : C(Dw, Bw)) (πx : C(Dx, Bx))
    (α : Dw ≃ₘ⟮I, I'⟯ Dx) (β : Bw ≃ₘ⟮𝓡 2, 𝓡 2⟯ Bx)
    (hcomm : ∀ x, πx (α x) = β (πw x)) (Q : Opens Bx)
    (Ψ : (Opens.comap πx Q) ≃ₘ⟮I', (𝓡 2).prod (𝓡 1)⟯ (Q × F))
    (hΨ : ∀ x, (Ψ x).1.1 = πx x.1)
    (x : Opens.comap πw (Opens.comap ⟨β, β.continuous⟩ Q)) :
    ((trivializationPullback πw πx α β hcomm Q Ψ x).1).val = πw x.val := by
  change β.symm (Ψ _).1.1 = πw x.val
  exact (congrArg β.symm (hΨ _)).trans
    ((congrArg β.symm (hcomm x.1)).trans (β.symm_apply_apply (πw x.1)))

end Pullback

end Diffeomorph

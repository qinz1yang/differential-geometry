module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import DifferentialGeometry.Analysis.LinearAlgebra.Eigenspace.FixedSubspace

@[expose] public section

section

set_option autoImplicit false

open scoped BigOperators

namespace Submodule

variable {𝕜 E A : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

theorem finrank_finset_sup_le_sum (S : Finset A) (L : A → Submodule 𝕜 E)
    [∀ i, FiniteDimensional 𝕜 (L i)] :
    Module.finrank 𝕜 (S.sup L : Submodule 𝕜 E) ≤ ∑ i ∈ S, Module.finrank 𝕜 (L i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem finrank_finset_sup_span_singleton_sup_le (S : Finset A)
    (L : A → Submodule 𝕜 E) [∀ i, FiniteDimensional 𝕜 (L i)] (x : A → E) :
    Module.finrank 𝕜 (S.sup (fun i => 𝕜 ∙ x i ⊔ L i) : Submodule 𝕜 E) ≤
      ∑ i ∈ S, (Module.finrank 𝕜 (L i) + 1) := by
  apply (finrank_finset_sup_le_sum S (fun i => 𝕜 ∙ x i ⊔ L i)).trans
  apply Finset.sum_le_sum
  intro i hi
  have hx : Module.finrank 𝕜 (𝕜 ∙ x i) ≤ 1 := finrank_span_le_card {x i}
  exact (finrank_add_le_finrank_add_finrank _ _).trans (by omega)

end Submodule

end

section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace ContinuousLinearMap

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem range_id_sub_sum_smul_starProjection_orthogonal_le
    (S : Finset A) (L : A → Submodule 𝕜 H)
    [∀ i, FiniteDimensional 𝕜 (L i)] (w : A → 𝕜)
    (hw : ∑ i ∈ S, w i = 1) :
    (ContinuousLinearMap.id 𝕜 H - ∑ i ∈ S, w i • (L i)ᗮ.starProjection).range ≤ S.sup L := by
  classical
  rintro _ ⟨v, rfl⟩
  have hid : (ContinuousLinearMap.id 𝕜 H - ∑ i ∈ S, w i • (L i)ᗮ.starProjection) v =
      ∑ i ∈ S, w i • (L i).starProjection v := by
    simp only [sub_apply, id_apply, sum_apply, smul_apply, Submodule.starProjection_orthogonal_val,
      smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw, one_smul, sub_sub_cancel]
  simp only [ContinuousLinearMap.coe_coe, hid]
  apply Submodule.sum_mem
  intro i hi
  exact (S.sup L).smul_mem (w i) ((Finset.le_sup (f := L) hi : L i ≤ S.sup L) ((L i).starProjection_apply_mem v))

theorem finrank_range_id_sub_sum_smul_starProjection_orthogonal_le
    (S : Finset A) (L : A → Submodule 𝕜 H)
    [∀ i, FiniteDimensional 𝕜 (L i)] (w : A → 𝕜)
    (hw : ∑ i ∈ S, w i = 1) :
    Module.finrank 𝕜
      (ContinuousLinearMap.id 𝕜 H - ∑ i ∈ S, w i • (L i)ᗮ.starProjection).range ≤
        ∑ i ∈ S, Module.finrank 𝕜 (L i) := by
  exact (Submodule.finrank_mono (range_id_sub_sum_smul_starProjection_orthogonal_le S L w hw)).trans
    (Submodule.finrank_finset_sup_le_sum S L)

end ContinuousLinearMap

namespace Submodule

variable {𝕜 H A : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem sum_smul_starProjection_orthogonal_mapsTo
    (V : Submodule 𝕜 H) (S : Finset A) (L : A → Submodule 𝕜 H)
    [∀ i, FiniteDimensional 𝕜 (L i)] (w : A → 𝕜)
    (hL : ∀ i ∈ S, w i ≠ 0 → L i ≤ V) :
    Set.MapsTo (∑ i ∈ S, w i • (L i)ᗮ.starProjection : H →L[𝕜] H) V V := by
  intro v hv
  simp only [sum_apply, smul_apply, starProjection_orthogonal_val]
  apply V.sum_mem
  intro i hi
  by_cases hwi : w i = 0
  · simp only [hwi, zero_smul]
    exact V.zero_mem
  · exact V.smul_mem _ (V.sub_mem hv (hL i hi hwi ((L i).starProjection_apply_mem v)))

theorem sum_smul_starProjection_orthogonal_apply_of_mem_orthogonal
    (V : Submodule 𝕜 H) (S : Finset A) (L : A → Submodule 𝕜 H)
    [∀ i, FiniteDimensional 𝕜 (L i)] (w : A → 𝕜)
    (hw : ∑ i ∈ S, w i = 1) (hL : ∀ i ∈ S, w i ≠ 0 → L i ≤ V)
    {v : H} (hv : v ∈ Vᗮ) :
    (∑ i ∈ S, w i • (L i)ᗮ.starProjection : H →L[𝕜] H) v = v := by
  classical
  simp only [sum_apply, smul_apply]
  calc
    ∑ i ∈ S, w i • (L i)ᗮ.starProjection v = ∑ i ∈ S, w i • v := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hwi : w i = 0
      · simp only [hwi, zero_smul]
      · rw [starProjection_eq_self_iff.mpr (orthogonal_le (hL i hi hwi) hv)]
    _ = v := by rw [← Finset.sum_smul, hw, one_smul]

end Submodule
end
end

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace Submodule

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]

theorem starProjection_eigenspace_iSup_of_fixed
    (V : Submodule 𝕜 H) (O : H →L[𝕜] H) (s : Set 𝕜) (hs : 1 ∈ s)
    (hfix : ∀ v ∈ V, O v = v) :
    V.starProjection.comp (⨆ a ∈ s, Module.End.eigenspace O.toLinearMap a).starProjection =
      V.starProjection :=
  starProjection_comp_starProjection_of_le (le_iSup_eigenspace_of_fixed V O.toLinearMap s hs hfix)

theorem eigenspace_iSup_starProjection_comp_of_fixed
    (V : Submodule 𝕜 H) (O : H →L[𝕜] H) (s : Set 𝕜) (hs : 1 ∈ s)
    (hfix : ∀ v ∈ V, O v = v) :
    (⨆ a ∈ s, Module.End.eigenspace O.toLinearMap a).starProjection.comp V.starProjection =
      V.starProjection := by
  ext v
  exact starProjection_eq_self_iff.mpr
    (le_iSup_eigenspace_of_fixed V O.toLinearMap s hs hfix (V.starProjection_apply_mem v))

theorem starProjection_weighted_normal_section
    {A : Type*} (V : Submodule 𝕜 H) (S : Finset A)
    (L : A → Submodule 𝕜 H) (x : A → H) (w : A → 𝕜)
    (hw : ∑ i ∈ S, w i = 1)
    (hL : ∀ i ∈ S, w i ≠ 0 → L i ≤ Vᗮ)
    (hx : ∀ i ∈ S, w i ≠ 0 → x i ∈ Vᗮ)
    (s : Set 𝕜) (hs : 1 ∈ s) (z : H) :
    let O : H →L[𝕜] H := ∑ i ∈ S, w i • (L i)ᗮ.starProjection
    let Q := (⨆ a ∈ s, Module.End.eigenspace O.toLinearMap a).starProjection
    V.starProjection (∑ i ∈ S, w i • Q (z - x i)) = V.starProjection z := by
  classical
  let O : H →L[𝕜] H := ∑ i ∈ S, w i • (L i)ᗮ.starProjection
  let Q := (⨆ a ∈ s, Module.End.eigenspace O.toLinearMap a).starProjection
  have hfix (v : H) (hv : v ∈ V) : O v = v :=
    sum_smul_starProjection_orthogonal_apply_of_mem_orthogonal Vᗮ S L w hw hL
      (le_orthogonal_orthogonal V hv)
  have hQ := starProjection_eigenspace_iSup_of_fixed V O s hs hfix
  have hQv (v : H) : V.starProjection (Q v) = V.starProjection v :=
    congrArg (fun A : H →L[𝕜] H => A v) hQ
  change V.starProjection (∑ i ∈ S, w i • Q (z - x i)) = V.starProjection z
  rw [map_sum]
  calc
    ∑ i ∈ S, V.starProjection (w i • Q (z - x i)) = ∑ i ∈ S, w i • V.starProjection z := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hwi : w i = 0
      · simp only [hwi, zero_smul, map_zero]
      · have hz : V.starProjection (x i) = 0 :=
          (V.starProjection_apply_eq_zero_iff).mpr (hx i hi hwi)
        rw [map_smul, hQv, map_sub, hz, sub_zero]
    _ = V.starProjection z := by rw [← Finset.sum_smul, hw, one_smul]

end Submodule

module

public import Mathlib.Order.Preorder.Finite
public import DifferentialGeometry.Topology.SimplicialComplex.MaximalFace

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*}

@[elab_as_elim]
theorem finite_face_induction (P : PreAbstractSimplicialComplex ι → Prop)
    (hEmpty : ∀ K, K.faces = ∅ → P K)
    (hFace : ∀ (K : PreAbstractSimplicialComplex ι) [Finite K.faces]
      (s : Finset ι) (hs : s ∈ K), IsMax (⟨s, hs⟩ : K.faces) → P (faceCostar K s) → P K)
    (K : PreAbstractSimplicialComplex ι) [Finite K.faces] : P K := by
  generalize hn : Nat.card K.faces = n
  induction n using Nat.strong_induction_on generalizing K with
  | h n ih =>
    by_cases he : K.faces = ∅
    · exact hEmpty K he
    · obtain ⟨s, hs⟩ := (Set.toFinite K.faces).exists_maximal (Set.nonempty_iff_ne_empty.mpr he)
      have hmax : IsMax (⟨s, hs.1⟩ : K.faces) := fun t ht ↦ hs.2 t.prop ht
      apply hFace K s hs.1 hmax
      exact ih (Nat.card (faceCostar K s).faces)
        (by rw [← hn]; exact card_faceCostar_lt K s hs.1) (faceCostar K s) rfl

section Geometry
variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

@[elab_as_elim]
theorem finite_geometricFace_induction (P : Geometry.SimplicialComplex 𝕜 E → Prop)
    (hEmpty : ∀ K, K.faces = ∅ → P K)
    (hFace : ∀ (K : Geometry.SimplicialComplex 𝕜 E) [Finite K.faces]
      (s : Finset E), s ∈ K.facets → P (geometricFaceCostar K s) → P K)
    (K : Geometry.SimplicialComplex 𝕜 E) [Finite K.faces] : P K := by
  let Q : PreAbstractSimplicialComplex E → Prop := fun K' =>
    ∀ (L : Geometry.SimplicialComplex 𝕜 E), L.toPreAbstractSimplicialComplex = K' → P L
  have hQ : Q K.toPreAbstractSimplicialComplex := by
    refine finite_face_induction (ι := E) Q ?_ ?_ K.toPreAbstractSimplicialComplex
    · intro K' hK' L hL
      have hfaces : L.faces = K'.faces := by
        rw [hL]
      exact hEmpty L (by simpa [hfaces] using hK')
    · intro K' _ s hs hmax ih L hL
      have hfaces : L.faces = K'.faces := by
        rw [hL]
      have hfin : Finite L.faces := by
        rw [hfaces]
        infer_instance
      have hsL : s ∈ L.faces := by
        rw [hfaces]
        exact SetLike.mem_coe.mp hs
      have hfacet : s ∈ L.facets := by
        refine ⟨hsL, ?_⟩
        intro t ht hst
        have ht' : t ∈ K'.faces := by
          rw [← hfaces]
          exact ht
        exact Finset.Subset.antisymm hst
          (hmax (show (⟨s, hs⟩ : K'.faces) ≤ ⟨t, ht'⟩ from hst))
      have hcostar : P (geometricFaceCostar L s) :=
        ih (geometricFaceCostar L s) (by
          rw [geometricFaceCostar_toPreAbstractSimplicialComplex, hL])
      exact @hFace L hfin s hfacet hcostar
  exact hQ K rfl

end Geometry
end DifferentialGeometry.Topology.SimplicialComplex

import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.PLPiece

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exists_extension_of_eqOn_id
    {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces] {N : Set E} {f : E → E}
    (hfix : EqOn f id N) :
    ∃ F, IsPLHomeomorphOn F K.space K.space ∧ EqOn F f N ∧ EqOn F id (K.space \ N) ∧
      ∃ H : unitInterval × K.space → E, Continuous H ∧
        (∀ x, H (0, x) = x.val) ∧ (∀ x, H (1, x) = F x.val) ∧
        ∀ w, H w ∈ K.space := by
  refine ⟨id, (isPolyhedron_space K).isPLHomeomorphOn_id, ?_, ?_,
    fun w => w.2.val, continuous_subtype_val.comp continuous_snd, ?_, ?_, ?_⟩
  · intro x hx
    exact (hfix hx).symm
  · intro x hx
    rfl
  · intro x
    rfl
  · intro x
    rfl
  · intro w
    exact w.2.property

open Classical in
theorem IsPLHomeomorphOn.exists_extension_of_isPLBall
    {n : ℕ} {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]
    (hK : IsCombinatorialManifold n K) {N : Set E}
    {r : (Fin (n + 1) → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) N)
    (hNK : N ⊆ K.space) {f : E → E} (hf : IsPLHomeomorphOn f N N)
    (hfix : EqOn f id (r '' stdSimplexBoundary n)) :
    ∃ F, IsPLHomeomorphOn F K.space K.space ∧ EqOn F f N ∧ EqOn F id (K.space \ N) ∧
      ∃ H : unitInterval × K.space → E, Continuous H ∧
        (∀ x, H (0, x) = x.val) ∧ (∀ x, H (1, x) = F x.val) ∧
        ∀ w, H w ∈ K.space := by
  classical
  rcases n with _ | m
  · have hsub : Subsingleton N := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨a, ha, hxa⟩ := hr.bijOn.surjOn x.property
      obtain ⟨b, hb, hxb⟩ := hr.bijOn.surjOn y.property
      have hab : a = b := stdSimplex_fin_one_subsingleton ha hb
      exact Subtype.ext (hxa.symm.trans (hab ▸ hxb))
    refine exists_extension_of_eqOn_id fun x hx => ?_
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨f x, hf.bijOn.mapsTo hx⟩ : N) ⟨x, hx⟩)
  · have hN : IsPLBall (m + 1) N := ⟨r, hr⟩
    let Q := closure (K.space \ N)
    have hQ : IsPolyhedron Q := (isPolyhedron_space K).closure_sdiff hN.isPolyhedron
    have hQK : Q ⊆ K.space := closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
    have hmeet : N ∩ Q = r '' stdSimplexBoundary (m + 1) :=
      hK.inter_closure_sdiff_eq_image_stdSimplexBoundary K hr hNK
    have hfixQ : EqOn f id (N ∩ Q) := fun x hx => hfix (hmeet.subset hx)
    have hcover : N ∪ Q = K.space := by
      apply Subset.antisymm (union_subset hNK hQK)
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl hxN
      · exact Or.inr (subset_closure ⟨hx, hxN⟩)
    let F := N.piecewise f id
    have hF : IsPLHomeomorphOn F K.space K.space := by
      rw [← hcover]
      exact hf.piecewise hQ.isPLHomeomorphOn_id hN.isPolyhedron hQ hfixQ
        (hfixQ.image_eq.trans (image_id _))
    let q := Function.invFunOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2)))
    have hqr : ∀ x ∈ N, r (q x) = x := hr.bijOn.invOn_invFunOn.2
    have hqN : MapsTo q N (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) :=
      hr.bijOn.surjOn.mapsTo_invFunOn
    let V : Set (unitInterval × K.space) := {w | w.2.val ∈ N}
    let a : unitInterval × K.space → Fin (m + 2) → ℝ := fun w =>
      (1 - (w.1 : ℝ)) • q w.2.val + (w.1 : ℝ) • q (f w.2.val)
    let J : unitInterval × K.space → E := fun w => r (a w)
    have ha : MapsTo a V (Convexity.StdSimplex.coordinateSet ℝ (Fin (m + 2))) := fun w hw =>
      (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (m + 2))) (hqN hw)
        (hqN (hf.bijOn.mapsTo hw)) (sub_nonneg.mpr w.1.2.2) w.1.2.1 (sub_add_cancel _ _)
    have ht : Continuous (fun w : unitInterval × K.space => (w.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hx : Continuous (fun w : unitInterval × K.space => w.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hqx : ContinuousOn (fun w : unitInterval × K.space => q w.2.val) V :=
      hr.isPiecewiseAffineOn_invFunOn.continuousOn.comp hx.continuousOn (fun _ hw => hw)
    have hqf : ContinuousOn (fun w : unitInterval × K.space => q (f w.2.val)) V :=
      hr.isPiecewiseAffineOn_invFunOn.continuousOn.comp
        (hf.isPiecewiseAffineOn.continuousOn.comp hx.continuousOn (fun _ hw => hw))
        (fun _ hw => hf.bijOn.mapsTo hw)
    have hJ : ContinuousOn J V := hr.isPiecewiseAffineOn.continuousOn.comp
      (((continuous_const.sub ht).continuousOn.smul hqx).add (ht.continuousOn.smul hqf)) ha
    have hV : IsClosed V := hN.isPolyhedron.isClosed.preimage hx
    have hfront' : frontier ((Subtype.val : K.space → E) ⁻¹' N) =
        (Subtype.val : K.space → E) ⁻¹' (r '' stdSimplexBoundary (m + 1)) := by
      rw [frontier_eq_closure_inter_closure,
        (hN.isPolyhedron.isClosed.preimage continuous_subtype_val).closure_eq, ← preimage_compl,
        Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
        Subtype.image_preimage_coe, ← preimage_inter]
      exact congrArg (preimage (Subtype.val : K.space → E)) hmeet
    have hJfix : EqOn J (fun w => w.2.val) (frontier V) := by
      intro w hw
      have hb := continuous_snd.frontier_preimage_subset
        ((Subtype.val : K.space → E) ⁻¹' N) hw
      rw [hfront'] at hb
      have hxN := hV.frontier_subset hw
      change r ((1 - (w.1 : ℝ)) • q w.2.val + (w.1 : ℝ) • q (f w.2.val)) = w.2.val
      rw [hfix hb, id_eq, ← add_smul, sub_add_cancel, one_smul, hqr _ hxN]
    let H : unitInterval × K.space → E := V.piecewise J (fun w => w.2.val)
    have hH : Continuous H := continuous_piecewise hJfix
      (by simpa only [hV.closure_eq] using hJ) hx.continuousOn
    refine ⟨F, hF, N.piecewise_eqOn f id,
      fun x hx => N.piecewise_eq_of_notMem f id hx.2, H, hH, ?_, ?_, ?_⟩
    · intro x
      by_cases hxN : x.val ∈ N
      · rw [show H (0, x) = J (0, x) from ite_eq_left hxN]
        change r ((1 - (0 : ℝ)) • q x.val + (0 : ℝ) • q (f x.val)) = x.val
        simp only [sub_zero, one_smul, zero_smul, add_zero, hqr _ hxN]
      · exact ite_eq_right hxN
    · intro x
      by_cases hxN : x.val ∈ N
      · rw [show H (1, x) = J (1, x) from ite_eq_left hxN]
        change r ((1 - (1 : ℝ)) • q x.val + (1 : ℝ) • q (f x.val)) = F x.val
        simp only [sub_self, zero_smul, one_smul, zero_add, hqr _ (hf.bijOn.mapsTo hxN)]
        exact (N.piecewise_eq_of_mem f id hxN).symm
      · exact (ite_eq_right hxN).trans (N.piecewise_eq_of_notMem f id hxN).symm
    · intro w
      by_cases hw : w.2.val ∈ N
      · rw [show H w = J w from ite_eq_left hw]
        exact hNK (hr.bijOn.mapsTo (ha hw))
      · rw [show H w = w.2.val from ite_eq_right hw]
        exact w.2.property

end DifferentialGeometry.Topology.PiecewiseLinear

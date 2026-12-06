/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.FreeGermVocabulary
public import DifferentialGeometry.Topology.PiecewiseLinear.GluedDoublePointFaces
public import DifferentialGeometry.Topology.PiecewiseLinear.SingularPasting
public import DifferentialGeometry.Topology.PiecewiseLinear.WallChartTransition
public import DifferentialGeometry.Topology.PiecewiseLinear.WallSystemCellTopology

public section

section SingularLocalBody

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasPLDoubleCrossingAt_of_crossing_and_eventually_fiber_subset
    {f : E → F} {P A B : Set E} (hf : ContinuousOn f P) (hAP : A ⊆ P) (hBP : B ⊆ P)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hfA : IsPLHomeomorphOn f A (f '' A)) (hfB : IsPLHomeomorphOn f B (f '' B))
    {y : F} (hy : y ∈ doublePointSet f P) (hcross : HasPLCrossingAt (f '' A) (f '' B) y)
    (hcover : ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ A ∪ B) : HasPLDoubleCrossingAt f P y := by
  have hyAB := (mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hAB
    hfA.bijOn.injOn hfB.bijOn.injOn hcover.self_of_nhds).mp hy
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := hyAB
  refine ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hAB, ?_, ?_, hfA, hfB, hcross, hcover⟩
  · apply mem_nhdsWithin_of_eventually_preimage_subset_union (hf a (hAP ha)) ha hB hAB
    rwa [hfa]
  · apply mem_nhdsWithin_of_eventually_preimage_subset_union (hf b (hBP hb)) hb hA hAB.symm
    rw [hfb]
    simpa only [union_comm] using hcover

theorem hasPLBoundaryDoubleCrossingAt_of_crossing_and_eventually_fiber_subset
    {f : E → F} {P A B : Set E} {M : Set F} (hf : ContinuousOn f P) (hAP : A ⊆ P) (hBP : B ⊆ P)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hfA : IsPLHomeomorphOn f A (f '' A)) (hfB : IsPLHomeomorphOn f B (f '' B))
    {y : F} (hy : y ∈ doublePointSet f P) (hcross : HasPLBoundaryCrossingAt M (f '' A) (f '' B) y)
    (hcover : ∀ᶠ z in 𝓝 y, P ∩ f ⁻¹' {z} ⊆ A ∪ B) : HasPLBoundaryDoubleCrossingAt f P M y := by
  have hyAB := (mem_doublePointSet_iff_mem_image_inter_of_injOn f hAP hBP hAB
    hfA.bijOn.injOn hfB.bijOn.injOn hcover.self_of_nhds).mp hy
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := hyAB
  refine ⟨a, b, A, B, ha, hb, hfa, hfb, hAP, hBP, hAB, ?_, ?_, hfA, hfB, hcross, hcover⟩
  · apply mem_nhdsWithin_of_eventually_preimage_subset_union (hf a (hAP ha)) ha hB hAB
    rwa [hfa]
  · apply mem_nhdsWithin_of_eventually_preimage_subset_union (hf b (hBP hb)) hb hA hAB.symm
    rw [hfb]
    simpa only [union_comm] using hcover

open Classical in
theorem exists_small_piecewiseAffineOn_doublePointSet_crossing_neighborhood [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hdim : Module.finrank ℝ F = 3)
    (f : E → F) (hf : IsPiecewiseAffineOn f K.space) (hloc : IsLocallyInjective (K.space.domRestrict
        f))
    (hcard : ∀ z, (K.space ∩ f ⁻¹' {z}).encard ≤ 2) {y : F} (hy : y ∈ doublePointSet f K.space)
    {V : Set F} (hV : V ∈ 𝓝 y) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → F) (W : Set F) (G : Geometry.SimplicialComplex ℝ F),
      IsPiecewiseAffineOn g K.space ∧ (∀ x, dist (g x) (f x) < ε) ∧
        IsLocallyInjective (K.space.domRestrict g) ∧ (∀ z, (K.space ∩ g ⁻¹' {z}).encard ≤ 2) ∧
          (∀ z ∉ V, g ⁻¹' {z} = f ⁻¹' {z}) ∧ IsOpen W ∧ y ∈ W ∧ closure W ⊆ V ∧
            G.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 1 G ∧
              (∀ z ∈ W, z ∈ doublePointSet g K.space ↔ z ∈ G.space) ∧
                ∀ z ∈ W ∩ doublePointSet g K.space, HasPLDoubleCrossingAt g K.space z := by
  obtain ⟨a, ha, b, hb, hab, hfa, hfb⟩ := hy
  obtain ⟨P, Q, B₀, U, hPQ, hP, hQ, _, hB₀Q, hPB₀, hinjP, _, hU, hyU, hUV, hseam, hinjQ,
    _, _, _, _, _, _, hPa, hB₀b⟩ := exists_isPLBall_patches_at_fiber_pair K hK f hf.continuousOn
        hloc hcard
      ha hb hab hfa hfb (A₀ := univ) (B₀ := univ) Filter.univ_mem Filter.univ_mem hV
  obtain ⟨A, Q₁, B, U₁, _, hA, _, hB, _, hAB, hinjA, hinjB, hU₁, hyU₁, hU₁U, _, _,
    hinner, hmapsU, hAP, hBB₀, _, _, _, _⟩ := exists_isPLBall_patches_at_fiber_pair K hK f
        hf.continuousOn
      hloc hcard ha hb hab hfa hfb hPa hB₀b (hU.mem_nhds hyU)
  have hPK : P ⊆ K.space := hPQ ▸ subset_union_left
  have hQK : Q ⊆ K.space := hPQ ▸ subset_union_right
  have hAK : A ⊆ K.space := hAP.trans hPK
  have hBQ : B ⊆ Q := hBB₀.trans hB₀Q
  have hBK : B ⊆ K.space := hBQ.trans hQK
  have hrepresent : ∀ {C : Set E}, IsPLBall 2 C → InjOn f C → C ⊆ K.space →
      ∃ L : Geometry.SimplicialComplex ℝ F, L.faces.Finite ∧ L.space = f '' C ∧
        IsPLHomeomorphOn f C L.space ∧ IsCombinatorialManifoldWithBoundary 2 L := by
    intro C hC hinjC hCK
    obtain ⟨S, hSfinite, hSC⟩ := hC.isPolyhedron.exists_simplicialComplex
    have : Finite S.faces := hSfinite.to_subtype
    have hfS : IsPiecewiseAffineOn f S.space := by
      rw [hSC]
      exact hf.mono_of_isPolyhedron hC.isPolyhedron hCK
    have hinjS : InjOn f S.space := by rwa [hSC]
    obtain ⟨L, hLfinite, hLspace, hfL⟩ := exists_isPLHomeomorphOn_image S hfS hinjS
    have : Finite L.faces := hLfinite.to_subtype
    rw [hSC] at hfL hLspace
    exact ⟨L, hLfinite, hLspace, hfL, (hC.of_isPLHomeomorphOn
        hfL).isCombinatorialManifoldWithBoundary⟩
  obtain ⟨M, hMfinite, hMA, hfA, hMman⟩ := hrepresent hA hinjA hAK
  obtain ⟨N, hNfinite, hNB, hfB, hNman⟩ := hrepresent hB hinjB hBK
  have : Finite M.faces := hMfinite.to_subtype
  have : Finite N.faces := hNfinite.to_subtype
  have hMU : M.space ⊆ U := by
    rw [hMA]
    rintro z ⟨x, hx, rfl⟩
    exact hmapsU (Or.inl hx)
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp (hU₁.mem_nhds hyU₁)
  obtain ⟨h, G, hh, hclose, hfix, hGfinite, hGspace, hGman, hcross⟩ :=
    exists_small_homeomorph_generalPosition M N hMman hNman hdim hU hMU (lt_min hε hη)
  have hhinj : Function.Injective h := fun _ _ heq => hh.bijOn.injOn (mem_univ _) (mem_univ _) heq
  have hfPQ : IsPiecewiseAffineOn f (P ∪ Q) := by rwa [hPQ]
  have hlocPQ : IsLocallyInjective ((P ∪ Q).domRestrict f) := by rwa [hPQ]
  have hcardPQ : ∀ z, ((P ∪ Q) ∩ f ⁻¹' {z}).encard ≤ 2 := by rwa [hPQ]
  obtain ⟨g, hg, hgloc, hgcard, hgP, hgQ, hgOffP, hgfiber⟩ :=
    exists_piecewiseAffineOn_postcomp_on_polyhedron_of_locallyInjective hfPQ hP.isPolyhedron hQ
      hlocPQ hcardPQ hinjP hh.isPiecewiseAffineOn hhinj hfix hseam hinjQ
  rw [hPQ] at hg hgloc hgcard
  have hgA : IsPLHomeomorphOn g A (h '' M.space) :=
    (hfA.trans (hh.restrict (isPolyhedron_space M) (subset_univ _))).congr (hgP.mono hAP)
  have hgB : IsPLHomeomorphOn g B N.space := hfB.congr (hgQ.mono hBQ)
  let j := Function.invFunOn h univ
  have hjright : ∀ z, h (j z) = z := fun z => hh.bijOn.invOn_invFunOn.2 (mem_univ z)
  have hjcont : Continuous j := continuousOn_univ.mp hh.isPiecewiseAffineOn_invFunOn.continuousOn
  let W := U₁ ∩ j ⁻¹' U₁
  have hW : IsOpen W := hU₁.inter (hU₁.preimage hjcont)
  have hyj : j y ∈ U₁ := by
    apply hηU
    rw [Metric.mem_ball]
    calc dist (j y) y = dist (h (j y)) (j y) := by rw [hjright, dist_comm]
      _ < η := (hclose (j y)).trans_le (min_le_right _ _)
  have hcover : ∀ z ∈ W, K.space ∩ g ⁻¹' {z} ⊆ A ∪ B := by
    intro z hz x hx
    by_cases hxP : x ∈ P
    · have hfx : f x = j z := by
        apply hhinj
        rw [hjright]
        exact (hgP hxP).symm.trans hx.2
      have hxAB := hinner (j z) (subset_closure (show j z ∈ U₁ from hz.2)) ⟨hx.1, hfx⟩
      rcases hxAB with hxA | hxB
      · exact Or.inl hxA
      · exact False.elim (Set.disjoint_left.mp hPB₀ hxP (hBB₀ hxB))
    · have hfx : f x = z := (hgOffP hxP).symm.trans hx.2
      have hxAB := hinner z (subset_closure hz.1) ⟨hx.1, hfx⟩
      exact Or.inr (hxAB.resolve_left (fun hxA => hxP (hAP hxA)))
  have hdouble : ∀ z ∈ W, z ∈ doublePointSet g K.space ↔ z ∈ G.space := by
    intro z hz
    rw [hGspace, ← hgA.image_eq, ← hgB.image_eq]
    exact mem_doublePointSet_iff_mem_image_inter_of_injOn g hAK hBK hAB
      hgA.bijOn.injOn hgB.bijOn.injOn (hcover z hz)
  refine ⟨g, W, G, hg, ?_, hgloc, hgcard, ?_, hW, ⟨hyU₁, hyj⟩, ?_, hGfinite, hGman, hdouble, ?_⟩
  · intro x
    by_cases hxP : x ∈ P
    · rw [hgP hxP]
      exact (hclose (f x)).trans_le (min_le_left _ _)
    · rw [hgOffP hxP, dist_self]
      exact hε
  · intro z hz
    exact hgfiber z (fun hzU => hz (hUV (subset_closure hzU)))
  · exact (closure_mono inter_subset_left).trans (hU₁U.trans (subset_closure.trans hUV))
  · intro z hz
    have hcrossz := hcross z (hGspace ▸ ((hdouble z hz.1).mp hz.2))
    rw [← hgA.image_eq, ← hgB.image_eq] at hcrossz
    apply hasPLDoubleCrossingAt_of_crossing_and_eventually_fiber_subset hg.continuousOn hAK hBK
      hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hAB
      (by rwa [hgA.image_eq]) (by rwa [hgB.image_eq]) hz.2 hcrossz
    filter_upwards [hW.mem_nhds hz.1] with w hw
    exact hcover w hw

end DifferentialGeometry.Topology.PiecewiseLinear
end SingularLocalBody

section GenericDoublePointSheetsBody

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem eq_or_eq_of_encard_le_two {α : Type*} {s : Set α} (h : s.encard ≤ 2) {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) : c = a ∨ c = b := by
  by_contra hne
  push Not at hne
  have h3 : ({a, b, c} : Set α).encard = 3 :=
    Set.encard_eq_three.mpr ⟨a, b, c, hab, hne.1.symm, hne.2.symm, rfl⟩
  have hsub : ({a, b, c} : Set α) ⊆ s := by
    rintro z (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc
  have hle := Set.encard_le_encard hsub
  rw [h3] at hle
  have : (3 : ℕ∞) ≤ 2 := hle.trans h
  norm_num at this

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_sum_eq_one_apply_eq_sum_smul {σ : Finset E}
    (hind : AffineIndependent ℝ ((↑) : σ → E)) (hcard : σ.card = Module.finrank ℝ E + 1)
    {φ : E → F} {A : E →ᵃ[ℝ] F} (hA : ∀ v ∈ σ, A v = φ v) (z : E) :
    ∃ w : E → ℝ, ∑ v ∈ σ, w v = 1 ∧ A z = ∑ v ∈ σ, w v • φ v := by
  classical
  have htop : affineSpan ℝ (Set.range ((↑) : σ → E)) = ⊤ :=
    hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by rw [Fintype.card_coe, hcard])
  have hz : z ∈ affineSpan ℝ (Set.range ((↑) : σ → E)) := by
    rw [htop]
    exact AffineSubspace.mem_top _ _ _
  obtain ⟨w', hw', hzw⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hz
  let w : E → ℝ := fun v => if h : v ∈ σ then w' ⟨v, h⟩ else 0
  have hww : ∀ i : σ, w i = w' i := fun i => dite_eq_left i.2
  refine ⟨w, ?_, ?_⟩
  · rw [← Finset.sum_coe_sort σ w]
    simp only [hww]
    exact hw'
  · have hA' : A z = Finset.univ.affineCombination ℝ (A ∘ ((↑) : σ → E)) w' := by
      rw [hzw, Finset.map_affineCombination _ _ _ hw']
    rw [hA', Finset.affineCombination_eq_linear_combination _ _ _ hw', ← Finset.sum_coe_sort σ]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hww i, Function.comp_apply, hA i i.2]

theorem not_affineIndependent_insert_of_mem_range [DecidableEq E] {σ : Finset E}
    (hind : AffineIndependent ℝ ((↑) : σ → E)) (hcard : σ.card = Module.finrank ℝ E + 1)
    {φ : E → F} {A : E →ᵃ[ℝ] F} (hA : ∀ v ∈ σ, A v = φ v) {v : E} (hv : v ∉ σ) {z : E}
    (hz : φ v = A z) : ¬ AffineIndependent ℝ (fun u : (insert v σ : Finset E) => φ (u : E)) := by
  obtain ⟨w, hw, hAz⟩ := exists_sum_eq_one_apply_eq_sum_smul hind hcard hA z
  exact not_affineIndependent_insert_of_eq_sum hv hw (hz.trans hAz)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem not_affineIndependent_insert_of_eq_lineMap [DecidableEq E] {a b c : E} (hab : a ≠ b)
    (hca : c ≠ a)
    (hcb : c ≠ b) {φ : E → F} {s : ℝ} (hc : φ c = AffineMap.lineMap (φ a) (φ b) s) :
    ¬ AffineIndependent ℝ (fun u : (insert c {a, b} : Finset E) => φ (u : E)) := by
  have hv : c ∉ ({a, b} : Finset E) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hca, hcb⟩
  refine not_affineIndependent_insert_of_eq_sum (w := fun u => if u = a then 1 - s else s) hv
    ?_ ?_
  · rw [Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right hab.symm]
    ring
  · rw [Finset.sum_pair hab, ite_eq_left rfl, ite_eq_right hab.symm, hc, AffineMap.lineMap_apply_module]

end Affine

theorem exists_homeomorph_apply_eq_sub (F : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ, ∀ z, Φ z = F (z - x) :=
  ⟨(Homeomorph.subRight x).trans F.toContinuousLinearEquiv.toHomeomorph, fun _ => rfl⟩

theorem exists_homeomorph_kinkShear (μ μ' : ℝ) :
    ∃ Ψ : ℝ × ℝ ≃ₜ ℝ × ℝ, ∀ q : ℝ × ℝ, Ψ q = (q.1 - μ' * q.2 - μ * max q.2 0, q.2) := by
  let f₁ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 - μ' * q.2 - μ * max q.2 0, q.2)
  let f₂ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + μ' * q.2 + μ * max q.2 0, q.2)
  have hc₁ : Continuous f₁ :=
    ((continuous_fst.sub (continuous_const.mul continuous_snd)).sub
      (continuous_const.mul (continuous_snd.max continuous_const))).prodMk continuous_snd
  have hc₂ : Continuous f₂ :=
    ((continuous_fst.add (continuous_const.mul continuous_snd)).add
      (continuous_const.mul (continuous_snd.max continuous_const))).prodMk continuous_snd
  have hl : Function.LeftInverse f₂ f₁ := fun q => Prod.ext (by simp only [f₁, f₂]; ring) rfl
  have hr : Function.RightInverse f₂ f₁ := fun q => Prod.ext (by simp only [f₁, f₂]; ring) rfl
  exact ⟨⟨⟨f₁, f₂, hl, hr⟩, hc₁, hc₂⟩, fun _ => rfl⟩

section Glued

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem regionGluedMap_of_mem (D : SingularTwoCell M)
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (Rs : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    {Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Rc.space) :
    regionGluedMap D ec Rs φ Rc x = ec.symm (simplicialMap Rs φ x) := by
  classical
  simp only [regionGluedMap, ite_eq_left hx]

end Glued

end DifferentialGeometry.Topology.PiecewiseLinear
end GenericDoublePointSheetsBody

section WallChartLocalPictureBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Ambient

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

theorem IsCommonWallSystem.injOn_chartAffine {Q : Geometry.SimplicialComplex ℝ Ea}
    {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} {BdM C : Set M} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') (i : ι) {s : Finset Ea}
    (hs : s ∈ Q.faces) (hsE : wallSystemCell ρ s ⊆ Eb' i)
    {A : Ea →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)} (hA : ∀ x ∈ wallSystemCell ρ s, ec i x = A (ρ x)) :
    InjOn A (convexHull ℝ (s : Set Ea)) := by
  intro q hq q' hq' hqq
  have hqr : q ∈ range ρ := hsys.rangeEq ▸ Q.convexHull_subset_space hs hq
  have hqr' : q' ∈ range ρ := hsys.rangeEq ▸ Q.convexHull_subset_space hs hq'
  obtain ⟨x, rfl⟩ := hqr
  obtain ⟨x', rfl⟩ := hqr'
  have hx : x ∈ wallSystemCell ρ s := hq
  have hx' : x' ∈ wallSystemCell ρ s := hq'
  have hxx : x = x' := (ec i).injOn (hsys.layerSource i (hsE hx))
    (hsys.layerSource i (hsE hx')) (by rw [hA x hx, hA x' hx', hqq])
  rw [hxx]

theorem IsCommonWallSystem.exists_wallChart_sides {Q : Geometry.SimplicialComplex ℝ Ea}
    {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} {BdM C : Set M} {ι : Type}
    {ec : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)} {Eb Eb' : ι → Set M}
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ec ℓ Eb Eb') (i : ι) {w : Finset Ea}
    (hw : w ∈ wallSystemWalls Q) {y : M} (hyw : y ∈ wallSystemCell ρ w)
    (hyskel : y ∉ wallSystemSkeleton Q ρ) (hyE : y ∈ Eb i) :
    ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧ w ⊆ cm ∧ w ⊆ cp ∧
      ∃ (ν : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ) (U : Set M), IsOpen U ∧ y ∈ U ∧
        U ⊆ (ec i).source ∧ U ⊆ wallSystemCell ρ cm ∪ wallSystemCell ρ cp ∧
        (∀ c ∈ wallSystemCells Q, (U ∩ wallSystemCell ρ c).Nonempty → c = cm ∨ c = cp) ∧
        (∀ w' ∈ wallSystemWalls Q, U ∩ wallSystemCell ρ w' ⊆ wallSystemCell ρ w) ∧
        Disjoint U (wallSystemSkeleton Q ρ) ∧
        (∀ x ∈ U, x ∈ wallSystemCell ρ w ↔ ν (ec i x) = 0) ∧
        (∀ x ∈ U ∩ wallSystemCell ρ cm, ν (ec i x) ≤ 0) ∧
        (∀ x ∈ U ∩ wallSystemCell ρ cp, 0 ≤ ν (ec i x)) ∧
        (∀ x ∈ U, ν (ec i x) < 0 → x ∈ wallSystemCellInt ρ cm) ∧
        ∀ x ∈ U, 0 < ν (ec i x) → x ∈ wallSystemCellInt ρ cp := by
  classical
  obtain ⟨cm, hcm, cp, hcp, hne, hwm, hwp, huniq⟩ := hsys.wallSides w hw
  have hywInt : y ∈ wallSystemCellInt ρ w := by
    by_contra h
    exact hyskel (wallSystemCell_sdiff_subset_wallSystemSkeleton hw ⟨hyw, h⟩)
  have hwcm : wallSystemCell ρ w ⊆ wallSystemCell ρ cm :=
    fun x hx => convexHull_mono (Finset.coe_subset.mpr hwm) hx
  have hwcp : wallSystemCell ρ w ⊆ wallSystemCell ρ cp :=
    fun x hx => convexHull_mono (Finset.coe_subset.mpr hwp) hx
  have hmE : wallSystemCell ρ cm ⊆ Eb' i := hsys.starLayer i cm hcm ⟨y, hwcm hyw, hyE⟩
  have hpE : wallSystemCell ρ cp ⊆ Eb' i := hsys.starLayer i cp hcp ⟨y, hwcp hyw, hyE⟩
  obtain ⟨Am, hAm⟩ := hsys.chartAffine i cm hcm.1 hmE
  obtain ⟨Ap, hAp⟩ := hsys.chartAffine i cp hcp.1 hpE
  have hinjm := hsys.injOn_chartAffine i hcm.1 hmE hAm
  have hinjp := hsys.injOn_chartAffine i hcp.1 hpE hAp
  have hw3 : w.card = 3 := hw.2
  have hwne : w.Nonempty := Finset.card_pos.mp (by rw [hw3]; norm_num)
  obtain ⟨qm, hqmw, hcmeq⟩ := Finset.exists_eq_insert_iff.mpr ⟨hwm, by rw [hcm.2, hw3]⟩
  obtain ⟨qp, hqpw, hcpeq⟩ := Finset.exists_eq_insert_iff.mpr ⟨hwp, by rw [hcp.2, hw3]⟩
  replace hcmeq := hcmeq.symm
  replace hcpeq := hcpeq.symm
  have hqm : qm ∈ cm := by rw [hcmeq]; exact Finset.mem_insert_self qm w
  have hqp : qp ∈ cp := by rw [hcpeq]; exact Finset.mem_insert_self qp w
  have hindm : AffineIndependent ℝ (Am ∘ ((↑) : cm → Ea)) :=
    AffineIndependent.comp_affineMap_of_injOn (Q.indep hcm.1) Am (by rwa [Subtype.range_coe])
  have hindp : AffineIndependent ℝ (Ap ∘ ((↑) : cp → Ea)) :=
    AffineIndependent.comp_affineMap_of_injOn (Q.indep hcp.1) Ap (by rwa [Subtype.range_coe])
  have htopm : affineSpan ℝ (range (Am ∘ ((↑) : cm → Ea))) = ⊤ := by
    rw [hindm.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, hcm.2,
      finrank_euclideanSpace_fin]
  have htopp : affineSpan ℝ (range (Ap ∘ ((↑) : cp → Ea))) = ⊤ := by
    rw [hindp.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_coe, hcp.2,
      finrank_euclideanSpace_fin]
  let bm : AffineBasis cm ℝ (EuclideanSpace ℝ (Fin 3)) := ⟨Am ∘ ((↑) : cm → Ea), hindm, htopm⟩
  let ν : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ := -bm.coord ⟨qm, hqm⟩
  have hνqm : ν (Am qm) = -1 := by
    have h := bm.coord_apply_eq ⟨qm, hqm⟩
    change -(bm.coord ⟨qm, hqm⟩ (Am qm)) = -1
    rw [show Am qm = bm ⟨qm, hqm⟩ from rfl, h]
  have hνv : ∀ v ∈ w, ν (Am v) = 0 := by
    intro v hv
    have hvm : v ∈ cm := hwm hv
    have hvne : (⟨qm, hqm⟩ : cm) ≠ ⟨v, hvm⟩ := by
      intro h
      apply hqmw
      have : qm = v := congrArg Subtype.val h
      rw [this]
      exact hv
    have h := bm.coord_apply_ne hvne
    change -(bm.coord ⟨qm, hqm⟩ (Am v)) = 0
    rw [show Am v = bm ⟨v, hvm⟩ from rfl, h, neg_zero]
  have hνw : ∀ z ∈ convexHull ℝ (w : Set Ea), ν (Am z) = 0 := by
    have hconv : Convex ℝ ((ν.comp Am) ⁻¹' {0}) :=
      (convex_singleton (0 : ℝ)).affine_preimage (ν.comp Am)
    exact fun z hz => convexHull_min (fun v hv => hνv v (Finset.mem_coe.mp hv)) hconv hz
  have hApm : ∀ z ∈ convexHull ℝ (w : Set Ea), Ap z = Am z := by
    intro z hz
    have hzr : z ∈ range ρ := hsys.rangeEq ▸ Q.convexHull_subset_space hw.1 hz
    obtain ⟨x, rfl⟩ := hzr
    rw [← hAp x (hwcp hz), ← hAm x (hwcm hz)]
  have hνcell : ∀ (A : Ea →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)) (q : Ea), q ∉ w →
      (∀ z ∈ convexHull ℝ (w : Set Ea), ν (A z) = 0) →
      ∀ z ∈ convexHull ℝ ((insert q w : Finset Ea) : Set Ea), ∃ θ : ℝ, 0 ≤ θ ∧
        ν (A z) = θ * ν (A q) ∧ (θ = 0 → z ∈ convexHull ℝ (w : Set Ea)) := by
    intro A q hqw hA0 z hz
    rcases exists_combo_of_mem_convexHull_insert hqw hz with rfl | ⟨z', hz', t, ht0, ht1, rfl⟩
    · exact ⟨1, zero_le_one, (one_mul _).symm, fun h => absurd h one_ne_zero⟩
    · refine ⟨1 - t, by linarith, ?_, fun hθ => ?_⟩
      · have h : ν (A (q + t • (z' - q))) = ν (A q) + t * (ν (A z') - ν (A q)) := by
          have hlm : q + t • (z' - q) = AffineMap.lineMap q z' t := by
            rw [AffineMap.lineMap_apply_module']
            abel
          have h2 := AffineMap.apply_lineMap (ν.comp A) q z' t
          rw [AffineMap.lineMap_apply_ring'] at h2
          simp only [AffineMap.comp_apply] at h2
          rw [hlm, h2]
          ring
        rw [h, hA0 z' hz']
        ring
      · have ht : t = 1 := by linarith
        rw [ht, one_smul, add_sub_cancel]
        exact hz'
  have hνAp0 : ∀ z ∈ convexHull ℝ (w : Set Ea), ν (Ap z) = 0 := fun z hz => by
    rw [hApm z hz]
    exact hνw z hz
  have hκne : ν (Ap qp) ≠ 0 := by
    intro hκ
    have hzero : EqOn ν (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ))
        (range (Ap ∘ ((↑) : cp → Ea))) := by
      rintro _ ⟨v, rfl⟩
      simp only [Function.comp_apply, AffineMap.const_apply]
      have hv : (v : Ea) ∈ insert qp w := hcpeq ▸ v.2
      rcases Finset.mem_insert.mp hv with h | h
      · rw [h]
        exact hκ
      · exact hνAp0 v (subset_convexHull ℝ _ (Finset.mem_coe.mpr h))
    have hν0 := AffineMap.ext_on htopp hzero
    have h := hνqm
    rw [hν0, AffineMap.const_apply] at h
    norm_num at h
  have hstar : IsOpen ((ec i).source ∩ wallSystemStar Q ρ w) :=
    (ec i).open_source.inter (isOpen_wallSystemStar hsys.finiteFaces hsys.continuous w)
  have hystar : y ∈ (ec i).source ∩ wallSystemStar Q ρ w :=
    ⟨hsys.layerSource i (hmE (hwcm hyw)), wallSystemCellInt_subset_wallSystemStar hw.1 hywInt⟩
  have hstarsub : wallSystemStar Q ρ w ⊆ wallSystemCell ρ cm ∪ wallSystemCell ρ cp :=
    wallSystemStar_subset_union_wallSystemCell hsys.rangeEq hsys.memCell huniq
  have hνy : ν (ec i y) = 0 := by
    rw [hAm y (hwcm hyw)]
    exact hνw (ρ y) hyw
  have hκpos : 0 < ν (Ap qp) := by
    rcases lt_or_gt_of_ne hκne with hneg | hpos
    · exfalso
      have hopen := (ec i).isOpen_image_of_subset_source hstar inter_subset_left
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (ec i y) ⟨y, hystar, rfl⟩
      obtain ⟨q₀, hq₀⟩ := hwne
      set d : EuclideanSpace ℝ (Fin 3) := Am qm - Am q₀ with hd
      have hνd : ν.linear d = -1 := by
        rw [hd, ← vsub_eq_sub, AffineMap.linear_apply_vsub, vsub_eq_sub, hνqm, hνv q₀ hq₀]
        norm_num
      set t : ℝ := ε / (2 * (‖d‖ + 1)) with ht
      have hden : 0 < 2 * (‖d‖ + 1) := by positivity
      have htpos : 0 < t := div_pos hε hden
      have hmem : ec i y - t • d ∈ Metric.ball (ec i y) ε := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos htpos]
        have h1 : t * ‖d‖ ≤ t * (‖d‖ + 1) := by nlinarith [norm_nonneg d]
        have h2 : t * (‖d‖ + 1) = ε / 2 := by
          rw [ht]
          field_simp
        linarith
      obtain ⟨x, ⟨hxs, hxst⟩, hxeq⟩ := hball hmem
      have hνx : ν (ec i x) = t := by
        rw [hxeq, sub_eq_neg_add, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add, hνy,
          map_neg, map_smul, hνd, smul_eq_mul]
        ring
      rcases hstarsub hxst with hxm | hxp
      · obtain ⟨θ, hθ, heq, -⟩ := hνcell Am qm hqmw hνw (ρ x) (hcmeq ▸ hxm)
        rw [← hAm x hxm, hνqm] at heq
        linarith
      · obtain ⟨θ, hθ, heq, -⟩ := hνcell Ap qp hqpw hνAp0 (ρ x) (hcpeq ▸ hxp)
        rw [← hAp x hxp] at heq
        nlinarith
    · exact hpos
  have hsidem : ∀ x ∈ wallSystemCell ρ cm, ν (ec i x) ≤ 0 ∧
      (ν (ec i x) = 0 → x ∈ wallSystemCell ρ w) := by
    intro x hx
    obtain ⟨θ, hθ, heq, hθw⟩ := hνcell Am qm hqmw hνw (ρ x) (hcmeq ▸ hx)
    rw [← hAm x hx, hνqm] at heq
    refine ⟨by linarith, fun h0 => hθw (by linarith)⟩
  have hsidep : ∀ x ∈ wallSystemCell ρ cp, 0 ≤ ν (ec i x) ∧
      (ν (ec i x) = 0 → x ∈ wallSystemCell ρ w) := by
    intro x hx
    obtain ⟨θ, hθ, heq, hθw⟩ := hνcell Ap qp hqpw hνAp0 (ρ x) (hcpeq ▸ hx)
    rw [← hAp x hx] at heq
    refine ⟨by rw [heq]; positivity, fun h0 => hθw ?_⟩
    rw [heq] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hκne
  let Bad : Set M :=
    (⋃ c ∈ {c | c ∈ wallSystemCells Q ∧ y ∉ wallSystemCell ρ c}, wallSystemCell ρ c) ∪
      (⋃ w' ∈ {w' | w' ∈ wallSystemWalls Q ∧ y ∉ wallSystemCell ρ w'}, wallSystemCell ρ w') ∪
      wallSystemSkeleton Q ρ
  have hBad : IsClosed Bad := by
    refine ((Set.Finite.isClosed_biUnion (hsys.finiteFaces.subset fun c hc => by exact hc.1.1)
      fun c _ => isClosed_wallSystemCell hsys.continuous c).union
      (Set.Finite.isClosed_biUnion (hsys.finiteFaces.subset fun c hc => by exact hc.1.1)
      fun c _ => isClosed_wallSystemCell hsys.continuous c)).union ?_
    exact isClosed_wallSystemSkeleton hsys.finiteFaces hsys.continuous
  let U : Set M := (ec i).source ∩ Badᶜ
  have hyU : y ∈ U := by
    refine ⟨hystar.1, ?_⟩
    rintro ((h | h) | h)
    · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp h
      exact hc.2 hyc
    · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp h
      exact hc.2 hyc
    · exact hyskel h
  have hcellU : ∀ c ∈ wallSystemCells Q, (U ∩ wallSystemCell ρ c).Nonempty → c = cm ∨ c = cp := by
    rintro c hc ⟨x, hxU, hxc⟩
    have hyc : y ∈ wallSystemCell ρ c := by
      by_contra hyc
      exact hxU.2 (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨c, ⟨hc, hyc⟩, hxc⟩)))
    exact huniq c hc (face_subset_of_mem_openSimplex_of_mem_convexHull Q hw.1 hc.1 hywInt hyc)
  have hUsub : U ⊆ wallSystemCell ρ cm ∪ wallSystemCell ρ cp := by
    intro x hxU
    have hcov := iUnion_wallSystemCell_eq_univ hsys.rangeEq hsys.memCell
    have hx : x ∈ ⋃ c ∈ wallSystemCells Q, wallSystemCell ρ c := by rw [hcov]; exact mem_univ x
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    rcases hcellU c hc ⟨x, hxU, hxc⟩ with rfl | rfl
    · exact Or.inl hxc
    · exact Or.inr hxc
  have hwallU : ∀ w' ∈ wallSystemWalls Q, U ∩ wallSystemCell ρ w' ⊆ wallSystemCell ρ w := by
    rintro w' hw' x ⟨hxU, hxw'⟩
    have hyw' : y ∈ wallSystemCell ρ w' := by
      by_contra hyw'
      exact hxU.2 (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨w', ⟨hw', hyw'⟩, hxw'⟩)))
    have hsub := face_subset_of_mem_openSimplex_of_mem_convexHull Q hw.1 hw'.1 hywInt hyw'
    have hw3' : w'.card = 3 := hw'.2
    rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
    exact hxw'
  have hzero : ∀ x ∈ U, x ∈ wallSystemCell ρ w ↔ ν (ec i x) = 0 := by
    intro x hxU
    constructor
    · intro hxw
      rw [hAm x (hwcm hxw)]
      exact hνw (ρ x) hxw
    · intro h0
      rcases hUsub hxU with hxm | hxp
      · exact (hsidem x hxm).2 h0
      · exact (hsidep x hxp).2 h0
  have hint : ∀ c ∈ wallSystemCells Q, ∀ x ∈ U, x ∈ wallSystemCell ρ c → ν (ec i x) ≠ 0 →
      x ∈ wallSystemCellInt ρ c := by
    intro c hc x hxU hxc h0
    by_contra hxi
    obtain ⟨w', hw', hxw'⟩ := mem_iUnion₂.mp (wallSystemCell_sdiff_subset_iUnion_wall hc ⟨hxc, hxi⟩)
    exact h0 ((hzero x hxU).mp (hwallU w' hw' ⟨hxU, hxw'⟩))
  refine ⟨cm, hcm, cp, hcp, hne, hwm, hwp, ν, U, (ec i).open_source.inter hBad.isOpen_compl, hyU,
    inter_subset_left, hUsub, hcellU, hwallU, ?_, hzero, fun x hx => (hsidem x hx.2).1,
    fun x hx => (hsidep x hx.2).1, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hxU hxs => hxU.2 (Or.inr hxs)
  · intro x hxU hneg
    rcases hUsub hxU with hxm | hxp
    · exact hint cm hcm x hxU hxm hneg.ne
    · exact absurd (hsidep x hxp).1 (not_le.mpr hneg)
  · intro x hxU hpos
    rcases hUsub hxU with hxm | hxp
    · exact absurd (hsidem x hxm).1 (not_le.mpr hpos)
    · exact hint cp hcp x hxU hxp hpos.ne'

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end WallChartLocalPictureBody

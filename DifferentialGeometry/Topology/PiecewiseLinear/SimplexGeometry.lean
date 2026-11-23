module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexCorner
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexPush
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink

@[expose] public section

section SimplexAffine

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_isPLHomeomorphOn_affine_of_equiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s : Finset E} {t : Finset F} (hs : AffineIndependent ℝ ((↑) : s → E))
    (ht : AffineIndependent ℝ ((↑) : t → F)) (e : s ≃ t) :
    ∃ A : E →ᵃ[ℝ] F, IsPLHomeomorphOn A (convexHull ℝ (s : Set E))
      (convexHull ℝ (t : Set F)) ∧ ∀ v : s, A v = e v := by
  classical
  let φ : E → F := fun v => if hv : v ∈ s then (e ⟨v, hv⟩ : F) else 0
  let ψ : F → E := fun w => if hw : w ∈ t then (e.symm ⟨w, hw⟩ : E) else 0
  obtain ⟨A, hA⟩ := exists_affineMap_eqOn hs φ
  obtain ⟨B, hB⟩ := exists_affineMap_eqOn ht ψ
  have hAv (v : s) : A v = (e v : F) := by
    simpa only [φ, dite_eq_left v.property, Subtype.coe_eta] using hA v v.property
  have hBw (w : t) : B w = (e.symm w : E) := by
    simpa only [ψ, dite_eq_left w.property, Subtype.coe_eta] using hB w w.property
  have hBA : EqOn (B.comp A) (AffineMap.id ℝ E) (s : Set E) := by
    intro v hv
    change B (A v) = v
    rw [hAv ⟨v, hv⟩, hBw, e.symm_apply_apply]
  have hinj : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    have hx' := AffineMap.eqOn_affineSpan hBA (convexHull_subset_affineSpan _ hx)
    have hy' := AffineMap.eqOn_affineSpan hBA (convexHull_subset_affineSpan _ hy)
    exact hx'.symm.trans ((congrArg B hxy).trans hy')
  have himage : A '' (s : Set E) = (t : Set F) := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [hAv ⟨v, hv⟩]
      exact (e ⟨v, hv⟩).property
    · intro w hw
      refine ⟨e.symm ⟨w, hw⟩, (e.symm ⟨w, hw⟩).property, ?_⟩
      rw [hAv, e.apply_symm_apply]
  have hconv : A '' convexHull ℝ (s : Set E) = convexHull ℝ (t : Set F) := by
    rw [A.image_convexHull, himage]
  have hbij : BijOn A (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set F)) :=
    ⟨fun x hx => hconv ▸ (show A x ∈ A '' convexHull ℝ (s : Set E) from ⟨x, hx, rfl⟩),
      hinj, fun y hy => hconv.symm ▸ hy⟩
  refine ⟨A, isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_convexHull_of_affineIndependent s hs).isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope A
      (isHPolytope_convexHull_of_affineIndependent s hs)) hbij, hAv⟩

theorem exists_isPLHomeomorphOn_affine_of_card_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {s : Finset E} {t : Finset F} (hs : AffineIndependent ℝ ((↑) : s → E))
    (ht : AffineIndependent ℝ ((↑) : t → F)) (hcard : s.card = t.card) :
    ∃ A : E →ᵃ[ℝ] F, IsPLHomeomorphOn A (convexHull ℝ (s : Set E))
      (convexHull ℝ (t : Set F)) := by
  classical
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa using hcard)
  obtain ⟨A, hA, -⟩ := exists_isPLHomeomorphOn_affine_of_equiv hs ht e
  exact ⟨A, hA⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexAffine


section SimplexCoordinates

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Algebra

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

theorem linearCombination_image_stdSimplex (v : ι → E) :
    Fintype.linearCombination ℝ v '' Convexity.StdSimplex.coordinateSet ℝ ι = convexHull ℝ (range v) := by
  classical
  have hmap : (Fintype.linearCombination ℝ v) ∘ (fun i : ι => Pi.single i (1 : ℝ)) = v := by
    funext i
    simp only [Function.comp_apply, Fintype.linearCombination_apply_single, one_smul]
  rw [← Convexity.StdSimplex.convexHull_range_single_eq_coordinateSet, LinearMap.image_convexHull, ← range_comp, hmap]

theorem linearCombination_mem_convexHull_image_iff_of_affineIndependent {v : ι → E}
    (hv : AffineIndependent ℝ v) (J : Set ι) {x : ι → ℝ} (hx : x ∈ Convexity.StdSimplex.coordinateSet ℝ ι) :
    Fintype.linearCombination ℝ v x ∈ convexHull ℝ (v '' J) ↔ ∀ i ∉ J, x i = 0 := by
  classical
  have hcomb : Fintype.linearCombination ℝ v x = Finset.univ.affineCombination ℝ v x :=
    (Finset.affineCombination_eq_linear_combination _ _ _ hx.2).symm
  constructor
  · intro h i hi
    exact hv.eq_zero_of_affineCombination_mem_affineSpan hx.2
      (by rw [← hcomb]; exact convexHull_subset_affineSpan _ h) (Finset.mem_univ i) hi
  · intro hzero
    let d := Finset.univ.filter (fun i => i ∈ J)
    have hd (i) : i ∈ d ↔ i ∈ J := by simp [d]
    have hsum : ∑ i ∈ d, x i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hzero i (fun h => hi ((hd i).mpr
          h)))]
      exact hx.2
    have hval : ∑ i ∈ d, x i • v i = Fintype.linearCombination ℝ v x := by
      exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        rw [hzero i (fun h => hi ((hd i).mpr h)), zero_smul])
    rw [← hval]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hx.1 i) hsum
      (fun i hi => subset_convexHull ℝ _ ⟨i, (hd i).mp hi, rfl⟩)

end Algebra

theorem isPLHomeomorphOn_linearCombination_of_affineIndependent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type} [Fintype ι] {v : ι → E} (hv : AffineIndependent ℝ v) :
    IsPLHomeomorphOn (Fintype.linearCombination ℝ v) (Convexity.StdSimplex.coordinateSet ℝ ι) (convexHull ℝ (range v)) := by
  have himage := linearCombination_image_stdSimplex v
  have hinj : InjOn (Fintype.linearCombination ℝ v) (Convexity.StdSimplex.coordinateSet ℝ ι) := by
    intro x hx y hy hxy
    apply (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ v).mp hv x y hx.2 hy.2
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hx.2,
      Finset.affineCombination_eq_linear_combination _ _ _ hy.2]
    exact hxy
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (isHPolytope_stdSimplex ι).isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope (Fintype.linearCombination ℝ v).toAffineMap
      (isHPolytope_stdSimplex ι))
    ⟨fun _ hx => himage.subset ⟨_, hx, rfl⟩, hinj, fun _ hy => himage.symm.subset hy⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexCoordinates


section SimplexFacetComplement

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E]

theorem closure_frontier_convexHull_sdiff_convexHull_erase (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hspan : affineSpan ℝ (T : Set E) = ⊤)
    {a : E} (ha : a ∈ T) :
    closure (frontier (convexHull ℝ (T : Set E)) \ convexHull ℝ (T.erase a : Set E)) =
      (simplexAvoiding T hT {T.erase a}).space := by
  have hins : insert a (T.erase a) = T := Finset.insert_erase ha
  have hTa : AffineIndependent ℝ ((↑) : (insert a (T.erase a) : Finset E) → E) := hins.symm ▸ hT
  have hspan' : affineSpan ℝ ((insert a (T.erase a) : Finset E) : Set E) = ⊤ := hins.symm ▸ hspan
  have h := closure_frontier_convexHull_sdiff_face (T.erase a) (Finset.notMem_erase a T) hTa hspan'
  rw [hins] at h
  rw [h, simplexAvoiding_singleton_space]
  apply iUnion_congr
  intro v
  apply iUnion_congr
  intro hv
  have hav : a ∈ T.erase v := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hv).symm, ha⟩
  rw [Finset.erase_right_comm, Finset.insert_erase hav]

theorem convexHull_erase_inter_closure_frontier_sdiff (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hspan : affineSpan ℝ (T : Set E) = ⊤)
    {a : E} (ha : a ∈ T) :
    convexHull ℝ (T.erase a : Set E) ∩
      closure (frontier (convexHull ℝ (T : Set E)) \ convexHull ℝ (T.erase a : Set E)) =
      (simplexBoundary (T.erase a) (affineIndependent_of_subset hT (Finset.erase_subset a T))).space
          := by
  rw [closure_frontier_convexHull_sdiff_convexHull_erase T hT hspan ha, inter_comm]
  exact simplexAvoiding_space_inter_convexHull_erase T hT a

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexFacetComplement


section SimplexHalfspaceCoordinates

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_affineEquiv_prod_coord_zero {E : Type*}
    [AddCommGroup E] [Module ℝ E] (b : AffineBasis (Fin 4) ℝ E) :
    ∃ g : E ≃ᵃ[ℝ] (ℝ × ℝ × ℝ), ∀ x, (g x).2.2 = b.coord 0 x := by
  let f : E →ᵃ[ℝ] (ℝ × ℝ × ℝ) := (b.coord 1).prod ((b.coord 2).prod (b.coord 0))
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : b.coord 0 x = b.coord 0 y := congrArg (fun p => p.2.2) hxy
    have h1 : b.coord 1 x = b.coord 1 y := congrArg Prod.fst hxy
    have h2 : b.coord 2 x = b.coord 2 y := congrArg (fun p => p.2.1) hxy
    have h3 : b.coord 3 x = b.coord 3 y := by
      have hx := b.sum_coord_apply_eq_one x
      have hy := b.sum_coord_apply_eq_one y
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hx hy
      change b.coord 0 x + (b.coord 1 x + (b.coord 2 x + b.coord 3 x)) = 1 at hx
      change b.coord 0 y + (b.coord 1 y + (b.coord 2 y + b.coord 3 y)) = 1 at hy
      linarith
    apply b.ext_elem
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hsurj : Function.Surjective f := by
    intro p
    let w : Fin 4 → ℝ := ![p.2.2, p.1, p.2.1, 1 - p.2.2 - p.1 - p.2.1]
    have hw : Finset.univ.sum w = 1 := by
      simp [Fin.sum_univ_succ, w]
    refine ⟨Finset.univ.affineCombination ℝ b w, ?_⟩
    apply Prod.ext
    · exact b.coord_apply_combination_of_mem (Finset.mem_univ 1) hw
    · apply Prod.ext
      · exact b.coord_apply_combination_of_mem (Finset.mem_univ 2) hw
      · exact b.coord_apply_combination_of_mem (Finset.mem_univ 0) hw
  exact ⟨AffineEquiv.ofBijective ⟨hinj, hsurj⟩, fun _ => rfl⟩

theorem exists_affineEquiv_prod_coord_of_affineBasis {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℝ E] (b : AffineBasis ι ℝ E) (hcard : Fintype.card ι = 4)
    (i : ι) : ∃ g : E ≃ᵃ[ℝ] (ℝ × ℝ × ℝ), ∀ x, (g x).2.2 = b.coord i x := by
  classical
  let e₀ : ι ≃ Fin 4 := Fintype.equivFinOfCardEq hcard
  let e : ι ≃ Fin 4 := e₀.trans (Equiv.swap (e₀ i) 0)
  have hi : e i = 0 := by simp [e]
  obtain ⟨g, hg⟩ := exists_affineEquiv_prod_coord_zero (b.reindex e)
  refine ⟨g, fun x => ?_⟩
  rw [hg, AffineBasis.coord_reindex, ← hi, e.symm_apply_apply]

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexHalfspaceCoordinates


section SimplexSubcomplex

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem restrict_eq_of_subcomplex (K A : Geometry.SimplicialComplex ℝ E)
    (hAK : A.faces ⊆ K.faces) : restrict K A.space = A := by
  ext s
  rw [mem_restrict_faces_iff_of_faces_subset K K A subset_rfl hAK]
  exact ⟨And.right, fun h => ⟨hAK h, h⟩⟩

theorem restrict_convexHull_eq_simplexComplex (K : Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) :
    restrict K (convexHull ℝ (s : Set E)) = simplexComplex s (K.indep hs) := by
  rw [← simplexComplex_space s (K.indep hs) (K.nonempty_of_mem_faces hs)]
  exact restrict_eq_of_subcomplex K _ (fun t ht => K.down_closed hs ht.2 ht.1)

theorem mem_restrict_convexHull_faces_iff (K : Geometry.SimplicialComplex ℝ E)
    {s e : Finset E} (hs : s ∈ K.faces) :
    e ∈ (restrict K (convexHull ℝ (s : Set E))).faces ↔ e.Nonempty ∧ e ⊆ s := by
  rw [restrict_convexHull_eq_simplexComplex K hs]
  rfl

end DifferentialGeometry.Topology.PiecewiseLinear

end SimplexSubcomplex

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
public import DifferentialGeometry.Topology.PiecewiseLinear.GluedCellGlobalInvariants
public import DifferentialGeometry.Topology.PiecewiseLinear.TriangleCrossingBlock
public import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier

@[expose] public section

section GluedEdgeSides

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_linearEquiv_prod_of_independent_pair {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 2) {e n : E}
    (hen : ∀ α β : ℝ, α • e + β • n = 0 → α = 0 ∧ β = 0) :
    ∃ G : E ≃ₗ[ℝ] ℝ × ℝ, ∀ α β : ℝ, G (α • e + β • n) = (α, β) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] E :=
    { toFun := fun p => p.1 • e + p.2 • n
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := by
        intro c p
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, RingHom.id_apply,
          smul_add] }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    obtain ⟨h0, h1⟩ := hen p.1 p.2 hp
    exact Prod.ext h0 h1
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [hE, Module.finrank_prod, Module.finrank_self]
  let Te : (ℝ × ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofBijective T
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  refine ⟨Te.symm, fun α β => ?_⟩
  have h : Te (α, β) = α • e + β • n := rfl
  rw [← h, LinearEquiv.symm_apply_apply]

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_apply_sub_eq_mul_of_mem_convexHull_insert [DecidableEq E] {s : Finset E}
    {c x z : E}
    (hc : c ∉ s) (f : E →ₗ[ℝ] ℝ) (hs : ∀ v ∈ s, f (v - x) = 0)
    (hz : z ∈ convexHull ℝ ((insert c s : Finset E) : Set E)) :
    ∃ r : ℝ, 0 ≤ r ∧ f (z - x) = r * f (c - x) := by
  have hconv : Convex ℝ {q : E | f (q - x) = 0} := by
    have h : {q : E | f (q - x) = 0} =
        (f.toAffineMap.comp ((AffineEquiv.vaddConst ℝ x).symm.toAffineMap)) ⁻¹' {0} := by
      ext q
      simp [vsub_eq_sub]
    rw [h]
    exact (convex_singleton (0 : ℝ)).affine_preimage _
  have hhull : ∀ q ∈ convexHull ℝ (s : Set E), f (q - x) = 0 :=
    fun q hq => convexHull_min (fun v hv => hs v (Finset.mem_coe.mp hv)) hconv hq
  rcases exists_combo_of_mem_convexHull_insert hc hz with rfl | ⟨q, hq, t, ht0, ht1, rfl⟩
  · exact ⟨1, zero_le_one, (one_mul _).symm⟩
  · refine ⟨1 - t, by linarith, ?_⟩
    have h1 : c + t • (q - c) - x = (1 - t) • (c - x) + t • (q - x) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [h1, map_add, map_smul, map_smul, hhull q hq, smul_eq_mul, smul_eq_mul, mul_zero,
      add_zero]

theorem exists_pos_forall_mem_ball_mem_convexHull_insert [FiniteDimensional ℝ E] [DecidableEq E]
    {s : Finset E} {c x : E} (hind : AffineIndependent ℝ ((↑) : ↥(insert c s : Finset E) → E))
    (hx : x ∈ Analysis.Convex.openSimplex s) (hc : c ∉ s) (f : E →ₗ[ℝ] ℝ)
    (hker : ∀ ζ, f ζ = 0 → ζ ∈ vectorSpan ℝ (s : Set E)) (hfc : f (c - x) ≠ 0) :
    ∃ ρ > 0, ∀ z ∈ ball x ρ, 0 ≤ f (z - x) * f (c - x) →
      z ∈ convexHull ℝ ((insert c s : Finset E) : Set E) := by
  classical
  have hev : ∀ᶠ y in 𝓝 x, y ∈ convexHull ℝ ((insert c s : Finset E) : Set E) ↔
      ∃ z ∈ vectorSpan ℝ (s : Set E), ∃ t : ℝ, 0 ≤ t ∧ y - x = z + t • (c - x) := by
    convert eventually_mem_convexHull_insert_iff (by convert hind) hx hc using 6
    ext
    simp
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ρ, hρ, fun z hz hsign => ?_⟩
  refine (hball (mem_ball.mp hz)).mpr ⟨(z - x) - (f (z - x) / f (c - x)) • (c - x), ?_,
    f (z - x) / f (c - x), ?_, by abel⟩
  · refine hker _ ?_
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfc, sub_self]
  · have hsq : 0 < f (c - x) * f (c - x) := mul_self_pos.mpr hfc
    have heq : f (z - x) / f (c - x) = f (z - x) * f (c - x) / (f (c - x) * f (c - x)) := by
      field_simp
    rw [heq]
    exact div_nonneg hsign hsq.le

end Sides

section Plane

open Classical in
theorem exists_insert_mem_faces_of_mem_closure_interior
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))) [Finite K.faces]
    {σ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ : σ ∈ K.faces) (h2 : σ.card = 2)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Analysis.Convex.openSimplex σ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hKS : K.space ∈ 𝓝[S] x)
    (hxS : x ∈ closure (interior S)) : ∃ c, c ∉ σ ∧ insert c σ ∈ K.faces := by
  by_contra hno
  push Not at hno
  have hcard3 : ∀ u ∈ K.faces, u.card ≤ 3 := by
    intro u hu
    have h := (K.indep hu).card_le_finrank_succ
    have h2' := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : u → EuclideanSpace ℝ (Fin 2))))
    rw [Fintype.card_coe] at h
    rw [finrank_euclideanSpace_fin] at h2'
    omega
  have hcof : ∀ u ∈ K.faces, σ ⊆ u → u = σ := by
    intro u hu hσu
    by_contra hne
    have hlt : σ.card < u.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hσu, fun h => hne h.symm⟩)
    have hu3 : u.card = 3 := by have := hcard3 u hu; omega
    obtain ⟨c, hcu, hcσ⟩ : ∃ c ∈ u, c ∉ σ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hσu, fun h => hne h.symm⟩)
    have hins : insert c σ = u := by
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset hcu hσu) ?_
      rw [Finset.card_insert_of_notMem hcσ, h2, hu3]
    exact hno c hcσ (hins ▸ hu)
  have hloc := eventually_mem_space_iff_mem_coface K hσ hx
  obtain ⟨U, hU, hUK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hKS
  obtain ⟨V, hVsub, hV, hxV⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU hloc)
  have hsub : S ∩ V ⊆ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro z ⟨hzS, hzV⟩
    have hzK : z ∈ K.space := hUK ⟨(hVsub hzV).1, hzS⟩
    obtain ⟨u, hu, hσu, hzu⟩ := ((hVsub hzV).2).mp hzK
    rw [hcof u hu hσu] at hzu
    exact hzu
  obtain ⟨w, hwV, hwint⟩ := mem_closure_iff.mp hxS V hV hxV
  have hsub2 : V ∩ interior S ⊆ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun z hz => hsub ⟨interior_subset hz.2, hz.1⟩
  have hne : (interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))))).Nonempty :=
    ⟨w, interior_maximal hsub2 (hV.inter isOpen_interior) ⟨hwV, hwint⟩⟩
  have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp hne
  have hcard := ((K.indep hσ).affineSpan_eq_top_iff_card_eq_finrank_add_one).mp
    (by rwa [Subtype.range_coe])
  rw [Fintype.card_coe, h2, finrank_euclideanSpace_fin] at hcard
  omega

end Plane

end DifferentialGeometry.Topology.PiecewiseLinear

end GluedEdgeSides

section EdgeSideCoordinates

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem exists_eq_add_smul_of_mem_openSimplex_pair {a b x : E} (hab : a ≠ b)
    (hx : x ∈ Analysis.Convex.openSimplex ({a, b} : Finset E)) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ x = a + θ • (b - a) := by
  obtain ⟨w, hw₀, hw₁, hwx⟩ := hx
  rw [Finset.sum_pair hab] at hw₁ hwx
  have ha := hw₀ a (Finset.mem_insert_self a {b})
  have hb := hw₀ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  refine ⟨w b, hb, by linarith, ?_⟩
  rw [← hwx, show w a = 1 - w b by linarith]
  module

theorem pair_independent_of_affineIndependent_insert {a b c x : E}
    (hind : AffineIndependent ℝ ((↑) : ↥(insert c ({a, b} : Finset E)) → E)) (hab : a ≠ b)
    (hc : c ∉ ({a, b} : Finset E)) {θ : ℝ} (hx : x = a + θ • (b - a)) :
    ∀ α β : ℝ, α • (b - a) + β • (c - x) = 0 → α = 0 ∧ β = 0 := by
  intro α β h
  have hca : c ≠ a := fun hh => hc (by rw [hh]; exact Finset.mem_insert_self a {b})
  have hcb : c ≠ b := fun hh => hc (by
    rw [hh]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hba : b ≠ a := hab.symm
  let w : E → ℝ := fun u => if u = a then 1 else 0
  let w' : E → ℝ := fun u => if u = a then 1 - (α - β * θ) - β else if u = b then α - β * θ
    else β
  have wc : w c = 0 := ite_eq_right hca
  have wa : w a = 1 := ite_eq_left rfl
  have wb : w b = 0 := ite_eq_right hba
  have w'c : w' c = β := by
    change (if c = a then 1 - (α - β * θ) - β else if c = b then α - β * θ else β) = β
    rw [ite_eq_right hca, ite_eq_right hcb]
  have w'a : w' a = 1 - (α - β * θ) - β := ite_eq_left rfl
  have w'b : w' b = α - β * θ := by
    change (if b = a then 1 - (α - β * θ) - β else if b = b then α - β * θ else β) = α - β * θ
    rw [ite_eq_right hba, ite_eq_left rfl]
  have hw : ∑ u ∈ insert c ({a, b} : Finset E), w u = 1 := by
    rw [Finset.sum_insert hc, Finset.sum_pair hab, wc, wa, wb]
    ring
  have hw' : ∑ u ∈ insert c ({a, b} : Finset E), w' u = 1 := by
    rw [Finset.sum_insert hc, Finset.sum_pair hab, w'c, w'a, w'b]
    ring
  have hcomb : ∑ u ∈ insert c ({a, b} : Finset E), w u • u =
      ∑ u ∈ insert c ({a, b} : Finset E), w' u • u := by
    rw [Finset.sum_insert hc, Finset.sum_pair hab, Finset.sum_insert hc, Finset.sum_pair hab,
      wc, wa, wb, w'c, w'a, w'b]
    have key : β • c + ((1 - (α - β * θ) - β) • a + (α - β * θ) • b) =
        a + (α • (b - a) + β • (c - x)) := by
      rw [hx]
      module
    rw [key, h]
    module
  have hww := eq_on_of_sum_smul_eq hind hw hw' hcomb
  have hc' := hww c (Finset.mem_insert_self c _)
  have hb' := hww b (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b)))
  rw [wc, w'c] at hc'
  rw [wb, w'b, ← hc'] at hb'
  refine ⟨?_, hc'.symm⟩
  linarith

end General

section Plane

theorem exists_eq_insert_of_ssubset_of_card_eq_two
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {σ u : Finset (EuclideanSpace ℝ (Fin 2))} (hσ2 : σ.card = 2) (hu : u ∈ K.faces)
    (hσu : σ ⊆ u) (hne : u ≠ σ) : ∃ c, c ∉ σ ∧ u = insert c σ := by
  have h3 : u.card ≤ 3 := by
    have h := (K.indep hu).card_le_finrank_succ
    have h2' := Submodule.finrank_le
      (vectorSpan ℝ (Set.range ((↑) : u → EuclideanSpace ℝ (Fin 2))))
    rw [Fintype.card_coe] at h
    rw [finrank_euclideanSpace_fin] at h2'
    omega
  have hlt : σ.card < u.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hσu, fun h => hne h.symm⟩)
  obtain ⟨c, hc, hins⟩ := Finset.exists_eq_insert_iff.mpr ⟨hσu, by omega⟩
  exact ⟨c, hc, hins.symm⟩

theorem exists_edgeSideCoordinates (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    {a b c x : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b)
    (hx : x ∈ Analysis.Convex.openSimplex ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hc : c ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))))
    (hτ : insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ K.faces) :
    ∃ (G : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℝ × ℝ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
      x = a + θ • (b - a) ∧ (∀ α β : ℝ, G (α • (b - a) + β • (c - x)) = (α, β)) ∧
      (∀ ζ, ζ = (G ζ).1 • (b - a) + (G ζ).2 • (c - x)) ∧
      (∀ ζ, (G ζ).2 = 0 → ζ ∈ vectorSpan ℝ
        ((({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))))) ∧
      (G (a - x)).2 = 0 ∧ (G (b - x)).2 = 0 ∧ (G (c - x)).2 = 1 := by
  obtain ⟨θ, hθ0, hθ1, hxθ⟩ := exists_eq_add_smul_of_mem_openSimplex_pair hab hx
  have hen := pair_independent_of_affineIndependent_insert (K.indep hτ) hab hc hxθ
  obtain ⟨G, hG⟩ := exists_linearEquiv_prod_of_independent_pair finrank_euclideanSpace_fin hen
  have hdec : ∀ ζ, ζ = (G ζ).1 • (b - a) + (G ζ).2 • (c - x) := by
    intro ζ
    apply G.injective
    rw [hG]
  refine ⟨G, θ, hθ0, hθ1, hxθ, hG, hdec, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    rw [hdec ζ, hζ, zero_smul, add_zero, Finset.coe_pair, vectorSpan_pair]
    refine Submodule.smul_mem _ _ ?_
    have hmem : (a -ᵥ b) ∈ Submodule.span ℝ {a -ᵥ b} := Submodule.mem_span_singleton_self _
    have hneg := Submodule.neg_mem _ hmem
    rwa [vsub_eq_sub, neg_sub] at hneg
  · have h : a - x = (-θ) • (b - a) + (0 : ℝ) • (c - x) := by
      rw [hxθ]
      module
    rw [h, hG]
  · have h : b - x = (1 - θ) • (b - a) + (0 : ℝ) • (c - x) := by
      rw [hxθ]
      module
    rw [h, hG]
  · have h : c - x = (0 : ℝ) • (b - a) + (1 : ℝ) • (c - x) := by module
    rw [h, hG]

end Plane

end DifferentialGeometry.Topology.PiecewiseLinear

end EdgeSideCoordinates

section BoundaryCrossingBlock

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
theorem exists_boundaryEdgeSheet
    {R Ac Lc Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {S : Set (EuclideanSpace ℝ (Fin 2))} (hℓ : ℓ ≠ 0)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hRS : Rc.space ⊆ S)
    (hLspace : Lc.space = Rc.space ∩ frontier S)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hpzero : ∀ x ∈ Rc.space, ℓ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hpnn : ∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x))
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker ℓ) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hSball : closure (interior S) = S) {σ : Finset (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hσ : σ ∈ R.faces) (h2 : σ.card = 2) (hσB : σ ⊆ Bv)
    (hx : x ∈ Analysis.Convex.openSimplex σ) (hRnb : R.space ∈ 𝓝[S] x)
    (hfree : ∀ τ ∈ R.faces, x ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ τ, v ∉ Ac.space) :
    ∃ (c : EuclideanSpace ℝ (Fin 2)) (A' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (ε : ℝ), c ∉ σ ∧ insert c σ ∈ R.faces ∧
      EqOn (simplicialMap R φ) A' (convexHull ℝ ((insert c σ : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) ∧
      Function.Injective A'.linear ∧ 0 < ε ∧
      (∀ z ∈ ball x ε, z ∈ S ↔ 0 ≤ ℓ (A'.linear (z - x))) ∧
      (∀ z ∈ ball x ε, z ∈ S → z ∈ convexHull ℝ ((insert c σ : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ ζ, ℓ (A'.linear ζ) = 0 → ζ ∈ vectorSpan ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      0 < ℓ (φ c) := by
  have : Finite R.faces := hRsfin.to_subtype
  have hhull : ∀ {τ : Finset (EuclideanSpace ℝ (Fin 2))}, τ ∈ R.faces →
      ∀ z ∈ convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun hτ z hz => hsub.space_eq ▸ R.convexHull_subset_space hτ hz
  have hxh := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ hx
  have hxL : x ∈ Lc.space :=
    convexHull_subset_of_subset_boundaryVertices hsub hBvL hpzero hσ hσB hxh
  have hxfr : x ∈ frontier S := by
    rw [hLspace] at hxL
    exact hxL.2
  have hxcl : x ∈ closure (interior S) := by
    rw [hSball]
    exact hRS (hhull hσ x hxh)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
  obtain ⟨c, hc, hτ⟩ := exists_insert_mem_faces_of_mem_closure_interior R hσ h2 hx hRnb hxcl
  obtain ⟨A', hA'⟩ := exists_affineMap_eqOn_simplicialMap R φ hτ
  have hxτ : x ∈ convexHull ℝ (((insert c ({a, b} : Finset _)) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hxh
  have hvφ : ∀ v ∈ insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), A' v = φ v := by
    intro v hv
    rw [← hA' (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    exact simplicialMap_vertex R φ
      (R.down_closed hτ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hcard3 : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
    rw [Finset.card_insert_of_notMem hc, Finset.card_pair hab]
  have hind : AffineIndependent ℝ
      (fun v : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) =>
        φ (v : EuclideanSpace ℝ (Fin 2))) := by
    refine affineIndependent_of_wallGuard hℓ hguard ?_ (by omega)
      ((Finset.card_le_card Finset.inter_subset_left).trans hcard3.le) (hfree _ hτ hxτ)
    intro v hv
    exact R.down_closed hτ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hind' : AffineIndependent ℝ
      (fun v : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∪
        insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) =>
        φ (v : EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.union_self]
    exact hind
  have hint : interior (convexHull ℝ (((insert c ({a, b} : Finset _)) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2)))) = Analysis.Convex.openSimplex (insert c ({a, b} : Finset _)) :=
    interior_convexHull_eq_openSimplex (R.indep hτ) (by rw [hcard3, finrank_euclideanSpace_fin])
  have hL : Function.Injective A'.linear := by
    refine linear_injective_of_injOn_of_interior_nonempty (C := convexHull ℝ
      (((insert c ({a, b} : Finset _)) : Finset _) : Set (EuclideanSpace ℝ (Fin 2)))) ?_
      ⟨(insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).centroid ℝ id, by
        rw [hint]; exact centroid_mem_openSimplex (R.nonempty_of_mem_faces hτ)⟩
    intro z hz z' hz' h
    exact eq_of_simplicialMap_eq_of_affineIndependent R φ hτ hτ hz hz' hind'
      (by rw [hA' hz, hA' hz', h])
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := ℓ.comp A'.linear
  have hf : ∀ ζ, f ζ = ℓ (A'.linear ζ) := fun _ => rfl
  have hAx : ℓ (A' x) = 0 := by
    rw [← hA' hxτ]
    exact (hpzero x (hhull hσ x hxh)).mpr hxL
  have hlin : ∀ v, f (v - x) = ℓ (A' v) := by
    intro v
    have h := A'.linearMap_vsub v x
    rw [vsub_eq_sub, vsub_eq_sub] at h
    rw [hf, h, map_sub, hAx, sub_zero]
  have hBv0 : ∀ v ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), ℓ (φ v) = 0 := by
    intro v hv
    have hvV : v ∈ R.vertices :=
      R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hvL := (hBvL v hvV).mp (hσB hv)
    rw [← simplicialMap_vertex R φ hvV]
    exact (hpzero v (hhull hσ v (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))).mpr hvL
  have hfσ : ∀ v ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), f (v - x) = 0 := by
    intro v hv
    rw [hlin, hvφ v (Finset.mem_insert_of_mem hv), hBv0 v hv]
  have hcB : c ∉ Bv := by
    intro hcB
    refine not_subset_boundaryVertices_of_card_eq_three hsub hRS hLspace hBvL hpzero hτ hcard3 ?_
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hcB
    · exact hσB hv
  have hℓc : 0 < ℓ (φ c) := by
    have hcV : c ∈ R.vertices :=
      R.down_closed hτ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self c _))
        (Finset.singleton_nonempty c)
    have hcRc : c ∈ Rc.space := hhull hτ c (subset_convexHull ℝ _ (Finset.mem_coe.mpr
      (Finset.mem_insert_self c _)))
    rw [← simplicialMap_vertex R φ hcV]
    refine lt_of_le_of_ne (hpnn c hcRc) fun h => hcB ?_
    exact (hBvL c hcV).mpr ((hpzero c hcRc).mp h.symm)
  have hfc : f (c - x) = ℓ (φ c) := by rw [hlin, hvφ c (Finset.mem_insert_self c _)]
  obtain ⟨G, θ, -, -, -, -, hdec, hkerG, -, -, -⟩ := exists_edgeSideCoordinates R hab hx hc hτ
  have hfe : f (b - a) = 0 := by
    have h : b - a = (b - x) - (a - x) := by abel
    rw [h, map_sub, hfσ b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)),
      hfσ a (Finset.mem_insert_self a {b}), sub_zero]
  have hker : ∀ ζ, f ζ = 0 → ζ ∈ vectorSpan ℝ
      (((({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro ζ hζ
    apply hkerG
    have h := congrArg f (hdec ζ)
    rw [map_add, map_smul, map_smul, hfe, hfc, smul_zero, zero_add, smul_eq_mul, hζ] at h
    rcases mul_eq_zero.mp h.symm with h0 | h0
    · exact h0
    · exact absurd h0 hℓc.ne'
  obtain ⟨ε₀, hε₀, hb₀⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτ) hx hc
    f hker (by rw [hfc]; exact hℓc.ne')
  have hside : ∀ c', c' ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) →
      insert c' ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ R.faces → 0 < f (c' - x) := by
    intro c' hc' hτ'
    rcases lt_trichotomy (f (c' - x)) 0 with hneg | hzero | hpos
    · exfalso
      obtain ⟨ε', hε', hb'⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτ') hx
        hc' f hker hneg.ne
      have hsubS : ball x (min ε₀ ε') ⊆ S := by
        intro z hz
        rcases le_or_gt 0 (f (z - x)) with h | h
        · exact hRS (hhull hτ z (hb₀ z (ball_subset_ball (min_le_left _ _) hz)
            (by rw [hfc]; exact mul_nonneg h hℓc.le)))
        · exact hRS (hhull hτ' z (hb' z (ball_subset_ball (min_le_right _ _) hz) (by nlinarith)))
      have hxint : x ∈ interior S :=
        mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨_, lt_min hε₀ hε', hsubS⟩)
      exact hxfr.2 hxint
    · exfalso
      obtain ⟨G', θ', -, -, -, hG', -, -, -, -, hGc'⟩ := exists_edgeSideCoordinates R hab hx hc' hτ'
      have hmem := hker _ hzero
      rw [Finset.coe_pair, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
      obtain ⟨α, hα⟩ := hmem
      have h1 : c' - x = (-α) • (b - a) + (0 : ℝ) • (c' - x) := by
        rw [← hα, vsub_eq_sub]
        module
      rw [h1, hG'] at hGc'
      simp at hGc'
    · exact hpos
  obtain ⟨U, hU, hUR⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hRnb
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem hU (eventually_mem_space_iff_mem_coface R hσ hx))
  have hconv : ∀ z ∈ convexHull ℝ (((({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) :
      Set (EuclideanSpace ℝ (Fin 2)))), f (z - x) = 0 := by
    have hc0 : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | f (q - x) = 0} := by
      have h : {q : EuclideanSpace ℝ (Fin 2) | f (q - x) = 0} =
          (f.toAffineMap.comp ((AffineEquiv.vaddConst ℝ x).symm.toAffineMap)) ⁻¹' {0} := by
        ext q
        simp [vsub_eq_sub]
      rw [h]
      exact (convex_singleton (0 : ℝ)).affine_preimage _
    exact fun z hz => convexHull_min (fun v hv => hfσ v (Finset.mem_coe.mp hv)) hc0 hz
  have hnonneg : ∀ z ∈ ball x ε₁, z ∈ S → 0 ≤ f (z - x) := by
    intro z hz hzS
    obtain ⟨hzU, hzev⟩ := hb₁ hz
    obtain ⟨u, hu, hσu, hzu⟩ := hzev.mp (hUR ⟨hzU, hzS⟩)
    by_cases hue : u = {a, b}
    · rw [hue] at hzu
      exact (hconv z hzu).symm.le
    · obtain ⟨c', hc', hu'⟩ := exists_eq_insert_of_ssubset_of_card_eq_two R h2 hu hσu hue
      rw [hu'] at hzu hu
      obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hc' f hfσ hzu
      rw [hfr]
      exact mul_nonneg hr (hside c' hc' hu).le
  refine ⟨c, A', min ε₀ ε₁, hc, hτ, hA', hL, lt_min hε₀ hε₁, ?_, ?_, fun ζ hζ => hker ζ hζ, hℓc⟩
  · intro z hz
    constructor
    · intro hzS
      exact hnonneg z (ball_subset_ball (min_le_right _ _) hz) hzS
    · intro h
      exact hRS (hhull hτ z (hb₀ z (ball_subset_ball (min_le_left _ _) hz)
        (by rw [hfc]; exact mul_nonneg h hℓc.le)))
  · intro z hz hzS
    have h0 := hnonneg z (ball_subset_ball (min_le_right _ _) hz) hzS
    refine hb₀ z (ball_subset_ball (min_le_left _ _) hz) ?_
    rw [hfc]
    exact mul_nonneg h0 hℓc.le

section Ambient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem exists_wallProductBlock_of_boundary_crossing {BdM C : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hgc : ContinuousOn g S) (hgC : MapsTo g S C)
    (hSball : closure (interior S) = S)
    {R Ac Lc Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hRS : Rc.space ⊆ S)
    (hLspace : Lc.space = Rc.space ∩ frontier S)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hgR : ∀ z ∈ Rc.space, g z ∈ (ecf i₀).source ∧ ecf i₀ (g z) = simplicialMap R φ z)
    {y : M} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂) (hgx₁ : g x₁ = y)
    (hgx₂ : g x₂ = y) (hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂)
    (hRnb₁ : R.space ∈ 𝓝[S] x₁) (hRnb₂ : R.space ∈ 𝓝[S] x₂)
    (hfree₁ : ∀ σ ∈ R.faces, x₁ ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ σ, v ∉ Ac.space)
    (hfree₂ : ∀ σ ∈ R.faces, x₂ ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ σ, v ∉ Ac.space)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ₁ : σ₁ ∈ R.faces) (hσ₂ : σ₂ ∈ R.faces)
    (h2₁ : σ₁.card = 2) (h2₂ : σ₂.card = 2) (hdisj : Disjoint σ₁ σ₂) (hB : σ₁ ∪ σ₂ ⊆ Bv)
    (hx₁ : x₁ ∈ Analysis.Convex.openSimplex σ₁) (hx₂ : x₂ ∈ Analysis.Convex.openSimplex σ₂)
    (hyE : y ∈ interior (Eb i₀)) (hyskel : y ∉ wallSystemSkeleton Q ρ) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
      (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
      WallProductBlock g S (ecf i₀) (ℓf i₀) BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
        chartBlock (ecf i₀) A r tlo ⊆ Eb i₀ ∧ A (ecf i₀ y) = 0 ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓf i₀ q)) := by
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ0 : ℓ ≠ 0 := hsys.normalNe i₀
  have hhull : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      ∀ z ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun hσ z hz => hsub.space_eq ▸ R.convexHull_subset_space hσ hz
  have hvσ : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}, σ ∈ R.faces →
      EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ v ∈ σ, A v = φ v := by
    intro σ A hσ hA v hv
    rw [← hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    exact simplicialMap_vertex R φ
      (R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hAform : ∀ (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (x z : EuclideanSpace ℝ (Fin 2)), A z = A x + A.linear (z - x) := by
    intro A x z
    have h := A.linearMap_vsub z x
    rw [vsub_eq_sub, vsub_eq_sub] at h
    rw [h]
    abel
  have hfarpt : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)},
      IsClosed H → x ∉ H → ∃ ε > 0, Disjoint H (ball x ε) := by
    intro H x hcl hxn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hxn
    exact ⟨ε, hε, Set.disjoint_left.mpr fun z hz hzb => hball hzb hz⟩
  have hclosed : ∀ σ : Finset (EuclideanSpace ℝ (Fin 2)),
      IsClosed (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun σ => (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hpnn : ∀ x ∈ Rc.space, 0 ≤ ℓ (simplicialMap R φ x) := by
    intro x hx
    rw [← (hgR x hx).2]
    exact (hsys.chartC i₀ (g x) (hgR x hx).1).mp (hgC (hRS hx))
  have hσ₁B : σ₁ ⊆ Bv := Finset.subset_union_left.trans hB
  have hσ₂B : σ₂ ⊆ Bv := Finset.subset_union_right.trans hB
  obtain ⟨c₁, A₁, ε₁, hc₁, hτ₁, hA₁, hL₁, hε₁, hS₁, hloc₁, hker₁, hℓc₁⟩ :=
    exists_boundaryEdgeSheet hℓ0 hsub hRsfin hRS hLspace hBvL hpzero hpnn hguard hSball hσ₁ h2₁
      hσ₁B hx₁ hRnb₁ hfree₁
  obtain ⟨c₂, A₂, ε₂, hc₂, hτ₂, hA₂, hL₂, hε₂, hS₂, hloc₂, hker₂, hℓc₂⟩ :=
    exists_boundaryEdgeSheet hℓ0 hsub hRsfin hRS hLspace hBvL hpzero hpnn hguard hSball hσ₂ h2₂
      hσ₂B hx₂ hRnb₂ hfree₂
  have hx₁h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₁ hx₁
  have hx₂h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₂ hx₂
  have hx₁τ : x₁ ∈ convexHull ℝ ((insert c₁ σ₁ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hx₁h
  have hx₂τ : x₂ ∈ convexHull ℝ ((insert c₂ σ₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) :=
    convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hx₂h
  have hRx₁ : x₁ ∈ Rc.space := hhull hσ₁ x₁ hx₁h
  have hRx₂ : x₂ ∈ Rc.space := hhull hσ₂ x₂ hx₂h
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).1
  have hA₁x : A₁ x₁ = ec y := by rw [← hA₁ hx₁τ, ← (hgR x₁ hRx₁).2, hgx₁]
  have hA₂x : A₂ x₂ = ec y := by rw [← hA₂ hx₂τ, ← (hgR x₂ hRx₂).2, hgx₂]
  have hec₁ : ∀ z ∈ convexHull ℝ ((insert c₁ σ₁ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + A₁.linear (z - x₁) := fun z hz => by
    rw [(hgR z (hhull hτ₁ z hz)).2, hA₁ hz, hAform A₁ x₁ z, hA₁x]
  have hec₂ : ∀ z ∈ convexHull ℝ ((insert c₂ σ₂ : Finset _) : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + A₂.linear (z - x₂) := fun z hz => by
    rw [(hgR z (hhull hτ₂ z hz)).2, hA₂ hz, hAform A₂ x₂ z, hA₂x]
  have hx₁L : x₁ ∈ Lc.space :=
    convexHull_subset_of_subset_boundaryVertices hsub hBvL hpzero hσ₁ hσ₁B hx₁h
  have hℓy : ℓ (ec y) = 0 := by
    rw [← hgx₁, (hgR x₁ hRx₁).2]
    exact (hpzero x₁ hRx₁).mpr hx₁L
  have hyB : y ∈ BdM := (hsys.chartBd i₀ y hysrc).mpr hℓy
  have hℓv : ∀ v ∈ Bv, {v} ∈ R.faces → ℓ (φ v) = 0 := by
    intro v hvB hv
    have hvL := (hBvL v hv).mp hvB
    have hvR : v ∈ Rc.space := hsub.space_eq ▸ Geometry.SimplicialComplex.vertices_subset_space hv
    rw [← simplicialMap_vertex R φ hv]
    exact (hpzero v hvR).mpr hvL
  have hc₁V : {c₁} ∈ R.faces :=
    R.down_closed hτ₁ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
  have hc₂V : {c₂} ∈ R.faces :=
    R.down_closed hτ₂ (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.singleton_nonempty _)
  have hc₁B : c₁ ∉ Bv := fun h => absurd (hℓv c₁ h hc₁V) hℓc₁.ne'
  have hc₂B : c₂ ∉ Bv := fun h => absurd (hℓv c₂ h hc₂V) hℓc₂.ne'
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := Finset.card_eq_two.mp h2₁
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := Finset.card_eq_two.mp h2₂
  have ha₁σ : a₁ ∈ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) := Finset.mem_insert_self _ _
  have hb₁σ : b₁ ∈ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha₂σ : a₂ ∈ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) := Finset.mem_insert_self _ _
  have hb₂σ : b₂ ∈ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have ha₂σ₁ : a₂ ∉ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun h => Finset.disjoint_left.mp hdisj h ha₂σ
  have ha₁σ₂ : a₁ ∉ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun h => Finset.disjoint_left.mp hdisj ha₁σ h
  have ha₂τ₁ : a₂ ∉ insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h => hc₁B ?_, ha₂σ₁⟩
    rw [← h]
    exact hσ₂B ha₂σ
  have ha₁τ₂ : a₁ ∉ insert c₂ ({a₂, b₂} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨fun h => hc₂B ?_, ha₁σ₂⟩
    rw [← h]
    exact hσ₁B ha₁σ
  have hcard₁ : (insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
    rw [Finset.card_insert_of_notMem hc₁, Finset.card_pair hab₁]
  have hvert : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices :=
    fun hσ v hv => R.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hLab : ∀ (A' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      {τ : Finset (EuclideanSpace ℝ (Fin 2))} {u v : EuclideanSpace ℝ (Fin 2)}, τ ∈ R.faces →
      EqOn (simplicialMap R φ) A' (convexHull ℝ (τ : Set (EuclideanSpace ℝ (Fin 2)))) →
      u ∈ τ → v ∈ τ → A'.linear (v - u) = φ v - φ u := by
    intro A' τ u v hτ hA' hu hv
    have h := A'.linearMap_vsub v u
    rw [vsub_eq_sub, vsub_eq_sub, hvσ hτ hA' v hv, hvσ hτ hA' u hu] at h
    exact h
  have hz : A₂.linear (a₂ - x₂) ∉ LinearMap.range A₁.linear := by
    rintro ⟨ζ, hζ⟩
    have hφ : φ a₂ = A₁ (x₁ + ζ) := by
      rw [← hvσ hτ₂ hA₂ a₂ (Finset.mem_insert_of_mem ha₂σ), hAform A₂ x₂ a₂, hA₂x, ← hζ,
        hAform A₁ x₁ (x₁ + ζ), hA₁x, add_sub_cancel_left]
    have hnotB : ¬ (insert a₂ (insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2)))) ⊆ Bv) :=
      fun h => hc₁B (h (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
    obtain ⟨u, hu, huB⟩ := Finset.not_subset.mp hnotB
    have hind : AffineIndependent ℝ (fun u : (insert a₂ (insert c₁ ({a₁, b₁} :
        Finset (EuclideanSpace ℝ (Fin 2)))) : Finset _) => φ (u : EuclideanSpace ℝ (Fin 2))) := by
      refine affineIndependent_of_wallGuard hℓ0 hguard ?_ ?_ ?_ ?_
      · rw [Finset.coe_insert]
        exact insert_subset (hvert hσ₂ (Finset.mem_coe.mpr ha₂σ)) (hvert hτ₁)
      · rw [Finset.card_insert_of_notMem ha₂τ₁, hcard₁]
      · have hlt : (insert a₂ (insert c₁ ({a₁, b₁} : Finset _)) ∩ Bv).card <
            (insert a₂ (insert c₁ ({a₁, b₁} : Finset (EuclideanSpace ℝ (Fin 2))))).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.inter_subset_left, fun h => huB ?_⟩)
          have hmem : u ∈ insert a₂ (insert c₁ ({a₁, b₁} : Finset _)) ∩ Bv := by
            rw [h]
            exact hu
          exact (Finset.mem_inter.mp hmem).2
        rw [Finset.card_insert_of_notMem ha₂τ₁, hcard₁] at hlt
        omega
      · intro u' hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact hfree₂ _ hσ₂ hx₂h _ ha₂σ
        · exact hfree₁ _ hτ₁ hx₁τ u' hu'
    exact not_affineIndependent_insert_of_mem_range (R.indep hτ₁)
      (by rw [hcard₁, finrank_euclideanSpace_fin]) (hvσ hτ₁ hA₁) ha₂τ₁ hφ hind
  have htrans : ∃ ζ₁ ζ₂, A₁.linear ζ₁ = A₂.linear ζ₂ ∧ ℓ (A₁.linear ζ₁) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ζ₁, ζ₂, hζ, hζ0⟩ := exists_apply_eq_apply_ne_zero
      (by rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; norm_num) hL₁ hL₂
    have h1 := hker₁ ζ₁ (hcon ζ₁ ζ₂ hζ)
    have h2 := hker₂ ζ₂ (by rw [← hζ]; exact hcon ζ₁ ζ₂ hζ)
    rw [Finset.coe_pair, vectorSpan_pair, Submodule.mem_span_singleton] at h1 h2
    obtain ⟨α₁, hα₁⟩ := h1
    obtain ⟨α₂, hα₂⟩ := h2
    rw [vsub_eq_sub] at hα₁ hα₂
    have hα₂0 : α₂ ≠ 0 := fun h => hζ0 (by rw [hζ, ← hα₂, h, zero_smul, map_zero])
    have hrel : α₁ • (φ a₁ - φ b₁) = α₂ • (φ a₂ - φ b₂) := by
      rw [← hLab A₁ hτ₁ hA₁ (Finset.mem_insert_of_mem hb₁σ) (Finset.mem_insert_of_mem ha₁σ),
        ← hLab A₂ hτ₂ hA₂ (Finset.mem_insert_of_mem hb₂σ) (Finset.mem_insert_of_mem ha₂σ),
        ← map_smul, ← map_smul, hα₁, hα₂, hζ]
    obtain ⟨θ₁, -, -, hxθ₁⟩ := exists_eq_add_smul_of_mem_openSimplex_pair hab₁ hx₁
    obtain ⟨θ₂, -, -, hxθ₂⟩ := exists_eq_add_smul_of_mem_openSimplex_pair hab₂ hx₂
    have e1 : ec y = φ a₁ + θ₁ • (φ b₁ - φ a₁) := by
      rw [← hA₁x, hAform A₁ a₁ x₁, hxθ₁, add_sub_cancel_left, map_smul,
        hLab A₁ hτ₁ hA₁ (Finset.mem_insert_of_mem ha₁σ) (Finset.mem_insert_of_mem hb₁σ),
        hvσ hτ₁ hA₁ a₁ (Finset.mem_insert_of_mem ha₁σ)]
    have e2 : ec y = φ a₂ + θ₂ • (φ b₂ - φ a₂) := by
      rw [← hA₂x, hAform A₂ a₂ x₂, hxθ₂, add_sub_cancel_left, map_smul,
        hLab A₂ hτ₂ hA₂ (Finset.mem_insert_of_mem ha₂σ) (Finset.mem_insert_of_mem hb₂σ),
        hvσ hτ₂ hA₂ a₂ (Finset.mem_insert_of_mem ha₂σ)]
    have hv : φ b₂ - φ a₂ = (α₁ / α₂) • (φ b₁ - φ a₁) := by
      have h3 : φ b₂ - φ a₂ = -(α₂⁻¹ • (α₂ • (φ a₂ - φ b₂))) := by
        rw [smul_smul, inv_mul_cancel₀ hα₂0, one_smul, neg_sub]
      rw [h3, ← hrel]
      module
    have hφ : φ a₂ = AffineMap.lineMap (φ a₁) (φ b₁) (θ₁ - θ₂ * (α₁ / α₂)) := by
      rw [AffineMap.lineMap_apply_module']
      have e2' : φ a₂ = ec y - θ₂ • (φ b₂ - φ a₂) := by
        rw [e2]
        abel
      rw [e2', hv, e1]
      module
    have ha₂a₁ : a₂ ≠ a₁ := fun h => ha₂σ₁ (h ▸ ha₁σ)
    have ha₂b₁ : a₂ ≠ b₁ := fun h => ha₂σ₁ (h ▸ hb₁σ)
    have hind : AffineIndependent ℝ (fun u : (insert a₂ ({a₁, b₁} :
        Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) => φ (u : EuclideanSpace ℝ (Fin 2))) := by
      refine affineIndependent_of_wallGuard hℓ0 hguard ?_ ?_ ?_ ?_
      · rw [Finset.coe_insert]
        exact insert_subset (hvert hσ₂ (Finset.mem_coe.mpr ha₂σ)) (hvert hσ₁)
      · rw [Finset.card_insert_of_notMem ha₂σ₁, Finset.card_pair hab₁]
        norm_num
      · refine (Finset.card_le_card Finset.inter_subset_left).trans ?_
        rw [Finset.card_insert_of_notMem ha₂σ₁, Finset.card_pair hab₁]
      · intro u' hu'
        rcases Finset.mem_insert.mp hu' with rfl | hu'
        · exact hfree₂ _ hσ₂ hx₂h _ ha₂σ
        · exact hfree₁ _ hσ₁ hx₁h u' hu'
    exact not_affineIndependent_insert_of_eq_lineMap hab₁ ha₂a₁ ha₂b₁ hφ hind
  obtain ⟨A, F₁, F₂, hAν, hAF₁, hAF₂⟩ := exists_affineEquiv_flatSheets
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin hL₁ hL₂ hz htrans (ec y)
  have hAℓ : ∀ q, (A q).2.2 = ℓ q := fun q => by rw [hAν, map_sub, hℓy, sub_zero]
  have hA0 : A (ec y) = 0 := by
    have h := hAF₁ 0
    simp only [map_zero, add_zero] at h
    rw [h]
    rfl
  have hx₂τ₁ : x₂ ∉ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    exact ha₂τ₁ (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₂ hτ₁ hx₂ h ha₂σ)
  have hx₁τ₂ : x₁ ∉ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    exact ha₁τ₂ (face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₁ hτ₂ hx₁ h ha₁σ)
  obtain ⟨ε₃, hε₃, hfar₃⟩ := hfarpt (hclosed _) hx₂τ₁
  obtain ⟨ε₄, hε₄, hfar₄⟩ := hfarpt (hclosed _) hx₁τ₂
  have hd12 : 0 < dist x₁ x₂ := dist_pos.mpr hne
  obtain ⟨ρ', hρ'pos, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ε₁ ∧ ρ' ≤ ε₂ ∧
      ρ' ≤ ε₃ ∧ ρ' ≤ ε₄ ∧ ρ' ≤ dist x₁ x₂ / 2 :=
    ⟨min (min ε₁ ε₂) (min (min ε₃ ε₄) (dist x₁ x₂ / 2)),
      lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄) (half_pos hd12)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hballs : Disjoint (ball x₁ ρ') (ball x₂ ρ') := Metric.ball_disjoint_ball (by linarith)
  obtain ⟨Osep, hOsep, hyOsep, hsep⟩ :=
    exists_isOpen_inter_preimage_subset_ball_union hS hgc hfib hρ'pos
  have hyw' : y ∈ ⋃ w ∈ Bf, wallSystemCell ρ w := by
    rw [← hsys.eqBd]
    exact hyB
  obtain ⟨w, hwBf, hyw⟩ := mem_iUnion₂.mp hyw'
  have hw : w ∈ wallSystemWalls Q := hsys.facesBd hwBf
  obtain ⟨cm, hcm, cp, hcp, -, hwm, hwp, -, U, hU, hyU, -, -, hUcells, hUwalls, hUskel, -, -, -,
    -, -⟩ := hsys.exists_wallChart_sides i₀ hw hyw hyskel (interior_subset hyE)
  obtain ⟨c, hcCf, hwc, hcuniq⟩ := hsys.boundarySides w hwBf
  have hOo : IsOpen (U ∩ interior (Eb i₀)) := hU.inter isOpen_interior
  obtain ⟨r, hr, hsmall⟩ := exists_pos_chartBlock_subset_of_isOpen ec A hysrc hA0
    (hOo.inter hOsep) ⟨⟨hyU, hyE⟩, hyOsep⟩
  obtain ⟨hbox, hcpt, hsrcl, hpts⟩ := hsmall r 0 hr le_rfl (by linarith)
  obtain ⟨Φ₁, hΦ₁⟩ := exists_homeomorph_apply_eq_sub F₁ x₁
  obtain ⟨Φ₂, hΦ₂⟩ := exists_homeomorph_apply_eq_sub F₂ x₂
  have hpoly : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      IsHPolytope (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun hσ => isHPolytope_convexHull_of_affineIndependent _ (R.indep hσ)
  have hpa0 : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ)) isOpen_univ).congr
      fun _ _ => rfl
  have hF₁ : ∀ ζ, (F₁ ζ).2 = ℓ (A₁.linear ζ) := by
    intro ζ
    have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hAF₁ ζ)
    simp only at h
    rw [hAℓ, map_add, hℓy, zero_add] at h
    exact h.symm
  have hF₂ : ∀ ζ, (F₂ ζ).2 = ℓ (A₂.linear ζ) := by
    intro ζ
    have h := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (hAF₂ ζ)
    simp only at h
    rw [hAℓ, map_add, hℓy, zero_add] at h
    exact h.symm
  have hfront : ∀ x ∈ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))) ∪ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) :
      Finset _) : Set (EuclideanSpace ℝ (Fin 2))), (x ∈ frontier S ↔ (A (ec (g x))).2.2 = 0) := by
    intro x hx
    have hxR : x ∈ Rc.space := by
      rcases hx with hx | hx
      · exact hhull hτ₁ x hx
      · exact hhull hτ₂ x hx
    rw [hAℓ, (hgR x hxR).2, hpzero x hxR, hLspace]
    exact ⟨fun h => ⟨hxR, h⟩, fun h => h.2⟩
  have hpl₁ : IsPiecewiseAffineOn (fun z => A (ec (g z)))
      (convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp A₁)
      (hpoly hτ₁)).congr fun z hz => ?_
    simp only [AffineMap.comp_apply]
    rw [(hgR z (hhull hτ₁ z hz)).2, hA₁ hz]
    rfl
  have hpl₂ : IsPiecewiseAffineOn (fun z => A (ec (g z)))
      (convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp A₂)
      (hpoly hτ₂)).congr fun z hz => ?_
    simp only [AffineMap.comp_apply]
    rw [(hgR z (hhull hτ₂ z hz)).2, hA₂ hz]
    rfl
  have hgraph₁ : ∀ z ∈ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))),
      (A (ec (g z))).1 = (fun _ : ℝ × ℝ => (0 : ℝ)) ((A (ec (g z))).2.1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hec₁ z hz, hAF₁]
  have hgraph₂ : ∀ z ∈ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
      Set (EuclideanSpace ℝ (Fin 2))),
      (A (ec (g z))).2.1 = (fun _ : ℝ × ℝ => (0 : ℝ)) ((A (ec (g z))).1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hec₂ z hz, hAF₂]
  have hΦ₁' : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ convexHull ℝ ((insert c₁ ({a₁, b₁} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))), blockSheetProjA ec A g z = Φ z) ∧
      ∀ z ∈ ball x₁ ρ', (z ∈ S ↔ ((0 : ℝ) = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨Φ₁, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [blockSheetProjA]
      rw [hec₁ z hz, hAF₁, hΦ₁]
    · rw [hS₁ z (ball_subset_ball hρ1 hz), hΦ₁, hF₁]
      exact ⟨fun h _ => h, fun h => h rfl⟩
  have hΦ₂' : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ convexHull ℝ ((insert c₂ ({a₂, b₂} : Finset _) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))), blockSheetProjB ec A g z = Φ z) ∧
      ∀ z ∈ ball x₂ ρ', (z ∈ S ↔ ((0 : ℝ) = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨Φ₂, fun z hz => ?_, fun z hz => ?_⟩
    · simp only [blockSheetProjB]
      rw [hec₂ z hz, hAF₂, hΦ₂]
    · rw [hS₂ z (ball_subset_ball hρ2 hz), hΦ₂, hF₂]
      exact ⟨fun h _ => h, fun h => h rfl⟩
  have hblk := isStableCrossingBlock_of_sheets (ℓ := ℓ) (BdM := BdM) hr one_pos le_rfl le_rfl
    (by norm_num) hcpt hsrcl (Or.inr ⟨rfl, hAℓ, hfront⟩)
    (fun _ x hx hs => by rw [hAℓ]; exact (hsys.chartC i₀ (g x) hs).mp (hgC hx))
    hgc hbox (fun z hz => hsep ⟨hz.1, hz.2.2⟩) hballs
    (fun z hz => hRS (hhull hτ₁ z hz)) (fun z hz => hRS (hhull hτ₂ z hz))
    (fun z hz => hloc₁ z (ball_subset_ball hρ1 hz.2) hz.1)
    (fun z hz => hloc₂ z (ball_subset_ball hρ2 hz.2) hz.1)
    (hfar₃.mono_right (ball_subset_ball hρ3)) (hfar₄.mono_right (ball_subset_ball hρ4))
    (hpoly hτ₁).isPolyhedron (hpoly hτ₂).isPolyhedron
    (fun z hz => (hgR z (hhull hτ₁ z hz)).1) (fun z hz => (hgR z (hhull hτ₂ z hz)).1)
    hpl₁ hpl₂ hgraph₁ hgraph₂ hΦ₁' hΦ₂' (fun _ _ _ => by simp) (fun _ _ _ => by simp) hpa0 hpa0
  have hbU : chartBlock ec A r 0 ⊆ U := fun z hz => (hbox hz).1.1
  have hCsub : chartBlock ec A r 0 ∩ C ⊆ wallSystemCell ρ c := by
    rintro z ⟨hzb, hzC⟩
    rw [hsys.eqC] at hzC
    obtain ⟨c'', hc''Cf, hzc''⟩ := mem_iUnion₂.mp hzC
    have hc'' := hUcells c'' (hsys.facesC hc''Cf) ⟨z, hbU hzb, hzc''⟩
    have hwc'' : w ⊆ c'' := by
      rcases hc'' with rfl | rfl
      · exact hwm
      · exact hwp
    rw [← hcuniq c'' hc''Cf hwc'']
    exact hzc''
  have hwB : wallSystemCell ρ w ⊆ BdM := by
    intro z hz
    rw [hsys.eqBd]
    exact mem_iUnion₂.mpr ⟨w, hwBf, hz⟩
  refine ⟨A, r, 0, _, _, _, _, 0, 0, ⟨hblk, Set.disjoint_of_subset_left hbU hUskel,
    Or.inr (Or.inr ⟨c, hsys.facesC hcCf, w, hw, rfl, hwc, hAℓ, hCsub, ?_, ?_,
      fun w' hw' z hz => hUwalls w' hw' ⟨hbU hz.1, hz.2⟩⟩)⟩,
    fun z hz => interior_subset (hbox hz).1.2, hA0, Or.inr ⟨rfl, hAℓ⟩⟩
  · obtain ⟨z, hz, hAz⟩ := hpts ((0 : ℝ), (0 : ℝ), r / 2)
      ⟨by simp only [abs_zero]; exact hr.le, by simp only [abs_zero]; exact hr.le,
        by linarith, by linarith⟩
    have hℓz : ℓ (ec z) = r / 2 := by rw [← hAℓ, hAz]
    have hzs : z ∈ ec.source := hz.1
    have hzC : z ∈ C := (hsys.chartC i₀ z hzs).mpr (by rw [hℓz]; linarith)
    have hzc : z ∈ wallSystemCell ρ c := hCsub ⟨hz, hzC⟩
    refine ⟨z, hz, ?_⟩
    by_contra hni
    obtain ⟨w', hw', hzw'⟩ :=
      mem_iUnion₂.mp (wallSystemCell_sdiff_subset_iUnion_wall (hsys.facesC hcCf) ⟨hzc, hni⟩)
    have hzw := hUwalls w' hw' ⟨hbU hz, hzw'⟩
    have hzB := hwB hzw
    have h0 := (hsys.chartBd i₀ z hzs).mp hzB
    rw [hℓz] at h0
    linarith
  · rintro z ⟨hzb, hzB⟩
    rw [hsys.eqBd] at hzB
    obtain ⟨w'', hw''Bf, hzw''⟩ := mem_iUnion₂.mp hzB
    exact hUwalls w'' (hsys.facesBd hw''Bf) ⟨hbU hzb, hzw''⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryCrossingBlock

section EdgeCrossingBlock

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Ambient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem exists_wallProductBlock_of_edge_crossing {BdM C : Set M} {ι : Type}
    (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    {g : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsCompact S) (hgc : ContinuousOn g S)
    {R Ac Lc Rc : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2))}
    {Bv : Finset (EuclideanSpace ℝ (Fin 2))}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hRS : Rc.space ⊆ S)
    (hLspace : Lc.space = Rc.space ∩ frontier S)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hgR : ∀ z ∈ Rc.space, g z ∈ (ecf i₀).source ∧ ecf i₀ (g z) = simplicialMap R φ z)
    {y : M} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} (hne : x₁ ≠ x₂) (hgx₁ : g x₁ = y)
    (hgx₂ : g x₂ = y) (hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂)
    (hRnb₁ : R.space ∈ 𝓝[S] x₁)
    (hfree₁ : ∀ σ ∈ R.faces, x₁ ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∀ v ∈ σ, v ∉ Ac.space)
    {σ₁ σ₂ : Finset (EuclideanSpace ℝ (Fin 2))} (hσ₁ : σ₁ ∈ R.faces) (hσ₂ : σ₂ ∈ R.faces)
    (h2₁ : σ₁.card = 2) (h3₂ : σ₂.card = 3) (hdisj : Disjoint σ₁ σ₂)
    (hfr₂ : ∀ v ∈ σ₂, v ∉ Ac.space)
    (hx₁ : x₁ ∈ Analysis.Convex.openSimplex σ₁) (hx₂ : x₂ ∈ Analysis.Convex.openSimplex σ₂)
    (hyE : y ∈ interior (Eb i₀)) (hnowall : ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w) :
    ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
      (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
      WallProductBlock g S (ecf i₀) (ℓf i₀) BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
        chartBlock (ecf i₀) A r tlo ⊆ Eb i₀ ∧ A (ecf i₀ y) = 0 ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓf i₀ q)) := by
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hℓ0 : ℓ ≠ 0 := hsys.normalNe i₀
  have : Finite R.faces := hRsfin.to_subtype
  have hhull : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      ∀ z ∈ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2))), z ∈ Rc.space :=
    fun hσ z hz => hsub.space_eq ▸ R.convexHull_subset_space hσ hz
  have hvert : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      (σ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices :=
    fun hσ v hv => R.down_closed hσ (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hv))
      (Finset.singleton_nonempty v)
  have hint : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces → σ.card = 3 →
      interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = Analysis.Convex.openSimplex σ :=
    fun hσ h3 => interior_convexHull_eq_openSimplex (R.indep hσ)
      (by rw [h3, finrank_euclideanSpace_fin])
  have hvσ : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}, σ ∈ R.faces →
      EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
      ∀ v ∈ σ, A v = φ v := by
    intro σ A hσ hA v hv
    rw [← hA (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))]
    exact simplicialMap_vertex R φ
      (R.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v))
  have hAform : ∀ (A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (x z : EuclideanSpace ℝ (Fin 2)), A z = A x + A.linear (z - x) := by
    intro A x z
    have h := A.linearMap_vsub z x
    rw [vsub_eq_sub, vsub_eq_sub] at h
    rw [h]
    abel
  have hinjA : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}
      {A : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
      {x : EuclideanSpace ℝ (Fin 2)}, σ ∈ R.faces → σ.card = 3 → (∀ v ∈ σ, v ∉ Ac.space) →
      EqOn (simplicialMap R φ) A (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
      x ∈ Analysis.Convex.openSimplex σ → Function.Injective A.linear := by
    intro σ A x hσ h3 hfr hA hx
    have hind : AffineIndependent ℝ (fun v : σ => φ (v : EuclideanSpace ℝ (Fin 2))) :=
      affineIndependent_of_wallGuard hℓ0 hguard (hvert hσ) (by omega)
        ((Finset.card_le_card Finset.inter_subset_left).trans h3.le) hfr
    have hind' : AffineIndependent ℝ
        (fun v : (σ ∪ σ : Finset _) => φ (v : EuclideanSpace ℝ (Fin 2))) := by
      rw [Finset.union_self]
      exact hind
    refine linear_injective_of_injOn_of_interior_nonempty
      (C := convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) ?_
      ⟨x, by rw [hint hσ h3]; exact hx⟩
    intro z hz z' hz' h
    exact eq_of_simplicialMap_eq_of_affineIndependent R φ hσ hσ hz hz' hind'
      (by rw [hA hz, hA hz', h])
  have hguard4 : ∀ {v : EuclideanSpace ℝ (Fin 2)} {τ : Finset (EuclideanSpace ℝ (Fin 2))},
      τ ∈ R.faces → τ.card = 3 → v ∉ τ → {v} ∈ R.faces → (∀ u ∈ insert v τ, u ∉ Ac.space) →
      ¬ (insert v τ ⊆ Bv) →
      AffineIndependent ℝ
        (fun u : (insert v τ : Finset _) => φ (u : EuclideanSpace ℝ (Fin 2))) := by
    intro v τ hτ h3 hvτ hv hfr hB
    obtain ⟨u, hu, huB⟩ := Finset.not_subset.mp hB
    refine affineIndependent_of_wallGuard hℓ0 hguard ?_ ?_ ?_ hfr
    · rw [Finset.coe_insert]
      exact insert_subset hv (hvert hτ)
    · rw [Finset.card_insert_of_notMem hvτ, h3]
    · have hlt : (insert v τ ∩ Bv).card < (insert v τ).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun h => huB ?_⟩)
        have hmem : u ∈ insert v τ ∩ Bv := by
          rw [h]
          exact hu
        exact (Finset.mem_inter.mp hmem).2
      rw [Finset.card_insert_of_notMem hvτ, h3] at hlt
      omega
  have hfarpt : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)},
      IsClosed H → x ∉ H → ∃ ε > 0, Disjoint H (ball x ε) := by
    intro H x hcl hxn
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl x hxn
    exact ⟨ε, hε, Set.disjoint_left.mpr fun z hz hzb => hball hzb hz⟩
  have hclosed : ∀ σ : Finset (EuclideanSpace ℝ (Fin 2)),
      IsClosed (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun σ => (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨A₂, hA₂⟩ := exists_affineMap_eqOn_simplicialMap R φ hσ₂
  have hL₂ := hinjA hσ₂ h3₂ hfr₂ hA₂ hx₂
  have hx₁h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₁ hx₁
  have hx₂h := DifferentialGeometry.Analysis.Convex.openSimplex_subset_convexHull σ₂ hx₂
  have hRx₁ : x₁ ∈ Rc.space := hhull hσ₁ x₁ hx₁h
  have hRx₂ : x₂ ∈ Rc.space := hhull hσ₂ x₂ hx₂h
  have hysrc : y ∈ ec.source := hgx₁ ▸ (hgR x₁ hRx₁).1
  have hy'₂ : A₂ x₂ = ec y := by rw [← hA₂ hx₂h, ← (hgR x₂ hRx₂).2, hgx₂]
  have hec₂ : ∀ z ∈ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + A₂.linear (z - x₂) := fun z hz => by
    rw [(hgR z (hhull hσ₂ z hz)).2, hA₂ hz, hAform A₂ x₂ z, hy'₂]
  have hx₂int : x₂ ∈ interior S :=
    interior_mono (fun z hz => hRS (hhull hσ₂ z hz)) (by rw [hint hσ₂ h3₂]; exact hx₂)
  have hℓy : ℓ (ec y) ≠ 0 := by
    intro h0
    rw [← hgx₂, (hgR x₂ hRx₂).2] at h0
    have hL := (hpzero x₂ hRx₂).mp h0
    rw [hLspace] at hL
    exact hL.2.2 hx₂int
  have hyB : y ∉ BdM := fun hyB => hℓy ((hsys.chartBd i₀ y hysrc).mp hyB)
  have hx₁int : x₁ ∈ interior S := by
    by_contra hni
    have hL : x₁ ∈ Lc.space := by
      rw [hLspace]
      exact ⟨hRx₁, subset_closure (hRS hRx₁), hni⟩
    have h0 := (hpzero x₁ hRx₁).mpr hL
    rw [← (hgR x₁ hRx₁).2, hgx₁] at h0
    exact hℓy h0
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2₁
  obtain ⟨cp, hcp, hτp⟩ := exists_insert_mem_faces_of_mem_closure_interior R hσ₁ h2₁ hx₁ hRnb₁
    (subset_closure hx₁int)
  obtain ⟨G, θ, -, -, hxθ, hG, hdec, hker, hGa, hGb, hGc⟩ :=
    exists_edgeSideCoordinates R hab hx₁ hcp hτp
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp G.toLinearMap
  have hf : ∀ ζ, f ζ = (G ζ).2 := fun _ => rfl
  have hfσ : ∀ v ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))), f (v - x₁) = 0 := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hGa
    · rw [Finset.mem_singleton.mp hv]
      exact hGb
  have hfhull : ∀ z ∈ convexHull ℝ ((({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2)))), f (z - x₁) = 0 := by
    have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) | f (q - x₁) = 0} := by
      have h : {q : EuclideanSpace ℝ (Fin 2) | f (q - x₁) = 0} =
          (f.toAffineMap.comp ((AffineEquiv.vaddConst ℝ x₁).symm.toAffineMap)) ⁻¹' {0} := by
        ext q
        simp [vsub_eq_sub]
      rw [h]
      exact (convex_singleton (0 : ℝ)).affine_preimage _
    exact fun z hz => convexHull_min (fun v hv => hfσ v (Finset.mem_coe.mp hv)) hconv hz
  have hfcp : f (cp - x₁) = 1 := hGc
  obtain ⟨cm, hcm, hτm, hfcm⟩ : ∃ c', c' ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∧
      insert c' ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ R.faces ∧ f (c' - x₁) < 0 := by
    obtain ⟨U₁, hU₁, hU₁R⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hRnb₁
    have hN := Filter.inter_mem (Filter.inter_mem (isOpen_interior.mem_nhds hx₁int) hU₁)
      (eventually_mem_space_iff_mem_coface R hσ₁ hx₁)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
    set n : EuclideanSpace ℝ (Fin 2) := cp - x₁ with hn
    set t : ℝ := ε / (2 * (‖n‖ + 1)) with ht
    have hden : 0 < 2 * (‖n‖ + 1) := by positivity
    have htpos : 0 < t := div_pos hε hden
    have hz₀ : x₁ - t • n ∈ ball x₁ ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos htpos]
      have h1 : t * ‖n‖ ≤ t * (‖n‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) htpos.le
      have h2 : t * (‖n‖ + 1) = ε / 2 := by
        rw [ht]
        field_simp
      exact h1.trans_lt (h2.trans_lt (half_lt_self hε))
    obtain ⟨⟨hzint, hzU⟩, hzev⟩ := hball hz₀
    have hzR : x₁ - t • n ∈ R.space := hU₁R ⟨hzU, interior_subset hzint⟩
    obtain ⟨u, hu, hσu, hzu⟩ := hzev.mp hzR
    have hfz : f (x₁ - t • n - x₁) = -t := by
      rw [sub_sub_cancel_left, map_neg, map_smul, hfcp, smul_eq_mul, mul_one]
    have hune : u ≠ {a, b} := by
      intro h
      rw [h] at hzu
      have := hfhull _ hzu
      rw [hfz] at this
      exact (neg_ne_zero.mpr htpos.ne') this
    obtain ⟨c', hc', hu'⟩ := exists_eq_insert_of_ssubset_of_card_eq_two R h2₁ hu hσu hune
    rw [hu'] at hzu hu
    obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hc' f hfσ hzu
    refine ⟨c', hc', hu, ?_⟩
    rw [hfz] at hfr
    by_contra hge
    push Not at hge
    exact (neg_neg_of_pos htpos).not_ge (hfr.symm ▸ mul_nonneg hr hge)
  have hcpcm : cp ≠ cm := by
    intro h
    rw [h] at hfcp
    rw [hfcp] at hfcm
    exact (not_lt_of_ge zero_le_one) hfcm
  have hcard : ∀ {c : EuclideanSpace ℝ (Fin 2)},
      c ∉ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) →
        (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).card = 3 := by
    intro c hc
    rw [Finset.card_insert_of_notMem hc, Finset.card_pair hab]
  have hx₁τ : ∀ c : EuclideanSpace ℝ (Fin 2), x₁ ∈ convexHull ℝ
      (((insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) : Finset _) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    fun c => convexHull_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hx₁h
  have hfrp := hfree₁ _ hτp (hx₁τ cp)
  have hfrm := hfree₁ _ hτm (hx₁τ cm)
  obtain ⟨Ap, hAp⟩ := exists_affineMap_eqOn_simplicialMap R φ hτp
  obtain ⟨Am, hAm⟩ := exists_affineMap_eqOn_simplicialMap R φ hτm
  have hLm : Function.Injective Am.linear := hinjA hτm (hcard hcm) hfrm hAm
    (centroid_mem_openSimplex (R.nonempty_of_mem_faces hτm))
  have hApx : Ap x₁ = ec y := by rw [← hAp (hx₁τ cp), ← (hgR x₁ hRx₁).2, hgx₁]
  have hAmx : Am x₁ = ec y := by rw [← hAm (hx₁τ cm), ← (hgR x₁ hRx₁).2, hgx₁]
  have hmemτ : ∀ {c v : EuclideanSpace ℝ (Fin 2)}, v ∈ ({a, b} : Finset _) →
      v ∈ insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    fun hv => Finset.mem_insert_of_mem hv
  have hLe : Ap.linear (b - a) = Am.linear (b - a) := by
    have h1 := Ap.linearMap_vsub b a
    have h2 := Am.linearMap_vsub b a
    rw [vsub_eq_sub, vsub_eq_sub] at h1 h2
    rw [h1, h2, hvσ hτp hAp b (hmemτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))),
      hvσ hτp hAp a (hmemτ (Finset.mem_insert_self a {b})),
      hvσ hτm hAm b (hmemτ (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))),
      hvσ hτm hAm a (hmemτ (Finset.mem_insert_self a {b}))]
  set w : EuclideanSpace ℝ (Fin 3) := Ap.linear (cp - x₁) - Am.linear (cp - x₁) with hw
  have hdecomp : ∀ (A' : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
      (ζ : EuclideanSpace ℝ (Fin 2)),
      A'.linear ζ = (G ζ).1 • A'.linear (b - a) + (G ζ).2 • A'.linear (cp - x₁) := by
    intro A' ζ
    have h := congrArg A'.linear (hdec ζ)
    rw [map_add, map_smul, map_smul] at h
    exact h
  have hD : ∀ z, Ap z = Am z + f (z - x₁) • w := by
    intro z
    rw [hAform Ap x₁ z, hAform Am x₁ z, hApx, hAmx, hdecomp Ap (z - x₁), hdecomp Am (z - x₁),
      hLe, hf, hw]
    simp only [smul_sub]
    abel
  have hAmz : ∀ z, Am z = ec y + ((G (z - x₁)).1 • Am.linear (b - a) +
      (G (z - x₁)).2 • Am.linear (cp - x₁)) := by
    intro z
    rw [hAform Am x₁ z, hAmx, hdecomp Am (z - x₁)]
  have hbent : ∀ z ∈ convexHull ℝ ((insert cp ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :
      Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∪ convexHull ℝ ((insert cm ({a, b} :
      Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))),
      ec (g z) = ec y + ((G (z - x₁)).1 • Am.linear (b - a) +
        (G (z - x₁)).2 • Am.linear (cp - x₁) + max (G (z - x₁)).2 0 • w) := by
    rintro z (hz | hz)
    · obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hcp f hfσ hz
      rw [hfcp, mul_one] at hfr
      have hmax : max (G (z - x₁)).2 0 = (G (z - x₁)).2 := by
        rw [← hf, hfr]
        exact max_eq_left hr
      rw [(hgR z (hhull hτp z hz)).2, hAp hz, hD z, hAmz z, hmax, hf]
      abel
    · obtain ⟨r, hr, hfr⟩ := exists_apply_sub_eq_mul_of_mem_convexHull_insert hcm f hfσ hz
      have hmax : max (G (z - x₁)).2 0 = 0 := by
        rw [← hf, hfr]
        exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr hfcm.le)
      rw [(hgR z (hhull hτm z hz)).2, hAm hz, hAmz z, hmax, zero_smul, add_zero]
  have hen : ∀ α β : ℝ, α • (b - a) + β • (cp - x₁) = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h1 := hG α β
    rw [h, map_zero] at h1
    exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
  have hcpτm : cp ∉ insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hcpcm, hcp⟩
  have hwr : w ∉ LinearMap.range Am.linear := by
    rintro ⟨ζ, hζ⟩
    have hφ : φ cp = Am (cp + ζ) := by
      rw [← hvσ hτp hAp cp (Finset.mem_insert_self cp _), hD cp, hfcp, one_smul, ← hζ,
        hAform Am cp (cp + ζ), add_sub_cancel_left]
    have hsub' : insert cp ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆
        insert cp (insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) :=
      Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    have hnotB : ¬ (insert cp (insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) ⊆ Bv) :=
      fun h => not_subset_boundaryVertices_of_card_eq_three hsub hRS hLspace hBvL hpzero hτp
        (hcard hcp) (hsub'.trans h)
    have hfr4 : ∀ u ∈ insert cp (insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))),
        u ∉ Ac.space := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfrp _ (Finset.mem_insert_self _ _)
      · exact hfrm u hu
    exact not_affineIndependent_insert_of_mem_range (R.indep hτm)
      (by rw [hcard hcm, finrank_euclideanSpace_fin]) (hvσ hτm hAm) hcpτm hφ
      (hguard4 hτm (hcard hcm) hcpτm (hvert hτp (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)))
        hfr4 hnotB)
  have haσ₂ : a ∉ σ₂ := fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a {b}) h
  have her : Am.linear (b - a) ∉ LinearMap.range A₂.linear := by
    rintro ⟨ζ, hζ⟩
    have hφ : φ a = A₂ (x₂ + (-θ) • ζ) := by
      rw [← hvσ hτm hAm a (hmemτ (Finset.mem_insert_self a {b})), hAform Am x₁ a, hAmx,
        hAform A₂ x₂ (x₂ + (-θ) • ζ), hy'₂, add_sub_cancel_left, map_smul, hζ, ← map_smul]
      congr 2
      rw [hxθ]
      simp only [neg_smul, smul_sub]
      abel
    have hnotB : ¬ (insert a σ₂ ⊆ Bv) :=
      fun h => not_subset_boundaryVertices_of_card_eq_three hsub hRS hLspace hBvL hpzero hσ₂ h3₂
        ((Finset.subset_insert _ _).trans h)
    have hfr4 : ∀ u ∈ insert a σ₂, u ∉ Ac.space := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hfree₁ _ hσ₁ hx₁h _ (Finset.mem_insert_self _ _)
      · exact hfr₂ u hu
    exact not_affineIndependent_insert_of_mem_range (R.indep hσ₂)
      (by rw [h3₂, finrank_euclideanSpace_fin]) (hvσ hσ₂ hA₂) haσ₂ hφ
      (hguard4 hσ₂ h3₂ haσ₂ (hvert hσ₁ (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) hfr4
        hnotB)
  obtain ⟨A, μ, μ', F₂, hAb, hA2⟩ := exists_affineEquiv_bentSheet finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin hLm hL₂ hen hwr her (ec y)
  have hA0 : A (ec y) = 0 := by
    have h := hA2 0
    simp only [map_zero, add_zero] at h
    rw [h]
    rfl
  obtain ⟨εp, hεp, hbp⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτp) hx₁ hcp
    f hker (by rw [hfcp]; norm_num)
  obtain ⟨εm, hεm, hbm⟩ := exists_pos_forall_mem_ball_mem_convexHull_insert (R.indep hτm) hx₁ hcm
    f hker hfcm.ne
  set H₁ : Set (EuclideanSpace ℝ (Fin 2)) := convexHull ℝ ((insert cp ({a, b} :
    Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) : Set (EuclideanSpace ℝ (Fin 2))) ∪
    convexHull ℝ ((insert cm ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) : Finset _) :
    Set (EuclideanSpace ℝ (Fin 2))) with hH₁
  have hballH : ∀ z ∈ ball x₁ (min εp εm), z ∈ H₁ := by
    intro z hz
    rcases le_or_gt 0 (f (z - x₁)) with h | h
    · exact Or.inl (hbp z (ball_subset_ball (min_le_left _ _) hz) (by rw [hfcp, mul_one]; exact h))
    · exact Or.inr (hbm z (ball_subset_ball (min_le_right _ _) hz)
        (mul_nonneg_of_nonpos_of_nonpos h.le hfcm.le))
  have hH₁R : ∀ z ∈ H₁, z ∈ Rc.space := by
    rintro z (hz | hz)
    · exact hhull hτp z hz
    · exact hhull hτm z hz
  have hx₂H₁ : x₂ ∉ H₁ := by
    have hnot : ∀ {c : EuclideanSpace ℝ (Fin 2)},
        insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) ∈ R.faces →
        x₂ ∉ convexHull ℝ ((insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :
          Finset _) : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro c hτ h
      have hs := face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₂ hτ hx₂ h
      have h3 : (insert c ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).card ≤ 3 := by
        have hh := (R.indep hτ).card_le_finrank_succ
        have h2' := Submodule.finrank_le
          (vectorSpan ℝ (Set.range ((↑) : (insert c ({a, b} : Finset _) : Finset _) →
            EuclideanSpace ℝ (Fin 2))))
        rw [Fintype.card_coe] at hh
        rw [finrank_euclideanSpace_fin] at h2'
        omega
      have heq := Finset.eq_of_subset_of_card_le hs (by rw [h3₂]; exact h3)
      exact haσ₂ (by rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self a {b}))
    rintro (h | h)
    · exact hnot hτp h
    · exact hnot hτm h
  have hx₁σ₂ : x₁ ∉ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro h
    have hs := face_subset_of_mem_openSimplex_of_mem_convexHull R hσ₁ hσ₂ hx₁ h
    exact haσ₂ (hs (Finset.mem_insert_self a {b}))
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (by rw [hint hσ₂ h3₂]; exact hx₂))
  obtain ⟨ε₃, hε₃, hfar₃⟩ := hfarpt ((hclosed _).union (hclosed _)) hx₂H₁
  obtain ⟨ε₄, hε₄, hfar₄⟩ := hfarpt (hclosed σ₂) hx₁σ₂
  have hd12 : 0 < dist x₁ x₂ := dist_pos.mpr hne
  obtain ⟨ρ', hρ'pos, hρ1, hρ2, hρ3, hρ4, hρ5⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ min εp εm ∧
      ρ' ≤ ε₂ ∧ ρ' ≤ ε₃ ∧ ρ' ≤ ε₄ ∧ ρ' ≤ dist x₁ x₂ / 2 :=
    ⟨min (min (min εp εm) ε₂) (min (min ε₃ ε₄) (dist x₁ x₂ / 2)),
      lt_min (lt_min (lt_min hεp hεm) hε₂) (lt_min (lt_min hε₃ hε₄) (half_pos hd12)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hballs : Disjoint (ball x₁ ρ') (ball x₂ ρ') :=
    Metric.ball_disjoint_ball (by linarith only [hρ5])
  obtain ⟨Osep, hOsep, hyOsep, hsep⟩ :=
    exists_isOpen_inter_preimage_subset_ball_union hS hgc hfib hρ'pos
  have hycell : ∃ c ∈ wallSystemCells Q, y ∈ wallSystemCellInt ρ c := by
    have hcov := iUnion_wallSystemCell_eq_univ hsys.rangeEq hsys.memCell
    have hy : y ∈ ⋃ c ∈ wallSystemCells Q, wallSystemCell ρ c := by
      rw [hcov]
      exact mem_univ y
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp hy
    refine ⟨c, hc, ?_⟩
    by_contra hni
    obtain ⟨w', hw', hyw'⟩ :=
      mem_iUnion₂.mp (wallSystemCell_sdiff_subset_iUnion_wall hc ⟨hyc, hni⟩)
    exact hnowall w' hw' hyw'
  obtain ⟨c, hc, hyc⟩ := hycell
  have hcint : IsOpen (wallSystemCellInt ρ c) :=
    isOpen_wallSystemCellInt hsys.finiteFaces hsys.continuous hsys.rangeEq hsys.dimLe hc
  have hBdc : IsClosed BdM := hsys.isClosed_physicalBoundary
  set O : Set M := wallSystemCellInt ρ c ∩ interior (Eb i₀) ∩ BdMᶜ with hO
  have hOo : IsOpen O := (hcint.inter isOpen_interior).inter hBdc.isOpen_compl
  obtain ⟨r, hr, hsmall⟩ := exists_pos_chartBlock_subset_of_isOpen ec A hysrc hA0
    (hOo.inter hOsep) ⟨⟨⟨hyc, hyE⟩, hyB⟩, hyOsep⟩
  obtain ⟨hbox, hcpt, hsrcl, -⟩ := hsmall r (-r) hr le_rfl le_rfl
  obtain ⟨ΦG, hΦG⟩ := exists_homeomorph_apply_eq_sub G x₁
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_kinkShear μ μ'
  obtain ⟨Φ₂, hΦ₂⟩ := exists_homeomorph_apply_eq_sub F₂ x₂
  have hr0 : -r ≠ 0 := neg_ne_zero.mpr hr.ne'
  have hpoly : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces →
      IsHPolytope (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun hσ => isHPolytope_convexHull_of_affineIndependent _ (R.indep hσ)
  have hpa0 : IsPiecewiseAffineOn (fun _ : ℝ × ℝ => (0 : ℝ)) univ :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ)) isOpen_univ).congr
      fun _ _ => rfl
  have hpam : IsPiecewiseAffineOn (fun q : ℝ × ℝ => max q.2 0) univ :=
    (isPiecewiseAffineOn_add_mul_max (AffineMap.const ℝ (ℝ × ℝ) (0 : ℝ))
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap 1).congr fun q _ => by simp
  have hAbent : ∀ z ∈ H₁, A (ec (g z)) = (max (G (z - x₁)).2 0,
      (G (z - x₁)).1 - μ' * (G (z - x₁)).2 - μ * max (G (z - x₁)).2 0, (G (z - x₁)).2) := by
    intro z hz
    rw [hbent z hz, hAb]
  have hpl₁ : IsPiecewiseAffineOn (fun z => A (ec (g z))) H₁ := by
    refine IsPiecewiseAffineOn.union_of_isClosed ?_ ?_ (hclosed _) (hclosed _)
    · refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp Ap)
        (hpoly hτp)).congr fun z hz => ?_
      simp only [AffineMap.comp_apply]
      rw [(hgR z (hhull hτp z hz)).2, hAp hz]
      rfl
    · refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp Am)
        (hpoly hτm)).congr fun z hz => ?_
      simp only [AffineMap.comp_apply]
      rw [(hgR z (hhull hτm z hz)).2, hAm hz]
      rfl
  have hpl₂ : IsPiecewiseAffineOn (fun z => A (ec (g z)))
      (convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2)))) := by
    refine (isPiecewiseAffineOn_of_affine_of_isHPolytope (A.toAffineMap.comp A₂)
      (hpoly hσ₂)).congr fun z hz => ?_
    simp only [AffineMap.comp_apply]
    rw [(hgR z (hhull hσ₂ z hz)).2, hA₂ hz]
    rfl
  have hgraph₁ : ∀ z ∈ H₁, (A (ec (g z))).1 =
      (fun q : ℝ × ℝ => max q.2 0) ((A (ec (g z))).2.1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hAbent z hz]
  have hgraph₂ : ∀ z ∈ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))),
      (A (ec (g z))).2.1 = (fun _ : ℝ × ℝ => (0 : ℝ)) ((A (ec (g z))).1, (A (ec (g z))).2.2) := by
    intro z hz
    rw [hec₂ z hz, hA2]
  have hΦ₁ : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ H₁, blockSheetProjA ec A g z = Φ z) ∧
        ∀ z ∈ ball x₁ ρ', (z ∈ S ↔ (-r = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨ΦG.trans Ψ, fun z hz => ?_, fun z hz => ⟨fun _ h => absurd h hr0,
      fun _ => hRS (hH₁R z (hballH z (ball_subset_ball hρ1 hz)))⟩⟩
    simp only [blockSheetProjA, Homeomorph.trans_apply]
    rw [hAbent z hz, hΦG, hΨ]
  have hΦ₂' : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ z ∈ convexHull ℝ (σ₂ : Set (EuclideanSpace ℝ (Fin 2))), blockSheetProjB ec A g z = Φ z) ∧
        ∀ z ∈ ball x₂ ρ', (z ∈ S ↔ (-r = 0 → 0 ≤ (Φ z).2)) := by
    refine ⟨Φ₂, fun z hz => ?_, fun z hz => ⟨fun _ h => absurd h hr0,
      fun _ => hRS (hhull hσ₂ z (hb₂ (ball_subset_ball hρ2 hz)))⟩⟩
    simp only [blockSheetProjB]
    rw [hec₂ z hz, hA2, hΦ₂]
  have hblk := isStableCrossingBlock_of_sheets (ℓ := ℓ) (BdM := BdM) hr one_pos le_rfl le_rfl
    (by norm_num) hcpt hsrcl
    (Or.inl ⟨rfl, Set.disjoint_of_subset_left (hbox.trans inter_subset_left)
      (Set.disjoint_left.mpr fun z hz hzB => hz.2 hzB)⟩)
    (fun h => absurd h hr0) hgc hbox (fun z hz => hsep ⟨hz.1, hz.2.2⟩) hballs
    (fun z hz => hRS (hH₁R z hz)) (fun z hz => hRS (hhull hσ₂ z hz))
    (fun z hz => hballH z (ball_subset_ball hρ1 hz.2))
    (fun z hz => hb₂ (ball_subset_ball hρ2 hz.2))
    (hfar₃.mono_right (ball_subset_ball hρ3)) (hfar₄.mono_right (ball_subset_ball hρ4))
    ((hpoly hτp).isPolyhedron.union (hpoly hτm).isPolyhedron) (hpoly hσ₂).isPolyhedron
    (fun z hz => (hgR z (hH₁R z hz)).1) (fun z hz => (hgR z (hhull hσ₂ z hz)).1) hpl₁ hpl₂
    hgraph₁ hgraph₂ hΦ₁ hΦ₂' (fun _ _ _ => by simp) (fun _ _ _ => by simp) hpam hpa0
  have hbc : chartBlock ec A r (-r) ⊆ wallSystemCellInt ρ c := fun z hz => (hbox hz).1.1.1
  exact ⟨A, r, -r, _, _, _, _, 0, 0, ⟨hblk, Set.disjoint_of_subset_left hbc
    (disjoint_wallSystemCellInt_wallSystemSkeleton hc), Or.inl ⟨c, hc, rfl, hbc⟩⟩,
    fun z hz => interior_subset (hbox hz).1.1.2, hA0, Or.inl rfl⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear

end EdgeCrossingBlock

open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section MetricAmbient

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]

open Classical in
theorem wallProductBlocks_of_wallGenericity (D : SingularTwoCell M) {BdM C W V Kt : Set M}
    {ι : Type} (ecf : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓf : ι → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) (Eb Eb' : ι → Set M)
    {Q : Geometry.SimplicialComplex ℝ Ea} {ρ : M → Ea} {Cf Bf : Set (Finset Ea)}
    {ε κ : ℝ} (i₀ : ι)
    (hsys : IsCommonWallSystem Q ρ Cf Bf BdM C ecf ℓf Eb Eb')
    (hfiber : ∀ y, (D.domain ∩ ⇑D ⁻¹' {y}).encard ≤ 2)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain)
    (hmapC : MapsTo (⇑D) D.domain C) (hκ : 0 < κ)
    (hVopen : IsOpen V) (hVec : closure V ⊆ (ecf i₀).source) (hWV : closure W ⊆ V)
    (hWE : closure W ⊆ interior (Eb i₀))
    (Rc Lc Ac R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 2)))
    (Bv : Finset (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hRfin : Rc.faces.Finite) (hRdom : Rc.space ⊆ D.domain) (hRV : Rc.space ⊆ ⇑D ⁻¹' V)
    (hLspace : Lc.space = Rc.space ∩ frontier D.domain)
    (hsub : IsSubdivision R Rc) (hRsfin : R.faces.Finite) (hε : 0 < ε)
    (hBvL : ∀ v ∈ R.vertices, v ∈ Bv ↔ v ∈ Lc.space)
    (hsmall : ∀ x ∈ Rc.space, dist (simplicialMap R φ x) (ecf i₀ (D x)) < ε)
    (hpnonneg : ∀ x ∈ Rc.space, 0 ≤ ℓf i₀ (simplicialMap R φ x))
    (hpzero : ∀ x ∈ Rc.space, ℓf i₀ (simplicialMap R φ x) = 0 ↔ x ∈ Lc.space)
    (hfrozen : EqOn (simplicialMap R φ) (fun x => ecf i₀ (D x)) Ac.space)
    (hmaps : MapsTo (simplicialMap R φ) Rc.space (⇑(ecf i₀) '' V))
    (hD'K : regionGluedMap D (ecf i₀) R φ Rc '' Rc.space ⊆ Kt) (hKV : Kt ⊆ V)
    (hinj' : UniformInjectivityScale D.domain (regionGluedMap D (ecf i₀) R φ Rc) κ)
    (hgcont : ContinuousOn (regionGluedMap D (ecf i₀) R φ Rc) D.domain)
    (hgfiber : ∀ y,
      (D.domain ∩ regionGluedMap D (ecf i₀) R φ Rc ⁻¹' {y}).encard ≤ 2)
    (hguard : ∀ s : Finset (EuclideanSpace ℝ (Fin 2)),
      (s : Set (EuclideanSpace ℝ (Fin 2))) ⊆ R.vertices → s.card ≤ 4 →
        (s ∩ Bv).card ≤ Module.finrank ℝ (LinearMap.ker (ℓf i₀)) + 1 →
        AffineIndependent ℝ
          (fun v : (s.filter fun x => x ∈ Ac.space) => φ (v : EuclideanSpace ℝ (Fin 2))) →
        AffineIndependent ℝ (fun v : s => φ (v : EuclideanSpace ℝ (Fin 2))))
    (hfree : ∀ y ∈ closure W,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y)
    (hgenskel : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      FreeSourceGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain y →
        y ∉ wallSystemSkeleton Q ρ)
    (hgenfold : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ σ ∈ R.faces, σ.card ≤ 2 →
          y ∈ regionGluedMap D (ecf i₀) R φ Rc ''
              (Rc.space ∩ convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) →
            ∀ w ∈ wallSystemWalls Q, y ∉ wallSystemCell ρ w)
    (hgencross : ∀ y ∈ doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain,
      IsFreeInteriorDoubleGerm R Ac (regionGluedMap D (ecf i₀) R φ Rc) D.domain BdM y →
        ∀ w ∈ wallSystemWalls Q, y ∈ wallSystemCell ρ w →
          ∃ cm ∈ wallSystemCells Q, ∃ cp ∈ wallSystemCells Q, cm ≠ cp ∧
            y ∈ wallSystemCell ρ cm ∧ y ∈ wallSystemCell ρ cp ∧
            ∀ U ∈ 𝓝 y,
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cm).Nonempty ∧
              (doublePointSet (regionGluedMap D (ecf i₀) R φ Rc) D.domain ∩ U ∩
                wallSystemCellInt ρ cp).Nonempty) :
    ∃ η' : ℝ, 0 < η' ∧
      HasWallProductBlocks (regionGluedMap D (ecf i₀) R φ Rc) D.domain ecf ℓf Eb BdM C
        Q ρ (closure W) η' := by
  let _ := hfiber
  let _ := hproper
  let _ := hVopen
  let _ := hWV
  let _ := hRfin
  let _ := hRV
  let _ := hε
  let _ := hsmall
  let _ := hfrozen
  let _ := hD'K
  let _ := hKV
  set g := regionGluedMap D (ecf i₀) R φ Rc with hgdef
  set S := D.domain with hSdef
  set ec := ecf i₀ with hecdef
  set ℓ := ℓf i₀ with hℓdef
  have hS : IsCompact S := D.isPLBall_domain.isPolyhedron.isCompact
  have hSball : closure (interior S) = S := D.isPLBall_domain.closure_interior
  have hRS : Rc.space ⊆ S := hRdom
  have hgR : ∀ z ∈ Rc.space, g z ∈ ec.source ∧ ec (g z) = simplicialMap R φ z := by
    intro z hz
    obtain ⟨v, hvV, hv⟩ := hmaps hz
    have hvs : v ∈ ec.source := hVec (subset_closure hvV)
    have ht : simplicialMap R φ z ∈ ec.target := hv ▸ ec.map_source hvs
    rw [hgdef, regionGluedMap_of_mem D ec R φ hz]
    exact ⟨ec.map_target ht, ec.right_inv ht⟩
  have hgC : MapsTo g S C := by
    intro x hx
    by_cases hxR : x ∈ Rc.space
    · obtain ⟨hs, he⟩ := hgR x hxR
      exact (hsys.chartC i₀ (g x) hs).mpr (by rw [he]; exact hpnonneg x hxR)
    · have hgx : g x = D x := by
        rw [hgdef]
        simp only [regionGluedMap, ite_eq_right hxR]
      rw [hgx]
      exact hmapC hx
  have hpinj : ∀ x ∈ Rc.space, ∀ z ∈ Rc.space, dist x z < κ →
      simplicialMap R φ x = simplicialMap R φ z → x = z := by
    intro x hx z hz hd hp
    refine hinj' x (hRS hx) z (hRS hz) hd ?_
    rw [hgdef, regionGluedMap_of_mem D ec R φ hx, regionGluedMap_of_mem D ec R φ hz, hp]
  have hint3 : ∀ {σ : Finset (EuclideanSpace ℝ (Fin 2))}, σ ∈ R.faces → σ.card = 3 →
      interior (convexHull ℝ (σ : Set (EuclideanSpace ℝ (Fin 2)))) = Analysis.Convex.openSimplex σ :=
    fun hσ h3 => interior_convexHull_eq_openSimplex (R.indep hσ)
      (by rw [h3, finrank_euclideanSpace_fin])
  have key : ∀ y ∈ doublePointSet g S ∩ closure W,
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
        (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
        WallProductBlock g S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
          chartBlock ec A r tlo ⊆ Eb i₀ ∧ A (ec y) = 0 ∧
            (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓ q)) := by
    rintro y ⟨hyd, hyW⟩
    obtain ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩ := hyd
    have hfib : ∀ x ∈ S, g x = y → x = x₁ ∨ x = x₂ := fun x hx hgx =>
      eq_or_eq_of_encard_le_two (hgfiber y) ⟨hx₁S, hgx₁⟩ ⟨hx₂S, hgx₂⟩ ⟨hx, hgx⟩ hne
    have hfr := hfree y hyW
    have hG₁ := hfr x₁ ⟨hx₁S, hgx₁⟩
    have hG₂ := hfr x₂ ⟨hx₂S, hgx₂⟩
    have hx₁R : x₁ ∈ R.space := mem_of_mem_nhdsWithin hx₁S hG₁.1
    have hx₂R : x₂ ∈ R.space := mem_of_mem_nhdsWithin hx₂S hG₂.1
    have hRx₁ : x₁ ∈ Rc.space := hsub.space_eq ▸ hx₁R
    have hRx₂ : x₂ ∈ Rc.space := hsub.space_eq ▸ hx₂R
    have hσ₁ := carrierFace_mem hx₁R
    have hσ₂ := carrierFace_mem hx₂R
    have hx₁o := mem_openSimplex_carrierFace hx₁R
    have hx₂o := mem_openSimplex_carrierFace hx₂R
    have hfr₁ := hG₁.2 _ hσ₁ (mem_convexHull_carrierFace hx₁R)
    have hfr₂ := hG₂.2 _ hσ₂ (mem_convexHull_carrierFace hx₂R)
    have hpeq : simplicialMap R φ x₁ = simplicialMap R φ x₂ := by
      rw [← (hgR x₁ hRx₁).2, ← (hgR x₂ hRx₂).2, hgx₁, hgx₂]
    have hyd : y ∈ doublePointSet g S := ⟨x₁, hx₁S, x₂, hx₂S, hne, hgx₁, hgx₂⟩
    obtain ⟨hdisj, hcases⟩ := faces_cases_of_simplicialMap_eq (hsys.normalNe i₀) hsub hRdom
      hLspace hBvL hpzero hguard hκ hpinj hσ₁ hσ₂ hfr₁ hfr₂ hx₁o hx₂o hne hpeq
    have hyskel : y ∉ wallSystemSkeleton Q ρ := hgenskel y hyd hfr
    have hyE : y ∈ interior (Eb i₀) := hWE hyW
    have hyB_of : ∀ {x : EuclideanSpace ℝ (Fin 2)} {σ : Finset (EuclideanSpace ℝ (Fin 2))},
        σ ∈ R.faces → σ.card = 3 → x ∈ Analysis.Convex.openSimplex σ → x ∈ Rc.space → g x = y → y ∉ BdM := by
      intro x σ hσ h3 hx hxR hgx hyB
      have hxint : x ∈ interior S :=
        interior_mono (fun z hz => hRS (hsub.space_eq ▸ R.convexHull_subset_space hσ hz))
          (by rw [hint3 hσ h3]; exact hx)
      have h0 : ℓ (ec y) = 0 := (hsys.chartBd i₀ y (hgx ▸ (hgR x hxR).1)).mp hyB
      rw [← hgx, (hgR x hxR).2] at h0
      have hL := (hpzero x hxR).mp h0
      rw [hLspace] at hL
      exact hL.2.2 hxint
    rcases hcases with ⟨h3₁, h3₂⟩ | ⟨h2₁, h3₂⟩ | ⟨h3₁, h2₂⟩ | ⟨h2₁, h2₂, hB⟩
    · have hyB := hyB_of hσ₁ h3₁ hx₁o hRx₁ hgx₁
      have hinter : IsFreeInteriorDoubleGerm R Ac g S BdM y := by
        refine ⟨⟨hyB, hfr⟩, fun x hx => ?_⟩
        rcases hfib x hx.1 hx.2 with rfl | rfl
        · exact ⟨_, hσ₁, h3₁, by rw [hint3 hσ₁ h3₁]; exact hx₁o⟩
        · exact ⟨_, hσ₂, h3₂, by rw [hint3 hσ₂ h3₂]; exact hx₂o⟩
      exact exists_wallProductBlock_of_triangle_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRS
        hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hσ₁ hσ₂ h3₁ h3₂ hdisj hfr₁ hfr₂ hx₁o
        hx₂o hyE hyskel (hgencross y hyd hinter)
    · have hyB := hyB_of hσ₂ h3₂ hx₂o hRx₂ hgx₂
      have hnowall := hgenfold y hyd ⟨hyB, hfr⟩ _ hσ₁ h2₁.le
        ⟨x₁, ⟨hRx₁, mem_convexHull_carrierFace hx₁R⟩, hgx₁⟩
      exact exists_wallProductBlock_of_edge_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRsfin
        hRS hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hG₁.1 hG₁.2 hσ₁ hσ₂ h2₁ h3₂ hdisj
        hfr₂ hx₁o hx₂o hyE hnowall
    · have hyB := hyB_of hσ₁ h3₁ hx₁o hRx₁ hgx₁
      have hnowall := hgenfold y hyd ⟨hyB, hfr⟩ _ hσ₂ h2₂.le
        ⟨x₂, ⟨hRx₂, mem_convexHull_carrierFace hx₂R⟩, hgx₂⟩
      exact exists_wallProductBlock_of_edge_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hsub hRsfin
        hRS hLspace hBvL hpzero hguard hgR hne.symm hgx₂ hgx₁
        (fun x hx hgx => (hfib x hx hgx).symm) hG₂.1 hG₂.2 hσ₂ hσ₁ h2₂ h3₁ hdisj.symm hfr₁ hx₂o
        hx₁o hyE hnowall
    · exact exists_wallProductBlock_of_boundary_crossing ecf ℓf Eb Eb' i₀ hsys hS hgcont hgC
        hSball hsub hRsfin hRS hLspace hBvL hpzero hguard hgR hne hgx₁ hgx₂ hfib hG₁.1 hG₂.1 hG₁.2
        hG₂.2 hσ₁ hσ₂ h2₁ h2₂ hdisj hB hx₁o hx₂o hyE hyskel
  have hloc : IsLocallyInjective (S.domRestrict g) := by
    intro x
    refine ⟨ball x (κ / 2), isOpen_ball, mem_ball_self (half_pos hκ), ?_⟩
    intro x₁ hx₁ x₂ hx₂ heq
    apply Subtype.ext
    refine hinj' x₁ x₁.2 x₂ x₂.2 ?_ heq
    have h1 : dist x₁ x₂ < κ := by
      calc dist x₁ x₂ ≤ dist x₁ x + dist x x₂ := dist_triangle _ _ _
        _ < κ / 2 + κ / 2 := by
          rw [dist_comm x x₂]
          exact add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂)
        _ = κ := by ring
    exact h1
  have hDPc : IsCompact (doublePointSet g S) :=
    isCompact_doublePointSet_of_isLocallyInjective hS hgcont hloc
  have hK : IsCompact (doublePointSet g S ∩ closure W) := hDPc.inter_right isClosed_closure
  have key' : ∀ y : ↥(doublePointSet g S ∩ closure W),
      ∃ (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ)
        (SA SB : Set (EuclideanSpace ℝ (Fin 2))) (a b : ℝ × ℝ → ℝ) (La Lb : ℝ),
        WallProductBlock g S ec ℓ BdM C Q ρ A r tlo SA SB a b La Lb 1 ∧
          chartBlock ec A r tlo ⊆ Eb i₀ ∧
          (y : M) ∈ ec.source ∩ (fun z => A (ec z)) ⁻¹'
            {w | |w.1| < r / 2 ∧ |w.2.1| < r / 2 ∧ |w.2.2| < r / 2} ∧
          (tlo = -r ∨ (tlo = 0 ∧ ∀ q, (A q).2.2 = ℓ q)) := by
    rintro ⟨y, hy⟩
    obtain ⟨A, r, tlo, SA, SB, a, b, La, Lb, hwp, hEb, hA0, htlo⟩ := key y hy
    have hr : 0 < r := hwp.1.1
    have hysrc : y ∈ ec.source :=
      hsys.layerSource i₀ (hsys.layerSubset i₀ (interior_subset (hWE hy.2)))
    refine ⟨A, r, tlo, SA, SB, a, b, La, Lb, hwp, hEb, ⟨hysrc, ?_⟩, htlo⟩
    change |(A (ec y)).1| < r / 2 ∧ |(A (ec y)).2.1| < r / 2 ∧ |(A (ec y)).2.2| < r / 2
    rw [hA0]
    simp only [Prod.fst_zero, Prod.snd_zero, abs_zero]
    exact ⟨half_pos hr, half_pos hr, half_pos hr⟩
  choose A r tlo SA SB a b La Lb hwp hEb hmem htlo using key'
  let Wy : ↥(doublePointSet g S ∩ closure W) → Set M := fun y => ec.source ∩
    (fun z => A y (ec z)) ⁻¹' {w | |w.1| < r y / 2 ∧ |w.2.1| < r y / 2 ∧ |w.2.2| < r y / 2}
  have hWo : ∀ y, IsOpen (Wy y) := by
    intro y
    have hc : ContinuousOn (fun z => A y (ec z)) ec.source :=
      (A y).toAffineMap.continuous_of_finiteDimensional.comp_continuousOn ec.continuousOn
    exact hc.isOpen_inter_preimage ec.open_source
      ((isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const)))
  have hWin : ∀ y, ∀ z ∈ doublePointSet g S ∩ Wy y,
      z ∈ innerChartBlock ec (A y) (r y) (tlo y) := by
    intro y z ⟨hzd, hzs, hz1, hz2, hz3⟩
    refine ⟨hzs, ?_⟩
    change |(A y (ec z)).1| ≤ r y / 2 ∧ |(A y (ec z)).2.1| ≤ r y / 2 ∧
      tlo y / 2 ≤ (A y (ec z)).2.2 ∧ (A y (ec z)).2.2 ≤ r y / 2
    rw [abs_lt] at hz3
    refine ⟨hz1.le, hz2.le, ?_, hz3.2.le⟩
    rcases htlo y with ht | ⟨ht, hAℓ⟩
    · rw [ht]
      linarith [hz3.1]
    · rw [ht, zero_div, hAℓ]
      obtain ⟨x, hx, -, -, -, hgx, -⟩ := hzd
      have hzC : z ∈ C := hgx ▸ hgC hx
      exact (hsys.chartC i₀ z hzs).mp hzC
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover Wy hWo fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hmem _⟩
  let p : Fin t.card → ↥(doublePointSet g S ∩ closure W) := fun i => (t.equivFin.symm i : ↥t)
  refine ⟨1, one_pos, one_pos, (⋃ y ∈ t, Wy y) ∪ (doublePointSet g S)ᶜ, t.card, fun _ => i₀,
    fun i => A (p i), fun i => r (p i), fun i => tlo (p i), fun i => SA (p i), fun i => SB (p i),
    fun i => a (p i), fun i => b (p i), fun i => La (p i), fun i => Lb (p i),
    (isOpen_biUnion fun y _ => hWo y).union hDPc.isClosed.isOpen_compl, ?_, ?_,
    fun i => hEb (p i), fun i => hwp (p i)⟩
  · intro z hz
    by_cases hzd : z ∈ doublePointSet g S
    · exact Or.inl (ht ⟨hzd, hz⟩)
    · exact Or.inr hzd
  · rintro z ⟨hzd, hzN | hzc⟩
    · obtain ⟨y, hyt, hzy⟩ := mem_iUnion₂.mp hzN
      refine mem_iUnion.mpr ⟨t.equivFin ⟨y, hyt⟩, ?_⟩
      have hp : p (t.equivFin ⟨y, hyt⟩) = y := by
        change ((t.equivFin.symm (t.equivFin ⟨y, hyt⟩) : ↥t) :
          ↥(doublePointSet g S ∩ closure W)) = y
        rw [Equiv.symm_apply_apply]
      change z ∈ innerChartBlock ec (A (p (t.equivFin ⟨y, hyt⟩)))
        (r (p (t.equivFin ⟨y, hyt⟩))) (tlo (p (t.equivFin ⟨y, hyt⟩)))
      rw [hp]
      exact hWin y z ⟨hzd, hzy⟩
    · exact absurd hzd hzc

end MetricAmbient

end DifferentialGeometry.Topology.PiecewiseLinear

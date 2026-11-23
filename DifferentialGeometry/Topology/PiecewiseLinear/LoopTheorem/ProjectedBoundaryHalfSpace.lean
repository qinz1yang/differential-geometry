/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Connected.Basic
public import DifferentialGeometry.Topology.PiecewiseLinear.Groupoid
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexChart
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.LocalAtTarget
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarManifold
public import DifferentialGeometry.Topology.PiecewiseLinear.CombinatorialPiece
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SingularCell
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralManifoldTopology
public import Mathlib.Topology.Order.Compact

@[expose] public section

section HalfSpaceChart

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem subset_interior_or_compl_of_avoids_frontier
    {X : Type*} [TopologicalSpace X] {C P : Set X} (hC : IsClosed C)
    (hP : IsPreconnected P) (havoid : ∀ x ∈ P, x ∉ frontier C) :
    P ⊆ interior C ∨ P ⊆ Cᶜ := by
  by_cases hsub : P ⊆ interior C
  · exact Or.inl hsub
  right
  obtain ⟨a, ha, hai⟩ := not_subset.mp hsub
  have hac : a ∈ Cᶜ := fun hac => havoid a ha ⟨subset_closure hac, hai⟩
  have hcover : P ⊆ interior C ∪ Cᶜ := by
    intro z hz
    by_cases hzc : z ∈ C
    · left
      by_contra hzi
      exact havoid z hz ⟨subset_closure hzc, hzi⟩
    · exact Or.inr hzc
  intro b hb hbc
  have hbi : b ∈ interior C := by
    by_contra hbi
    exact havoid b hb ⟨subset_closure hbc, hbi⟩
  obtain ⟨z, -, hzi, hzc⟩ := hP (interior C) Cᶜ isOpen_interior hC.isOpen_compl
    hcover ⟨b, hb, hbi⟩ ⟨a, ha, hac⟩
  exact hzc (interior_subset hzi)

theorem exists_halfSpace_chart_of_frontier_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {C : Set X} (hC : closure (interior C) = C) {y : X} (hy : y ∈ frontier C)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (he : e ∈ (plGroupoid 3).maximalAtlas X) (hye : y ∈ e.source)
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hBd : ∀ z ∈ e.source, z ∈ frontier C ↔ ℓ (e z) = 0) :
    ∃ (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
      (a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
      e' ∈ (plGroupoid 3).maximalAtlas X ∧ a ≠ 0 ∧ y ∈ e'.source ∧
      (∀ z ∈ e'.source, z ∈ C ↔ 0 ≤ a (e' z)) ∧
      ∀ z ∈ e'.source, z ∈ frontier C ↔ a (e' z) = 0 := by
  have hclosed : IsClosed C := hC ▸ isClosed_closure
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e y) (e.map_source hye)
  let O := e.source ∩ e ⁻¹' Metric.ball (e y) r
  have hO : IsOpen O := e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hyO : y ∈ O := ⟨hye, Metric.mem_ball_self hr⟩
  let P := e.symm '' (Metric.ball (e y) r ∩ {z | 0 < ℓ z})
  let N := e.symm '' (Metric.ball (e y) r ∩ {z | ℓ z < 0})
  have hP : IsPreconnected P :=
    ((convex_ball (e y) r).inter (convex_halfSpace_gt ℓ.isLinear 0)).isPreconnected.image e.symm
      (e.continuousOn_symm.mono (fun _ hz => hball hz.1))
  have hN : IsPreconnected N :=
    ((convex_ball (e y) r).inter (convex_halfSpace_lt ℓ.isLinear 0)).isPreconnected.image e.symm
      (e.continuousOn_symm.mono (fun _ hz => hball hz.1))
  have hPavoid : ∀ z ∈ P, z ∉ frontier C := by
    rintro z ⟨w, ⟨hw, hpos⟩, rfl⟩ hz
    have h := (hBd (e.symm w) (e.map_target (hball hw))).mp hz
    rw [e.right_inv (hball hw)] at h
    exact hpos.ne' h
  have hNavoid : ∀ z ∈ N, z ∉ frontier C := by
    rintro z ⟨w, ⟨hw, hneg⟩, rfl⟩ hz
    have h := (hBd (e.symm w) (e.map_target (hball hw))).mp hz
    rw [e.right_inv (hball hw)] at h
    exact hneg.ne h
  have hpos (z : X) (hz : z ∈ O) (hl : 0 < ℓ (e z)) : z ∈ P :=
    ⟨e z, ⟨hz.2, hl⟩, e.left_inv hz.1⟩
  have hneg (z : X) (hz : z ∈ O) (hl : ℓ (e z) < 0) : z ∈ N :=
    ⟨e z, ⟨hz.2, hl⟩, e.left_inv hz.1⟩
  have hcover (z : X) (hz : z ∈ O) (hzB : z ∉ frontier C) : z ∈ P ∨ z ∈ N := by
    have hne : ℓ (e z) ≠ 0 := fun h => hzB ((hBd z hz.1).mpr h)
    rcases lt_or_gt_of_ne hne with hn | hp
    · exact Or.inr (hneg z hz hn)
    · exact Or.inl (hpos z hz hp)
  have hyint : y ∈ closure (interior C) := hC.symm ▸ hclosed.frontier_subset hy
  have hyout : y ∈ closure Cᶜ := by
    rw [frontier_eq_closure_inter_closure] at hy
    exact hy.2
  obtain ⟨u, huO, hui⟩ := (mem_closure_iff_nhds.mp hyint) O (hO.mem_nhds hyO)
  obtain ⟨v, hvO, hvc⟩ := (mem_closure_iff_nhds.mp hyout) O (hO.mem_nhds hyO)
  have huPN := hcover u huO (fun huB => huB.2 hui)
  have hvPN := hcover v hvO (fun hvB => hvc (hclosed.frontier_subset hvB))
  have hfinish (a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) (ha : a ≠ 0)
      (haBd : ∀ z ∈ e.source, z ∈ frontier C ↔ a (e z) = 0)
      (haPos : ∀ z ∈ O, 0 < a (e z) → z ∈ interior C)
      (haNeg : ∀ z ∈ O, a (e z) < 0 → z ∉ C) :
      ∃ (e' : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
        (a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        e' ∈ (plGroupoid 3).maximalAtlas X ∧ a ≠ 0 ∧ y ∈ e'.source ∧
        (∀ z ∈ e'.source, z ∈ C ↔ 0 ≤ a (e' z)) ∧
        ∀ z ∈ e'.source, z ∈ frontier C ↔ a (e' z) = 0 := by
    let e' := e.restr O
    have hsrc : e'.source ⊆ O := fun _ hz => interior_subset hz.2
    refine ⟨e', a, restr_mem_maximalAtlas (G := plGroupoid 3) he hO, ha,
      ⟨hye, hO.interior_eq.symm ▸ hyO⟩, ?_, fun z hz => haBd z hz.1⟩
    intro z hz
    change z ∈ C ↔ 0 ≤ a (e z)
    rcases lt_trichotomy (a (e z)) 0 with hn | heq | hp
    · exact ⟨fun hzC => (haNeg z (hsrc hz) hn hzC).elim, fun hge => (not_lt_of_ge hge hn).elim⟩
    · exact iff_of_true (hclosed.frontier_subset ((haBd z hz.1).mpr heq)) heq.ge
    · exact iff_of_true (interior_subset (haPos z (hsrc hz) hp)) hp.le
  rcases subset_interior_or_compl_of_avoids_frontier hclosed hP hPavoid with hPi | hPc <;>
    rcases subset_interior_or_compl_of_avoids_frontier hclosed hN hNavoid with hNi | hNc
  · exact (hvc (interior_subset (hvPN.elim (fun h => hPi h) (fun h => hNi h)))).elim
  · exact hfinish ℓ hℓ hBd (fun z hz hl => hPi (hpos z hz hl))
      (fun z hz hl => hNc (hneg z hz hl))
  · apply hfinish (-ℓ) (neg_ne_zero.mpr hℓ)
    · intro z hz
      simpa only [LinearMap.neg_apply, neg_eq_zero] using hBd z hz
    · intro z hz hl
      have hn : ℓ (e z) < 0 := by simpa only [LinearMap.neg_apply, neg_pos] using hl
      exact hNi (hneg z hz hn)
    · intro z hz hl
      have hp : 0 < ℓ (e z) := by simpa only [LinearMap.neg_apply, neg_lt_zero] using hl
      exact hPc (hpos z hz hp)
  · exact (huPN.elim (fun h => hPc h) (fun h => hNc h) (interior_subset hui)).elim

end DifferentialGeometry.Topology.PiecewiseLinear

end HalfSpaceChart

section BoundaryChart

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem mem_maximalAtlas_of_piece_parametrization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {W : Set X} (B : PLPieceIn E 3 X W)
    (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
    (φ : EuclideanSpace ℝ (Fin 3) → E) (hφ : IsPiecewiseAffineOn φ e.target)
    (hmaps : MapsTo φ e.target B.complex.space)
    (heq : ∀ z ∈ e.target, e.symm z = B.map (φ z)) :
    e ∈ (plGroupoid 3).maximalAtlas X := by
  intro e' he'
  have hdom : e.target ∩ φ ⁻¹' (B.complex.space ∩ B.map ⁻¹' e'.source) =
      (e.symm.trans e').source := by
    ext z
    change (z ∈ e.target ∧ φ z ∈ B.complex.space ∧ B.map (φ z) ∈ e'.source) ↔
      z ∈ e.target ∧ e.symm z ∈ e'.source
    constructor
    · rintro ⟨hz, -, hs⟩
      exact ⟨hz, (heq z hz).symm ▸ hs⟩
    · rintro ⟨hz, hs⟩
      exact ⟨hz, hmaps hz, heq z hz ▸ hs⟩
  have htrans : e.symm.trans e' ∈ plGroupoid 3 := by
    apply mem_plGroupoid_of_isPiecewiseAffineOn
    have h := (B.isPiecewiseAffineOn_chart e' he').comp hφ
    rw [hdom] at h
    refine h.congr fun z hz => ?_
    change e' (e.symm z) = e' (B.map (φ z))
    rw [heq z hz.1]
  exact ⟨htrans, (plGroupoid 3).symm htrans⟩

private theorem exists_boundary_chart_of_product_chart
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {S W : Set X} (T : PLPiece 3 X S)
    (B : PLPieceIn ((EuclideanSpace ℝ (Fin T.ambientDim)) × ℝ) 3 X W)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB : B.complex.space = T.piece.complex.space ×ˢ Icc (-1 : ℝ) 1)
    (hopen : IsOpenEmbedding
      (fun z : T.piece.complex.space × Ioo (-ε) ε => B.map (z.1, z.2)))
    (hcenter : ∀ x : T.piece.complex.space, B.map (x, 0) = T.piece.map x)
    (hzero : ∀ (x : T.piece.complex.space) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      (B.map (x, t) ∈ S ↔ t = 0))
    (x : T.piece.complex.space)
    (a : OpenPartialHomeomorph T.piece.complex.space (EuclideanSpace ℝ (Fin 2)))
    (hxa : x ∈ a.source)
    (hpa : IsPiecewiseAffineOn
      (fun z : EuclideanSpace ℝ (Fin 2) => (a.symm z : EuclideanSpace ℝ (Fin T.ambientDim)))
      a.target)
    (L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    {y : X} (hx : T.piece.map x = y) :
    ∃ (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
      e ∈ (plGroupoid 3).maximalAtlas X ∧ ℓ ≠ 0 ∧ y ∈ e.source ∧
      ∀ z ∈ e.source, z ∈ S ↔ ℓ (e z) = 0 := by
  classical
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {z | (L.symm z).1 ∈ a.target ∧ (L.symm z).2 ∈ Ioo (-ε) ε}
  have hU : IsOpen U :=
    (a.open_target.prod isOpen_Ioo).preimage L.toContinuousLinearEquiv.symm.continuous
  let φ : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin T.ambientDim)) × ℝ :=
    fun z => (a.symm (L.symm z).1, (L.symm z).2)
  let f : EuclideanSpace ℝ (Fin 3) → X := B.map ∘ φ
  have hLU (z : a.target × Ioo (-ε) ε) : L (z.1, z.2) ∈ U := by
    change (L.symm (L ((z.1 : EuclideanSpace ℝ (Fin 2)), (z.2 : ℝ)))).1 ∈ a.target ∧
      (L.symm (L ((z.1 : EuclideanSpace ℝ (Fin 2)), (z.2 : ℝ)))).2 ∈ Ioo (-ε) ε
    rw [L.symm_apply_apply]
    exact ⟨z.1.property, z.2.property⟩
  let j : U ≃ₜ a.target × Ioo (-ε) ε :=
    { toFun := fun z => (⟨(L.symm z).1, z.property.1⟩, ⟨(L.symm z).2, z.property.2⟩)
      invFun := fun z => ⟨L (z.1, z.2), hLU z⟩
      left_inv := fun z => Subtype.ext (L.apply_symm_apply z)
      right_inv := fun z => by
        apply Prod.ext <;> apply Subtype.ext
        · exact congrArg Prod.fst (L.symm_apply_apply ((z.1 : EuclideanSpace ℝ (Fin 2)), (z.2 : ℝ)))
        · exact congrArg Prod.snd (L.symm_apply_apply ((z.1 : EuclideanSpace ℝ (Fin 2)), (z.2 : ℝ)))
      continuous_toFun := by
        apply Continuous.prodMk
        · exact
            (L.toContinuousLinearEquiv.symm.continuous.comp continuous_subtype_val).fst.subtype_mk _
        · exact
            (L.toContinuousLinearEquiv.symm.continuous.comp continuous_subtype_val).snd.subtype_mk _
      continuous_invFun :=
        (L.toContinuousLinearEquiv.continuous.comp
          (continuous_fst.subtype_val.prodMk continuous_snd.subtype_val)).subtype_mk hLU }
  have hf : IsOpenEmbedding (U.domRestrict f) := by
    have h := hopen.comp
      ((a.symm.isOpenEmbedding_restrict.prodMap IsOpenEmbedding.id).comp j.isOpenEmbedding)
    exact h
  let z₀ : EuclideanSpace ℝ (Fin 3) := L (a x, 0)
  have hz₀ : z₀ ∈ U := by
    change (L.symm (L (a x, 0))).1 ∈ a.target ∧
      (L.symm (L (a x, 0))).2 ∈ Ioo (-ε) ε
    rw [L.symm_apply_apply]
    exact ⟨a.map_source hxa, neg_lt_zero.mpr hε, hε⟩
  have hfy : f z₀ = y := by
    change B.map ((a.symm (L.symm (L (a x, 0))).1 : EuclideanSpace ℝ (Fin T.ambientDim)),
      (L.symm (L (a x, 0))).2) = y
    rw [L.symm_apply_apply, a.left_inv hxa]
    exact (hcenter x).trans hx
  let _ : Nonempty U := ⟨⟨z₀, hz₀⟩⟩
  let q : OpenPartialHomeomorph U X :=
    hf.toOpenPartialHomeomorph (U.domRestrict f)
  let r : OpenPartialHomeomorph U (EuclideanSpace ℝ (Fin 3)) :=
    hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    ((↑) : U → EuclideanSpace ℝ (Fin 3))
  let e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)) := q.symm.trans r
  have htarget : e.target ⊆ U := by
    intro z hz
    have hz' : z ∈ ((↑) : U → EuclideanSpace ℝ (Fin 3)) '' univ := hz.1
    rwa [image_univ, Subtype.range_coe] at hz'
  have heq (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ e.target) : e.symm z = f z := by
    change f (r.symm z) = f z
    exact congrArg f (r.right_inv hz.1)
  have hφ : IsPiecewiseAffineOn φ U := by
    have h := (hpa.prodMap (isPiecewiseAffineOn_id (u := Ioo (-ε) ε) isOpen_Ioo)).comp
      (isPiecewiseAffineOn_of_affine L.symm.toLinearMap.toAffineMap isOpen_univ)
    have hdom : (univ : Set (EuclideanSpace ℝ (Fin 3))) ∩
        L.symm ⁻¹' (a.target ×ˢ Ioo (-ε) ε) = U := by rw [univ_inter]; rfl
    change IsPiecewiseAffineOn φ
      (univ ∩ L.symm ⁻¹' (a.target ×ˢ Ioo (-ε) ε)) at h
    rw [hdom] at h
    exact h
  have hmaps : MapsTo φ e.target B.complex.space := by
    intro z hz
    rw [hB]
    exact ⟨(a.symm (L.symm z).1).property,
      (neg_le_neg hε1).trans (htarget hz).2.1.le, (htarget hz).2.2.le.trans hε1⟩
  let ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp L.symm.toLinearMap
  have hℓ : ℓ ≠ 0 := by
    intro h
    have hv := congrArg (fun l : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => l (L (0, 1))) h
    change (L.symm (L (0, 1))).2 = 0 at hv
    rw [L.symm_apply_apply] at hv
    exact one_ne_zero hv
  refine ⟨e, ℓ, mem_maximalAtlas_of_piece_parametrization B e φ
    (hφ.mono e.open_target htarget) hmaps heq, hℓ, ?_, ?_⟩
  · exact ⟨⟨⟨z₀, hz₀⟩, mem_univ _, hfy⟩, mem_univ _⟩
  · intro z hz
    let w : U := q.symm z
    have hw : f w = z := q.right_inv hz.1
    change z ∈ S ↔ (L.symm (w : EuclideanSpace ℝ (Fin 3))).2 = 0
    rw [← hw]
    exact hzero (a.symm (L.symm w).1) (L.symm w).2
      ⟨(neg_le_neg hε1).trans w.property.2.1.le, w.property.2.2.le.trans hε1⟩

theorem exists_boundary_chart_of_open_product_piece
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    {S W : Set X} (T : PLPiece 3 X S)
    (B : PLPieceIn ((EuclideanSpace ℝ (Fin T.ambientDim)) × ℝ) 3 X W)
    (hT : IsCombinatorialManifold 2 T.piece.complex) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hB : B.complex.space = T.piece.complex.space ×ˢ Icc (-1 : ℝ) 1)
    (hopen : IsOpenEmbedding
      (fun z : T.piece.complex.space × Ioo (-ε) ε => B.map (z.1, z.2)))
    (hcenter : ∀ x : T.piece.complex.space, B.map (x, 0) = T.piece.map x)
    (hzero : ∀ (x : T.piece.complex.space) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
      (B.map (x, t) ∈ S ↔ t = 0)) {y : X} (hy : y ∈ S) :
    ∃ (e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 3)))
      (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
      e ∈ (plGroupoid 3).maximalAtlas X ∧ ℓ ≠ 0 ∧ y ∈ e.source ∧
      ∀ z ∈ e.source, z ∈ S ↔ ℓ (e z) = 0 := by
  classical
  let _ : Finite T.piece.complex.faces := T.piece.finite_faces.to_subtype
  obtain ⟨u, hu, huy⟩ := T.piece.bijOn.surjOn hy
  let x : T.piece.complex.space := ⟨u, hu⟩
  let p : EuclideanSpace ℝ (Fin T.ambientDim) := vertexOf T.piece.complex x
  have hp : {p} ∈ T.piece.complex.faces := vertexOf_mem T.piece.complex x
  let a : OpenPartialHomeomorph T.piece.complex.space (EuclideanSpace ℝ (Fin 2)) :=
    vertexChart T.piece.complex hp (hT.isPLSphere_link hp)
  have ha : a = vertexChart T.piece.complex hp (hT.isPLSphere_link hp) := rfl
  have hxa : x ∈ a.source := by
    rw [ha, vertexChart_source]
    exact mem_openStar_vertexOf T.piece.complex x
  have hpa : IsPiecewiseAffineOn
      (fun z : EuclideanSpace ℝ (Fin 2) => (a.symm z : EuclideanSpace ℝ (Fin T.ambientDim)))
      a.target := by
    rw [ha]
    exact isPiecewiseAffineOn_vertexChart_symm T.piece.complex hp (hT.isPLSphere_link hp)
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  exact exists_boundary_chart_of_product_chart T B hε hε1 hB hopen hcenter hzero
    x a hxa hpa L huy

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryChart

section ProjectedBoundaryCollar

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_bicollar_glued₂_space_in_double
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (p : K.space) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    IsPolyhedralManifoldWithBoundary (n := 3) 3 C ∧
    IsPolyhedralManifold (n := 3) 2 (frontier C) ∧
    Topology.IsTwoSided (frontier C) ∧
    ∀ U : Set (double 3 K).space, U ∈ 𝓝ˢ (frontier C) →
      ∃ (T : PLPiece 3 (double 3 K).space (frontier C)) (W : Set (double 3 K).space)
        (B : PLPieceIn ((EuclideanSpace ℝ (Fin T.ambientDim)) × ℝ) 3 (double 3 K).space W)
        (ρ : (frontier C) × Icc (-1 : ℝ) 1 ≃ₜ W),
        W ⊆ U ∧ W ∈ 𝓝ˢ (frontier C) ∧
        B.complex.space = T.piece.complex.space ×ˢ Icc (-1 : ℝ) 1 ∧
        (∀ (x : T.piece.complex.space) (t : Icc (-1 : ℝ) 1),
          (ρ (⟨T.piece.map x, T.piece.bijOn.mapsTo x.property⟩, t) : (double 3 K).space) =
            B.map (x, t)) ∧
        ∀ x : frontier C, (ρ (x, ⟨0, by norm_num⟩) : (double 3 K).space) = x := by
  classical
  let L := double 3 K
  have hL : IsCombinatorialManifold 3 L :=
    isCombinatorialManifold_double_succ_succ K hK
  let _ := combinatorialChartedSpace L hL
  let _ := combinatorialChartedSpace_hasGroupoid L hL
  let R := boundaryRelSubdivision 3 K
  let A := glued₂ K (PiecewiseLinear.boundaryComplex 3 K) id
  let _ : Finite R.faces := (boundaryRelSubdivision_faces_finite 3 K).to_subtype
  let _ : Finite L.faces := (gluedComplex_faces_finite R K
    (isGlueIso_id (PiecewiseLinear.boundaryComplex 3 K)) (boundaryComplex_faces_subset 3 K)
      (boundaryComplex_full_boundaryRelSubdivision 3 K)).to_subtype
  let _ : Finite A.faces :=
    (glued₂_faces_finite K (PiecewiseLinear.boundaryComplex 3 K) id).to_subtype
  let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
  let C := ((↑) : L.space → E × E × ℝ) ⁻¹' (ι '' K.space)
  have hι : IsPLHomeomorphOn ι K.space A.space :=
    isPLHomeomorphOn_embedComplex K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
      (glueSnd E E) (fun _ _ _ _ => rfl)
  have hA : IsCombinatorialManifoldWithBoundary 3 A := hK.of_isPLHomeomorphOn hι
  let _ : DecidableEq (E × E × ℝ) := Classical.decEq _
  have hAL : A.faces ⊆ L.faces := fun _ hs => Or.inr hs
  have hAK : A.space ⊆ L.space := space_mono_of_faces_subset hAL
  let q : L.space := ⟨ι p, hAK (hι.bijOn.mapsTo p.property)⟩
  let P := combinatorialPLPieceIn L hL q
  have hPval (x : E × E × ℝ) (hx : x ∈ L.space) : (P.map x : E × E × ℝ) = x := by
    simp only [P, combinatorialPLPieceIn, dite_eq_left hx]
  have himage : P.map '' A.space = C := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      change (P.map z : E × E × ℝ) ∈ ι '' K.space
      rw [hPval z (hAK hz), hι.image_eq]
      exact hz
    · intro hx
      have hxA : (x : E × E × ℝ) ∈ A.space := hι.image_eq.subset hx
      exact ⟨x, hxA, Subtype.ext (hPval x x.property)⟩
  let PA := P.restrict A hAL
  have hC : IsPolyhedralManifoldWithBoundary (n := 3) 3 C := by
    rw [← himage]
    exact isPolyhedralManifoldWithBoundary_of_pieceIn PA hA
  have hBd : IsPolyhedralManifold (n := 3) 2 (frontier C) := by
    have hfront : frontier C = P.map '' (PiecewiseLinear.boundaryComplex 3 A).space := by
      rw [← himage]
      exact PA.frontier_eq_image_boundaryComplex hA
    rw [hfront]
    let PB := P.restrict (PiecewiseLinear.boundaryComplex 3 A)
      ((boundaryComplex_faces_subset 3 A).trans hAL)
    apply isPolyhedralManifold_of_pieceIn PB
    simpa only [PB, PLPieceIn.restrict_complex] using isCombinatorialManifold_boundaryComplex A hA
  have htwo : Topology.IsTwoSided (frontier C) := hC.isTwoSided_frontier
  exact ⟨hC, hBd, htwo, fun U hU => hBd.exists_bicollar htwo hU⟩

namespace NormalSystem

open Classical in
theorem exists_boundary_bicollar_in_double (S : NormalSystem E) :
    let K := S.manifoldComplex
    letI : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K S.isManifold)
    let ι := simplicialMap K (glueEmbed₂ (PiecewiseLinear.boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    IsPolyhedralManifoldWithBoundary (n := 3) 3 C ∧
    IsPolyhedralManifold (n := 3) 2 (frontier C) ∧
    Topology.IsTwoSided (frontier C) ∧
    ∀ U : Set (double 3 K).space, U ∈ 𝓝ˢ (frontier C) →
      ∃ (T : PLPiece 3 (double 3 K).space (frontier C)) (W : Set (double 3 K).space)
        (B : PLPieceIn ((EuclideanSpace ℝ (Fin T.ambientDim)) × ℝ) 3 (double 3 K).space W)
        (ρ : (frontier C) × Icc (-1 : ℝ) 1 ≃ₜ W),
        W ⊆ U ∧ W ∈ 𝓝ˢ (frontier C) ∧
        B.complex.space = T.piece.complex.space ×ˢ Icc (-1 : ℝ) 1 ∧
        (∀ (x : T.piece.complex.space) (t : Icc (-1 : ℝ) 1),
          (ρ (⟨T.piece.map x, T.piece.bijOn.mapsTo x.property⟩, t) : (double 3 K).space) =
            B.map (x, t)) ∧
        ∀ x : frontier C, (ρ (x, ⟨0, by norm_num⟩) : (double 3 K).space) = x := by
  classical
  intro K
  let _ : Finite K.faces := S.manifoldComplex_faces_finite.to_subtype
  apply exists_bicollar_glued₂_space_in_double K S.isManifold
  exact ⟨S.basepoint, boundaryComplex_space_subset 3 K
    (derivedNeighborhood_space_subset S.boundaryComplex S.loopComplex S.basepoint.property)⟩

end NormalSystem

end DifferentialGeometry.Topology.PiecewiseLinear

end ProjectedBoundaryCollar

section ProjectedBoundaryOpenCollar

open Set Filter Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_open_bicollar_restriction {X : Type*} [TopologicalSpace X]
    {S W : Set X} (hS : IsCompact S) (ρ : S × Icc (-1 : ℝ) 1 ≃ₜ W)
    (hW : W ∈ 𝓝ˢ S)
    (hzero : ∀ x : S, (ρ (x, ⟨0, by norm_num⟩) : X) = x) :
    ∃ (ε : ℝ) (_ : 0 < ε) (hε1 : ε ≤ 1),
      IsOpenEmbedding (fun p : S × Ioo (-ε) ε =>
        (ρ (p.1, ⟨p.2, (neg_le_neg hε1).trans p.2.property.1.le,
          p.2.property.2.le.trans hε1⟩) : X)) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let f : S × Icc (-1 : ℝ) 1 → X := fun p => ρ p
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp ρ.isEmbedding
  have hrange : range f = W := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact (ρ p).property
    · intro hx
      obtain ⟨p, hp⟩ := ρ.surjective ⟨x, hx⟩
      exact ⟨p, congrArg Subtype.val hp⟩
  let t₀ : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  let G := f ⁻¹' interior W
  have hG : G ∈ (𝓝ˢ (univ : Set S)) ×ˢ 𝓝 t₀ := by
    apply isCompact_univ.mem_nhdsSet_prod_of_forall
    intro s _
    rw [← nhds_prod_eq]
    apply (isOpen_interior.preimage hf.continuous).mem_nhds
    change f (s, t₀) ∈ interior W
    rw [show f (s, t₀) = (s : X) from hzero s]
    exact subset_interior_iff_mem_nhdsSet.mpr hW s.property
  obtain ⟨A, hA, V, hV, hAV⟩ := mem_prod_iff.mp hG
  have hV' : V ∈ comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) (𝓝 0) := by
    rw [show 𝓝 t₀ = comap (Subtype.val : Icc (-1 : ℝ) 1 → ℝ) (𝓝 0) from
      nhds_subtype_eq_comap] at hV
    exact hV
  obtain ⟨B, hB, hBV⟩ := mem_comap.mp hV'
  obtain ⟨δ, hδ, hδB⟩ := Metric.mem_nhds_iff.mp hB
  let ε := min 1 δ
  have hε : 0 < ε := lt_min zero_lt_one hδ
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  have hinterval : Ioo (-ε) ε ⊆ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨(neg_le_neg hε1).trans ht.1.le, ht.2.le.trans hε1⟩
  let j : Ioo (-ε) ε → Icc (-1 : ℝ) 1 := Set.inclusion hinterval
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.inclusion hinterval (isOpen_Ioo.preimage continuous_subtype_val)
  let k : S × Ioo (-ε) ε → S × Icc (-1 : ℝ) 1 := Prod.map id j
  have hk : IsOpenEmbedding k := IsOpenEmbedding.id.prodMap hj
  have hkin (p : S × Ioo (-ε) ε) : f (k p) ∈ interior W := by
    apply hAV
    refine ⟨subset_of_mem_nhdsSet hA (mem_univ _), hBV (hδB ?_)⟩
    change dist (p.2 : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨(neg_le_neg hεδ).trans_lt p.2.property.1, p.2.property.2.trans_le hεδ⟩
  have hopen : IsOpen (range (f ∘ k)) := by
    obtain ⟨O, hO, hOr⟩ := hf.isInducing.image_eq_isOpen_inter_range hk.isOpen_range
    have hsub : O ∩ range f ⊆ interior W := by
      rw [← hOr]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact hkin p
    have heq : O ∩ range f = O ∩ interior W := by
      rw [hrange] at hsub ⊢
      exact Subset.antisymm (fun _ hx => ⟨hx.1, hsub hx⟩)
        (inter_subset_inter_right _ interior_subset)
    rw [range_comp, hOr, heq]
    exact hO.inter isOpen_interior
  exact ⟨ε, hε, hε1, ⟨hf.comp hk.isEmbedding, hopen⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_open_bicollar_glued₂_space_in_double
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (p : K.space) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∀ U : Set (double 3 K).space, U ∈ 𝓝ˢ (frontier C) →
      ∃ (T : PLPiece 3 (double 3 K).space (frontier C)) (W : Set (double 3 K).space)
        (B : PLPieceIn ((EuclideanSpace ℝ (Fin T.ambientDim)) × ℝ) 3 (double 3 K).space W)
        (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧ W ⊆ U ∧
        IsCombinatorialManifold 2 T.piece.complex ∧
        B.complex.space = T.piece.complex.space ×ˢ Icc (-1 : ℝ) 1 ∧
        IsOpenEmbedding (fun z : T.piece.complex.space × Ioo (-ε) ε => B.map (z.1, z.2)) ∧
        (∀ x : T.piece.complex.space, B.map (x, 0) = T.piece.map x) ∧
        ∀ (x : T.piece.complex.space) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 →
          (B.map (x, t) ∈ frontier C ↔ t = 0) := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  change ∀ U : Set (double 3 K).space, U ∈ 𝓝ˢ (frontier C) → _
  intro U hU
  obtain ⟨-, hBd, -, hcollar⟩ := exists_bicollar_glued₂_space_in_double K hK p
  obtain ⟨T, W, B, ρ, hWU, hW, hB, hρ, hcenter⟩ := hcollar U hU
  obtain ⟨ε, hε, hε1, hopen⟩ := exists_open_bicollar_restriction hBd.isCompact ρ hW hcenter
  let σ : (frontier C) × Ioo (-ε) ε → (double 3 K).space := fun z =>
    ρ (z.1, ⟨z.2, (neg_le_neg hε1).trans z.2.property.1.le,
      z.2.property.2.le.trans hε1⟩)
  have hσ : IsOpenEmbedding σ := hopen
  let d := T.piece.homeomorph.prodCongr (Homeomorph.refl (Ioo (-ε) ε))
  have hfun : σ ∘ d = (fun z : T.piece.complex.space × Ioo (-ε) ε => B.map (z.1, z.2)) := by
    funext z
    exact hρ z.1 ⟨z.2, (neg_le_neg hε1).trans z.2.property.1.le,
      z.2.property.2.le.trans hε1⟩
  have hBcenter (x : T.piece.complex.space) : B.map (x, 0) = T.piece.map x :=
    (hρ x ⟨0, by norm_num⟩).symm.trans (hcenter ⟨T.piece.map x, T.piece.bijOn.mapsTo x.property⟩)
  refine ⟨T, W, B, ε, hε, hε1, hWU,
    hBd.isCombinatorialManifold_of_piece T, hB, ?_, hBcenter, ?_⟩
  · have h := hσ.comp d.isOpenEmbedding
    rwa [hfun] at h
  · intro x t ht
    constructor
    · intro hx
      obtain ⟨u, hu, heq⟩ := T.piece.bijOn.surjOn hx
      have hxt : ((x : EuclideanSpace ℝ (Fin T.ambientDim)), t) ∈ B.complex.space := by
        rw [hB]
        exact ⟨x.property, ht⟩
      have hu0 : (u, (0 : ℝ)) ∈ B.complex.space := by
        rw [hB]
        exact ⟨hu, by norm_num⟩
      have h := B.bijOn.injOn hxt hu0 (heq.symm.trans (hBcenter ⟨u, hu⟩).symm)
      exact congrArg Prod.snd h
    · rintro rfl
      rw [hBcenter]
      exact T.piece.bijOn.mapsTo x.property

end DifferentialGeometry.Topology.PiecewiseLinear

end ProjectedBoundaryOpenCollar

section ProjectedBoundaryChart

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_boundary_chart_glued₂_space_in_double
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (p : K.space) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∀ y ∈ frontier C,
      ∃ (e : OpenPartialHomeomorph (double 3 K).space (EuclideanSpace ℝ (Fin 3)))
        (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        e ∈ (plGroupoid 3).maximalAtlas (double 3 K).space ∧ ℓ ≠ 0 ∧ y ∈ e.source ∧
        ∀ z ∈ e.source, z ∈ frontier C ↔ ℓ (e z) = 0 := by
  classical
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (double 3 K).space :=
    combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι : E → E × E × ℝ := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C : Set (double 3 K).space :=
    ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  change ∀ y ∈ frontier C, _
  intro y hy
  obtain ⟨T, W, B, ε, hε, hε1, -, hT, hB, hopen, hcenter, hzero⟩ :=
    exists_open_bicollar_glued₂_space_in_double K hK p univ Filter.univ_mem
  exact exists_boundary_chart_of_open_product_piece (S := frontier C) (W := W)
    T B hT hε hε1 hB hopen hcenter hzero hy

end DifferentialGeometry.Topology.PiecewiseLinear

end ProjectedBoundaryChart

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_halfSpace_chart_glued₂_space_in_double
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (p : K.space) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    ∀ y ∈ frontier C,
      ∃ (e : OpenPartialHomeomorph (double 3 K).space (EuclideanSpace ℝ (Fin 3)))
        (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
        e ∈ (plGroupoid 3).maximalAtlas (double 3 K).space ∧ ℓ ≠ 0 ∧ y ∈ e.source ∧
        (∀ z ∈ e.source, z ∈ C ↔ 0 ≤ ℓ (e z)) ∧
        ∀ z ∈ e.source, z ∈ frontier C ↔ ℓ (e z) = 0 := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  change ∀ y ∈ frontier C, _
  intro y hy
  obtain ⟨hC, -⟩ := exists_bicollar_glued₂_space_in_double K hK p
  obtain ⟨e, ℓ, he, hℓ, hye, hBd⟩ := exists_boundary_chart_glued₂_space_in_double K hK p y hy
  exact exists_halfSpace_chart_of_frontier_chart hC.closure_interior hy e he hye ℓ hℓ hBd


end DifferentialGeometry.Topology.PiecewiseLinear

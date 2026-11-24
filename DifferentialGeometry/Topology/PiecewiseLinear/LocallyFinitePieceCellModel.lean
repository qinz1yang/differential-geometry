/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOn
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralGraph

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_positive_lt_of_point_finite
    {ι X : Type*} (C : ι → Set X) (hfinite : ∀ x, {i | x ∈ C i}.Finite)
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ ε : X → ℝ, (∀ x, 0 < ε x) ∧ ∀ i x, x ∈ C i → ε x < δ i := by
  classical
  have hfinset (s : Finset ι) :
      ∃ e : ℝ, 0 < e ∧ ∀ i ∈ s, e < δ i := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨1, zero_lt_one, by simp⟩
    · obtain ⟨a, -, hmin⟩ := s.exists_min_image δ hs
      exact ⟨δ a / 2, half_pos (hδ a),
        fun i hi => (half_lt_self (hδ a)).trans_le (hmin i hi)⟩
  have hx (x : X) :
      ∃ e : ℝ, 0 < e ∧ ∀ i, x ∈ C i → e < δ i := by
    obtain ⟨e, he, hes⟩ := hfinset (hfinite x).toFinset
    exact ⟨e, he, fun i hi => hes i ((hfinite x).mem_toFinset.mpr hi)⟩
  choose ε hε hεδ using hx
  exact ⟨ε, hε, fun i x hxC => hεδ x i hxC⟩

open Classical in
theorem LocallyFinitePLPieceIn.exists_positive_vertex_scale
    {n : ℕ} {X E : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y)
    (δ : T.complex.faces → ℝ) (hδ : ∀ s, 0 < δ s) :
    ∃ ε : T.complex.vertices → ℝ,
      (∀ v, 0 < ε v) ∧
      ∀ (s : T.complex.faces) (v : T.complex.vertices),
        (v : E) ∈ (s : Finset E) → ε v < δ s := by
  let C : T.complex.faces → Set T.complex.space := fun s =>
    (Subtype.val : T.complex.space → E) ⁻¹'
      convexHull ℝ ((s : Finset E) : Set E)
  obtain ⟨e, he, heδ⟩ :=
    exists_positive_lt_of_point_finite C T.locallyFinite.point_finite δ hδ
  let vertexInSpace : T.complex.vertices → T.complex.space := fun v =>
    ⟨v, T.complex.vertices_subset_space v.2⟩
  refine ⟨fun v => e (vertexInSpace v), fun v => he (vertexInSpace v), ?_⟩
  intro s v hvs
  exact heδ s (vertexInSpace v) (subset_convexHull ℝ (s : Set E) hvs)

open Classical in
theorem LocallyFinitePLPieceIn.exists_positive_face_error_bound
    {n : ℕ} {X E : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y) (φ : X → ℝ)
    (hφ : ContinuousOn φ Y) (hφpos : ∀ x ∈ Y, 0 < φ x) :
    ∃ δ : T.complex.faces → ℝ,
      (∀ s, 0 < δ s) ∧
      ∀ (s : T.complex.faces) (x : E),
        x ∈ convexHull ℝ ((s : Finset E) : Set E) → δ s ≤ φ (T.map x) := by
  have hs (s : T.complex.faces) :
      ∃ d : ℝ, 0 < d ∧ ∀ x : E,
        x ∈ convexHull ℝ ((s : Finset E) : Set E) → d ≤ φ (T.map x) := by
    have hsub : convexHull ℝ ((s : Finset E) : Set E) ⊆ T.complex.space :=
      T.complex.convexHull_subset_space s.2
    have hmem : MapsTo T.map (convexHull ℝ ((s : Finset E) : Set E)) Y :=
      fun _ hx => T.bijOn.mapsTo (hsub hx)
    have hcont : ContinuousOn (φ ∘ T.map)
        (convexHull ℝ ((s : Finset E) : Set E)) :=
      hφ.comp (T.continuousOn.mono hsub) hmem
    obtain ⟨d, hd, hdle⟩ :=
      (s.1.finite_toSet.isCompact_convexHull ℝ).exists_forall_le' hcont
        (fun x hx => hφpos (T.map x) (hmem hx))
    exact ⟨d, hd, hdle⟩
  choose δ hδ hδle using hs
  exact ⟨δ, hδ, hδle⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {X : Type u} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]

theorem LocallyFinitePLPieceIn.isPiecewiseAffineOn_invFunOn_comp {Y : Set X}
    (T : LocallyFinitePLPieceIn E n X Y)
    {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → X}
    {S : Set (EuclideanSpace ℝ (Fin m))} (hf : IsPLOn m n f S) :
    IsPiecewiseAffineOn (Function.invFunOn T.map T.complex.space ∘ f) (S ∩ f ⁻¹' Y) := by
  intro x hx
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (f x)
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) X := chart_mem_atlas _ _
  have hxe : f x ∈ e.source := mem_chart_source _ _
  have h₁ := (hf x hx.1).prop
  change IsPiecewiseAffineWithinAt (e ∘ f) S x at h₁
  have h₂ := T.isPiecewiseAffineOn_chart_symm e he (e (f x))
    ⟨e.map_source hxe, by
      change e.symm (e (f x)) ∈ Y
      rw [e.left_inv hxe]
      exact hx.2⟩
  have hcomp := h₂.comp (f := e ∘ f) (x := x) h₁
  have hfcont : ContinuousOn f S := fun z hz => (hf z hz).continuousWithinAt
  obtain ⟨O, hO, hpre⟩ := continuousOn_iff'.mp hfcont e.source e.open_source
  have hxO : x ∈ O := (hpre ▸ (show x ∈ f ⁻¹' e.source ∩ S from ⟨hxe, hx.1⟩)).1
  have hlocal := hcomp.inter_of_mem_nhds (hO.mem_nhds hxO)
  have hdomain :
      (S ∩ (e ∘ f) ⁻¹' (e.target ∩ e.symm ⁻¹' Y)) ∩ O = (S ∩ f ⁻¹' Y) ∩ O := by
    ext z
    constructor
    · rintro ⟨⟨hzS, hztarget, hzY⟩, hzO⟩
      have hzsource : f z ∈ e.source := by
        have hz : z ∈ f ⁻¹' e.source ∩ S := by
          rw [hpre]
          exact ⟨hzO, hzS⟩
        exact hz.1
      refine ⟨⟨hzS, ?_⟩, hzO⟩
      change e.symm (e (f z)) ∈ Y at hzY
      change f z ∈ Y
      simpa only [e.left_inv hzsource] using hzY
    · rintro ⟨⟨hzS, hzY⟩, hzO⟩
      have hzsource : f z ∈ e.source := by
        have hz : z ∈ f ⁻¹' e.source ∩ S := by
          rw [hpre]
          exact ⟨hzO, hzS⟩
        exact hz.1
      refine ⟨⟨hzS, e.map_source hzsource, ?_⟩, hzO⟩
      change f z ∈ Y at hzY
      change e.symm (e (f z)) ∈ Y
      simpa only [e.left_inv hzsource] using hzY
  rw [hdomain] at hlocal
  apply (hlocal.congr fun z hz => ?_).of_inter_of_mem_nhds (hO.mem_nhds hxO)
  have hzsource : f z ∈ e.source := by
    have hz' : z ∈ f ⁻¹' e.source ∩ S := by
      rw [hpre]
      exact ⟨hz.2, hz.1.1⟩
    exact hz'.1
  simp only [Function.comp_apply, e.left_inv hzsource]

section Cells

variable [FiniteDimensional ℝ E] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}

open Classical in
theorem LocallyFinitePLPieceIn.exists_isPLHomeomorphOn_cell_preimage
    (T : LocallyFinitePLPieceIn E 3 M U) {d : ℕ} {C B : Set M}
    (hC : IsPLCellOn d C B) (hCU : C ⊆ U) :
    ∃ r : (Fin (d + 1) → ℝ) → E,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)))
        (T.complex.space ∩ T.map ⁻¹' C) ∧
      r '' stdSimplexBoundary d = T.complex.space ∩ T.map ⁻¹' B := by
  obtain ⟨P, p, u, hp, hu, hCP, hBP⟩ := hC
  let g := Function.invFunOn T.map T.complex.space ∘ u
  have huU : MapsTo u P U := by
    intro x hx
    apply hCU
    rw [hCP]
    exact mem_image_of_mem u hx
  have hgK : MapsTo g P T.complex.space := fun x hx =>
    T.bijOn.surjOn.mapsTo_invFunOn (huU hx)
  have hcancel : ∀ x ∈ P, T.map (g x) = u x := fun x hx =>
    T.bijOn.invOn_invFunOn.2 (huU hx)
  have hbij : BijOn g P (T.complex.space ∩ T.map ⁻¹' C) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      refine ⟨hgK hx, ?_⟩
      change T.map (g x) ∈ C
      rw [hcancel x hx, hCP]
      exact mem_image_of_mem u hx
    · intro x hx y hy hxy
      apply hu.injOn hx hy
      exact (hcancel x hx).symm.trans ((congrArg T.map hxy).trans (hcancel y hy))
    · rintro y ⟨hy, hyC⟩
      rw [hCP] at hyC
      obtain ⟨x, hx, hxy⟩ := hyC
      refine ⟨x, hx, ?_⟩
      change Function.invFunOn T.map T.complex.space (u x) = y
      rw [hxy, T.bijOn.invOn_invFunOn.1 hy]
  have hgpl : IsPiecewiseAffineOn g P := by
    have h := T.isPiecewiseAffineOn_invFunOn_comp hu.isPLOn
    rw [inter_eq_left.mpr (show P ⊆ u ⁻¹' U from huU)] at h
    exact h
  have hg : IsPLHomeomorphOn g P (T.complex.space ∩ T.map ⁻¹' C) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      (IsPLBall.isPolyhedron ⟨p, hp⟩) hgpl hbij
  refine ⟨g ∘ p, hp.trans hg, ?_⟩
  rw [image_comp]
  ext y
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    have hpz : p z ∈ P := hp.bijOn.mapsTo hz.1
    refine ⟨hgK hpz, ?_⟩
    change T.map (g (p z)) ∈ B
    rw [hcancel _ hpz, hBP]
    exact ⟨p z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨hyK, hyB⟩
    rw [hBP] at hyB
    obtain ⟨x, hx, hxy⟩ := hyB
    refine ⟨x, hx, ?_⟩
    change Function.invFunOn T.map T.complex.space (u x) = y
    rw [hxy, T.bijOn.invOn_invFunOn.1 hyK]

theorem LocallyFinitePLPieceIn.isPLBall_preimage_of_isPLCellOn
    (T : LocallyFinitePLPieceIn E 3 M U) {d : ℕ} {C B : Set M}
    (hC : IsPLCellOn d C B) (hCU : C ⊆ U) :
    IsPLBall d (T.complex.space ∩ T.map ⁻¹' C) := by
  obtain ⟨r, hr, -⟩ := T.exists_isPLHomeomorphOn_cell_preimage hC hCU
  exact ⟨r, hr⟩

end Cells

end DifferentialGeometry.Topology.PiecewiseLinear

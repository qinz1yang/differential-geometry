/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartTameNestedCells
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.CirclePositiveConjugation
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedSphereBoundaryExtension
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleOrientationParity
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open DifferentialGeometry.LocalDegree

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isPLCirclePositive_frontier_iff_of_subdisk
    {P D : Set Plane} (hP : IsPLBall 2 P) (hD : IsPLBall 2 D) (hDP : D ⊆ P)
    {f : Plane → Plane} (hf : IsPLHomeomorphOn f P P) (hfD : f '' D = D) :
    IsPLCirclePositive (frontier D) f ↔ IsPLCirclePositive (frontier P) f := by
  have hg : IsPLHomeomorphOn f D D := by
    have h := hf.restrict hD.isPolyhedron hDP
    rwa [hfD] at h
  have hPf : f '' frontier P = frontier P :=
    hf.image_frontier rfl hP.isPolyhedron.isClosed hP.isPolyhedron.isClosed
  have hDf : f '' frontier D = frontier D :=
    hg.image_frontier rfl hD.isPolyhedron.isClosed hD.isPolyhedron.isClosed
  have hPs : BijOn f (frontier P) (frontier P) :=
    ⟨fun _ hx => hPf ▸ mem_image_of_mem f hx,
      hf.bijOn.injOn.mono hP.isPolyhedron.isClosed.frontier_subset, hPf.ge⟩
  have hDs : BijOn f (frontier D) (frontier D) :=
    ⟨fun _ hx => hDf ▸ mem_image_of_mem f hx,
      hg.bijOn.injOn.mono hD.isPolyhedron.isClosed.frontier_subset, hDf.ge⟩
  have hPB : MapsTo f (interior P) (interior P) :=
    fun _ hx => (hf.image_interior rfl) ▸ mem_image_of_mem f hx
  have hDB : MapsTo f (interior D) (interior D) :=
    fun _ hx => (hg.image_interior rfl) ▸ mem_image_of_mem f hx
  obtain ⟨x, hx⟩ := hD.interior_nonempty
  have hxP : x ∈ interior P := interior_mono hDP hx
  have hinner := isPLCirclePositive_frontier_iff_orientationParity_eq_zero hD
    hg.isPiecewiseAffineOn.continuousOn hg.bijOn.injOn hDB hDs hx
  have houter := isPLCirclePositive_frontier_iff_orientationParity_eq_zero hP
    hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn hPB hPs hxP
  have hsame := embeddingOrientationParity_congr isOpen_interior isOpen_interior
    (hg.isPiecewiseAffineOn.continuousOn.mono interior_subset) (hg.bijOn.injOn.mono interior_subset)
    (hf.isPiecewiseAffineOn.continuousOn.mono interior_subset) (hf.bijOn.injOn.mono interior_subset)
    hx hxP Filter.EventuallyEq.rfl
  rw [hinner, houter, hsame]

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLSphere.isPLCirclePositive_iff_of_disk_family
    {ι : Type*} {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {G : E → E} (hG : IsPLHomeomorphOn G S S) (hGD : ∀ i, G '' D i = D i) (i j : ι) :
    IsPLCirclePositive (q i '' stdSimplexBoundary 2) G ↔
      IsPLCirclePositive (q j '' stdSimplexBoundary 2) G := by
  classical
  by_cases hij : i = j
  · subst i
    rfl
  let J := fun k => q k '' stdSimplexBoundary 2
  have hJD (k : ι) : J k ⊆ D k :=
    image_subset_iff.mpr fun _ hx => (hq k).bijOn.mapsTo hx.1
  have hGdisk (k : ι) : IsPLHomeomorphOn G (D k) (D k) := by
    have h := hG.restrict (IsPLBall.isPolyhedron ⟨q k, hq k⟩) (hDS k)
    rwa [hGD k] at h
  have hGJ (k : ι) : G '' J k = J k := by
    simpa only [J, image_comp] using ((hq k).trans (hGdisk k)).image_stdSimplexBoundary_congr (hq k)
  let C := S \ (D j \ J j)
  have hC : IsPLBall 2 C := by
    have h := hS.isPLBall_closure_sdiff (show IsPLBall 2 (D j) from ⟨q j, hq j⟩) (hDS j)
    rwa [hS.closure_sdiff_eq_sdiff_image_stdSimplexBoundary (hq j) (hDS j)] at h
  have hGC : G '' C = C := by
    change G '' (S \ (D j \ J j)) = S \ (D j \ J j)
    rw [hG.bijOn.injOn.image_sdiff_subset (sdiff_subset.trans (hDS j)), hG.image_eq,
      (hGdisk j).bijOn.injOn.image_sdiff_subset (hJD j), hGD j, hGJ j]
  have hGcomp : IsPLHomeomorphOn G C C := by
    have h := hG.restrict hC.isPolyhedron sdiff_subset
    rwa [hGC] at h
  obtain ⟨χ, A, hA, hχ, hχJ, hχi⟩ := hS.exists_holed_chart hq hDS hdis j
  obtain ⟨hiC, hiA, hχD, hχJi⟩ := hχi i hij
  let f := χ ∘ G ∘ Function.invFunOn χ C
  have hf : IsPLHomeomorphOn f A A := (hχ.symm.trans hGcomp).trans hχ
  have hfD : f '' (χ '' D i) = χ '' D i := by
    rw [← image_comp]
    have heq : EqOn (f ∘ χ) (χ ∘ G) (D i) := by
      intro x hx
      change χ (G (Function.invFunOn χ C (χ x))) = χ (G x)
      rw [hχ.bijOn.invOn_invFunOn.1 (hiC hx)]
    rw [heq.image_eq, image_comp, hGD i]
  have hsub := isPLCirclePositive_frontier_iff_of_subdisk hA
    ((show IsPLBall 2 (D i) from ⟨q i, hq i⟩).of_isPLHomeomorphOn hχD)
    (hiA.trans interior_subset) hf hfD
  have hJjC : J j ⊆ C := fun _ hx => ⟨hDS j (hJD j hx), fun h => h.2 hx⟩
  have hi := hχ.isPLCirclePositive_conj_iff ((hJD i).trans hiC)
    (fun _ hx => hGJ i ▸ mem_image_of_mem G hx)
  have hj := hχ.isPLCirclePositive_conj_iff hJjC
    (fun _ hx => hGJ j ▸ mem_image_of_mem G hx)
  rw [hχJi] at hi
  rw [hχJ] at hj
  exact hi.symm.trans (hsub.trans hj)

theorem IsPLSphere.exists_disk_family_map_reversing_circles
    {ι : Type*} [Finite ι] {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDS : ∀ i, D i ⊆ S) (hdis : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ G : E → E, IsPLHomeomorphOn G S S ∧ (∀ i, G '' D i = D i) ∧
      ∀ i, ¬ IsPLCirclePositive (q i '' stdSimplexBoundary 2) G := by
  classical
  by_cases hι : Nonempty ι
  · let i₀ := Classical.choice hι
    obtain ⟨G, hG, hGD, hneg⟩ :=
      hS.exists_disk_family_map_not_isPLCirclePositive hq hDS hdis i₀
    exact ⟨G, hG, hGD, fun i hi =>
      hneg ((hS.isPLCirclePositive_iff_of_disk_family hq hDS hdis hG hGD i i₀).mp hi)⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    exact ⟨id, hS.isPolyhedron.isPLHomeomorphOn_id, fun i => isEmptyElim i, fun i => isEmptyElim i⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M E F : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedAddCommGroup F]

theorem circleOrientationParity_chart_eq
    (b : OpenPartialHomeomorph M E) (c : OpenPartialHomeomorph M F)
    {J : Set M} (hJb : J ⊆ b.source) (hJc : J ⊆ c.source)
    {N : M → M} (hNJ : MapsTo N J J) :
    circleOrientationParity (b '' J) (b ∘ N ∘ b.symm) =
      circleOrientationParity (c '' J) (c ∘ N ∘ c.symm) := by
  classical
  let u := b ∘ N ∘ b.symm
  let h := c ∘ b.symm
  let i := b ∘ c.symm
  have hBt : b '' J ⊆ b.target := image_subset_iff.mpr fun _ hx => b.map_source (hJb hx)
  have hCt : c '' J ⊆ c.target := image_subset_iff.mpr fun _ hx => c.map_source (hJc hx)
  have hbback := b.symm_image_image_of_subset_source hJb
  have hcback := c.symm_image_image_of_subset_source hJc
  have hbm : MapsTo b.symm (b '' J) J :=
    fun _ hx => hbback ▸ mem_image_of_mem b.symm hx
  have hcm : MapsTo c.symm (c '' J) J :=
    fun _ hx => hcback ▸ mem_image_of_mem c.symm hx
  have hub : MapsTo u (b '' J) (b '' J) :=
    fun x hx => ⟨N (b.symm x), hNJ (hbm hx), rfl⟩
  have hbc : ContinuousOn h (b '' J) :=
    c.continuousOn.comp (b.continuousOn_symm.mono hBt) (fun _ hx => hJc (hbm hx))
  have hic : ContinuousOn i (c '' J) :=
    b.continuousOn.comp (c.continuousOn_symm.mono hCt) (fun _ hx => hJb (hcm hx))
  have hbbi : BijOn b.symm (b '' J) J := ⟨hbm, b.symm.injOn.mono hBt, hbback.ge⟩
  have hbij : BijOn h (b '' J) (c '' J) :=
    (c.injOn.mono hJc).bijOn_image.comp hbbi
  have hleft : LeftInvOn i h (b '' J) := by
    rintro _ ⟨x, hx, rfl⟩
    change b (c.symm (c (b.symm (b x)))) = b x
    rw [b.left_inv (hJb hx), c.left_inv (hJc hx)]
  have hpos := isPLCirclePositive_conj_iff_of_leftInvOn hub hbc hic hbij hleft
  have hpar : circleOrientationParity (c '' J) (h ∘ u ∘ i) =
      circleOrientationParity (b '' J) u := by
    unfold circleOrientationParity
    rw [hpos]
  have heq : EqOn (c ∘ N ∘ c.symm) (h ∘ u ∘ i) (c '' J) := by
    rintro _ ⟨x, hx, rfl⟩
    change c (N (c.symm (c x))) =
      c (b.symm (b (N (b.symm (b (c.symm (c x)))))))
    rw [c.left_inv (hJc hx), b.left_inv (hJb hx), b.left_inv (hJb (hNJ hx))]
  exact ((circleOrientationParity_congr heq).trans hpar).symm

omit [TopologicalSpace M] in
theorem IsPLHomeomorphOn.circleOrientationParity_conj
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {C S : Set E} {D : Set F} {h : E → F} (hh : IsPLHomeomorphOn h C D)
    (hSC : S ⊆ C) {u : E → E} (hmu : MapsTo u S S) :
    circleOrientationParity (h '' S) (h ∘ u ∘ Function.invFunOn h C) =
      circleOrientationParity S u := by
  classical
  unfold circleOrientationParity
  rw [hh.isPLCirclePositive_conj_iff hSC hmu]

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem IsPLBall.exists_disk_family_map_with_circle_parity
    {P : Set E3} (hP : IsPLBall 3 P) {ι : Type*} [Finite ι]
    {D : ι → Set E3} {q : ι → (Fin 3 → ℝ) → E3}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i))
    (hDP : ∀ i, D i ⊆ frontier P) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    (σ : ZMod 2) :
    ∃ N : E3 → E3, IsPLHomeomorphOn N P P ∧ (∀ i, N '' D i = D i) ∧
      ∀ i, circleOrientationParity (q i '' stdSimplexBoundary 2) N = σ := by
  classical
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 from by decide) σ with hσ | hσ
  · subst σ
    exact ⟨id, hP.isPolyhedron.isPLHomeomorphOn_id, fun _ => image_id _,
      fun i => circleOrientationParity_id ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1))⟩
  · subst σ
    obtain ⟨G, hG, hGD, hneg⟩ :=
      hP.isPLSphere_frontier.exists_disk_family_map_reversing_circles hq hDP hdis
    obtain ⟨r, hr⟩ := hP
    have hGb : IsPLHomeomorphOn G (r '' stdSimplexBoundary 3)
        (r '' stdSimplexBoundary 3) := by rw [hr.image_stdSimplexBoundary]; exact hG
    obtain ⟨N, hN, hNG⟩ := exists_isPLHomeomorphOn_extension_of_stdSimplexBoundary hr hr hGb
    rw [hr.image_stdSimplexBoundary] at hNG
    refine ⟨N, hN, fun i => ((hNG.mono (hDP i)).image_eq).trans (hGD i), ?_⟩
    intro i
    have hJ : q i '' stdSimplexBoundary 2 ⊆ frontier P :=
      (image_subset_iff.mpr fun _ hx => (hq i).bijOn.mapsTo hx.1).trans (hDP i)
    rw [circleOrientationParity_congr (hNG.mono hJ)]
    simp [circleOrientationParity, hneg i]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]

theorem IsPLCellOn.exists_disk_family_map_with_circle_parity
    {P PB : Set M} (hP : IsPLCellOn 3 P PB) {ι : Type*} [Finite ι]
    {D J : ι → Set M} (hD : ∀ i, IsPLCellOn 2 (D i) (J i))
    (hDP : ∀ i, D i ⊆ PB) (hdis : Pairwise fun i j => Disjoint (D i) (D j))
    {b : OpenPartialHomeomorph M E3} (hb : b ∈ (plGroupoid 3).maximalAtlas M)
    (hPb : P ⊆ b.source) (σ : ZMod 2) :
    ∃ N : M → M, IsPLHomeomorphInto 3 N P ∧ N '' P = P ∧
      (∀ i, N '' D i = D i) ∧ (∀ i, N '' J i = J i) ∧
      ∀ i (c : OpenPartialHomeomorph M E3), J i ⊆ c.source →
        circleOrientationParity (c '' J i) (c ∘ N ∘ c.symm) = σ := by
  have hDP' (i : ι) : D i ⊆ P := (hDP i).trans hP.boundary_subset
  have hDb (i : ι) : D i ⊆ b.source := (hDP' i).trans hPb
  have hJb (i : ι) : J i ⊆ b.source := (hD i).boundary_subset.trans (hDb i)
  obtain ⟨hB, hPB⟩ := hP.isPLBall_image_chart hb hPb
  choose q hq hqJ using fun i => (hD i).exists_isPLHomeomorphOn_image_chart hb (hDb i)
  have hDfr (i : ι) : b '' D i ⊆ frontier (b '' P) := by
    rw [← hPB]
    exact image_mono (hDP i)
  have hdisb : Pairwise fun i j => Disjoint (b '' D i) (b '' D j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : y = x := b.injOn (hDb j hy) (hDb i hx) hyx
    exact disjoint_left.mp (hdis hij) hx (hxy ▸ hy)
  obtain ⟨n, hn, hnD, hnσ⟩ := hB.exists_disk_family_map_with_circle_parity hq hDfr hdisb σ
  have hBt : b '' P ⊆ b.target := image_subset_iff.mpr fun _ hx => b.map_source (hPb hx)
  have hbback : b.symm '' (b '' P) = P := b.symm_image_image_of_subset_source hPb
  have hi := isPLHomeomorphInto_symm_of_mem_maximalAtlas hb hB.isPolyhedron hBt
  let N := b.symm ∘ n ∘ Function.invFunOn b.symm (b '' P)
  obtain ⟨hN, hNim⟩ := exists_isPLHomeomorphInto_of_isPLHomeomorphOn hi hi hn
  rw [hbback] at hN hNim
  have hNb (x : E3) (hx : x ∈ b '' P) : N (b.symm x) = b.symm (n x) := by
    change b.symm (n (Function.invFunOn b.symm (b '' P) (b.symm x))) = _
    rw [hi.injOn.leftInvOn_invFunOn hx]
  have hND (i : ι) : N '' D i = D i := by
    have hback : b.symm '' (b '' D i) = D i := b.symm_image_image_of_subset_source (hDb i)
    have heq : EqOn (N ∘ b.symm) (b.symm ∘ n) (b '' D i) :=
      fun x hx => hNb x (image_mono (hDP' i) hx)
    calc
      N '' D i = N '' (b.symm '' (b '' D i)) := by rw [hback]
      _ = (N ∘ b.symm) '' (b '' D i) := (image_comp _ _ _).symm
      _ = (b.symm ∘ n) '' (b '' D i) := heq.image_eq
      _ = b.symm '' (n '' (b '' D i)) := image_comp _ _ _
      _ = D i := by rw [hnD i, hback]
  have hNJ (i : ι) : N '' J i = J i := by
    have hnDi : IsPLHomeomorphOn n (b '' D i) (b '' D i) := by
      have ht := hn.restrict (IsPLBall.isPolyhedron ⟨q i, hq i⟩) (image_mono (hDP' i))
      rwa [hnD i] at ht
    have hnJi : n '' (b '' J i) = b '' J i := by
      rw [hqJ i]
      simpa only [image_comp] using ((hq i).trans hnDi).image_stdSimplexBoundary_congr (hq i)
    have hback : b.symm '' (b '' J i) = J i := b.symm_image_image_of_subset_source (hJb i)
    have heq : EqOn (N ∘ b.symm) (b.symm ∘ n) (b '' J i) := fun x hx =>
      hNb x (image_mono ((hD i).boundary_subset.trans (hDP' i)) hx)
    calc
      N '' J i = N '' (b.symm '' (b '' J i)) := by rw [hback]
      _ = (N ∘ b.symm) '' (b '' J i) := (image_comp _ _ _).symm
      _ = (b.symm ∘ n) '' (b '' J i) := heq.image_eq
      _ = b.symm '' (n '' (b '' J i)) := image_comp _ _ _
      _ = J i := by rw [hnJi, hback]
  refine ⟨N, hN, hNim, hND, hNJ, ?_⟩
  intro i c hJc
  have heq : EqOn (b ∘ N ∘ b.symm) n (b '' J i) := by
    intro x hx
    have hxB : x ∈ b '' P := image_mono ((hD i).boundary_subset.trans (hDP' i)) hx
    change b (N (b.symm x)) = n x
    rw [hNb x hxB, b.right_inv (hBt (hn.bijOn.mapsTo hxB))]
  have hbase : circleOrientationParity (b '' J i) (b ∘ N ∘ b.symm) = σ := by
    rw [circleOrientationParity_congr heq, hqJ i]
    exact hnσ i
  have hchange := circleOrientationParity_chart_eq b c (hJb i) hJc
    (fun x hx => hNJ i ▸ mem_image_of_mem N hx)
  exact hchange.symm.trans hbase

end DifferentialGeometry.Topology.PiecewiseLinear

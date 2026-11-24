/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.PiecewiseLinear.CapDeletion
public import DifferentialGeometry.Topology.PiecewiseLinear.CellGluingSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.ConeBaseFlat
public import DifferentialGeometry.Topology.PiecewiseLinear.FreeFaceArc
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceSimplyConnected

@[expose] public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_isPLHomeomorphOn_straighten_to_face_in_simplex_vertex_star [FiniteDimensional ℝ E]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = 4) (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLBall 2 K.space)
    (hDstar : K.space ⊆ openStar (simplexBoundary T hT) a)
    {s : Finset E} (hs : s ∈ K.faces) (hscard : s.card = 3)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ h : E ≃ₜ E, IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      h '' K.space = convexHull ℝ (s : Set E) ∧
      EqOn h id (convexHull ℝ ((T.erase a : Finset E) : Set E)) ∧ EqOn h id Uᶜ := by
  classical
  let D := K.space
  let L := starComplex (simplexBoundary T hT) a
  have hT2 : 2 ≤ T.card := by omega
  have hstar : openStar (simplexBoundary T hT) a ⊆ L.space := by
    rw [openStar_simplexBoundary_eq_sdiff_boundary T hT hT2 ha]
    exact sdiff_subset
  have hDL : D ⊆ L.space := fun _ hx => hstar (hDstar hx)
  obtain ⟨S, f, hS, -, hf, hAff, hB, hopen⟩ :=
    exists_isPLHomeomorphOn_simplex_vertex_star_euclidean T hT (n := 1) hcard ha
  let Q := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
  have hQ : IsPolyhedron Q := (isHPolytope_convexHull_of_affineIndependent S hS).isPolyhedron
  have hKD : K.space = D := rfl
  have hKL : K.space ⊆ L.space := hDL
  have hKball : IsPLBall 2 K.space := hK
  have hKAff : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      EqOn f A (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := exists_simplex_vertex_star_face_convexHull_subset T hT a
      (K.nonempty_of_mem_faces hs) ((K.convexHull_subset_space hs).trans hDstar)
    obtain ⟨A, hA⟩ := hAff t ht
    exact ⟨A, hA.mono hst⟩
  obtain ⟨M, hMfin, hMspace, hMfaces, hfM⟩ :=
    exists_simplicialComplex_image_of_affineOn_faces K hKAff (hf.bijOn.injOn.mono hKL)
  have : Finite M.faces := hMfin.to_subtype
  have hMball : IsPLBall 2 M.space := hKball.of_isPLHomeomorphOn hfM
  have hinjs : InjOn f (s : Set E) :=
    hf.bijOn.injOn.mono ((K.subset_space hs).trans hKL)
  have hsf : s.image f ∈ M.faces := (hMfaces (s.image f)).mpr ⟨s, hs, rfl⟩
  have hsfcard : (s.image f).card = 3 := by rw [Finset.card_image_of_injOn hinjs, hscard]
  have hsD : convexHull ℝ (s : Set E) ⊆ D := (K.convexHull_subset_space hs).trans_eq hKD
  have hMQ : M.space ⊆ interior Q := by
    rw [hMspace, hKD, ← hopen]
    exact image_mono hDstar
  obtain ⟨g, hg, hgM, hgfix⟩ :=
    exists_isPLHomeomorphOn_straighten_to_face M hMball hsf hsfcard isOpen_interior hMQ
  have hgfixQ : EqOn g id Qᶜ := hgfix.mono (compl_subset_compl.mpr interior_subset)
  have hgQbij : BijOn g Q Q := by
    rw [← compl_compl Q]
    exact ((bijOn_id Qᶜ).congr hgfixQ.symm).compl g.bijective
  have hgQ : IsPLHomeomorphOn g Q Q := by
    have h := hg.restrict hQ (subset_univ Q)
    rwa [hgQbij.image_eq] at h
  have hgB : ∀ x ∈ (simplexBoundary (T.erase a)
      (affineIndependent_of_subset hT (Finset.erase_subset a T))).space, g (f x) = f x := by
    intro x hx
    have hxB : f x ∈ frontier Q := by
      rw [← hB]
      exact ⟨x, hx, rfl⟩
    exact hgfix hxB.2
  obtain ⟨h, hh, hC, hhf, hhF, hhU, -⟩ :=
    exists_isPLHomeomorphOn_extension_simplex_vertex_star_of_chart T hT hT2 hspan ha
      hf hgQ hgB hU hTU
  have hsfImage : f '' convexHull ℝ (s : Set E) =
      convexHull ℝ ((s.image f : Finset (EuclideanSpace ℝ (Fin 2))) : Set _) := by
    obtain ⟨A, hA⟩ := hKAff s hs
    have hv : f '' (s : Set E) = A '' (s : Set E) :=
      (hA.mono (subset_convexHull ℝ _)).image_eq
    rw [hA.image_eq, A.image_convexHull, Finset.coe_image, hv]
  have hgD : g '' (f '' D) = convexHull ℝ ((s.image f : Finset _) : Set _) := by
    rw [← hKD, ← hMspace]
    exact hgM
  have hinv : EqOn (Function.invFunOn f L.space ∘ f) id (convexHull ℝ (s : Set E)) :=
    fun x hx => hf.bijOn.invOn_invFunOn.1 (hDL (hsD hx))
  refine ⟨h, hh, hC, ?_, hhF, hhU⟩
  calc
    h '' D = Function.invFunOn f L.space '' (g '' (f '' D)) := by
      rw [(hhf.mono hDL).image_eq]
      simp only [image_image, Function.comp_def, L]
    _ = Function.invFunOn f L.space '' convexHull ℝ ((s.image f : Finset _) : Set _) := by rw [hgD]
    _ = convexHull ℝ (s : Set E) := by
      rw [← hsfImage, image_image]
      change (Function.invFunOn f L.space ∘ f) '' convexHull ℝ (s : Set E) = _
      rw [hinv.image_eq, image_id]

theorem exists_isPLHomeomorphOn_straighten_disk_in_simplex_vertex_star [FiniteDimensional ℝ E]
    [DecidableEq E] (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = 4) (hspan : affineSpan ℝ (T : Set E) = ⊤) {a : E} (ha : a ∈ T)
    {D : Set E} (hD : IsPLBall 2 D) (hDstar : D ⊆ openStar (simplexBoundary T hT) a)
    {U : Set E} (hU : IsOpen U) (hTU : convexHull ℝ (T : Set E) ⊆ U) :
    ∃ (s : Finset E) (h : E ≃ₜ E), AffineIndependent ℝ ((↑) : s → E) ∧ s.card = 3 ∧
      convexHull ℝ (s : Set E) ⊆ D ∧ IsPLHomeomorphOn h univ univ ∧
      h '' convexHull ℝ (T : Set E) = convexHull ℝ (T : Set E) ∧
      h '' D = convexHull ℝ (s : Set E) ∧
      EqOn h id (convexHull ℝ ((T.erase a : Finset E) : Set E)) ∧ EqOn h id Uᶜ := by
  obtain ⟨K, hKfin, hKD⟩ := hD.isPolyhedron.exists_simplicialComplex
  have : Finite K.faces := hKfin.to_subtype
  have hK : IsPLBall 2 K.space := hKD.symm ▸ hD
  obtain ⟨x, hx⟩ := hK.nonempty
  obtain ⟨t, ht, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨s, hs, -, hscard⟩ := exists_face_superset_card_eq_of_isPLBall K hK ht
  obtain ⟨h, hh, hC, hKD', hF, hU'⟩ :=
    exists_isPLHomeomorphOn_straighten_to_face_in_simplex_vertex_star T hT hcard hspan ha
      K hK (hKD.trans_le hDstar) hs hscard hU hTU
  refine ⟨s, h, K.indep hs, hscard, (K.convexHull_subset_space hs).trans_eq hKD,
    hh, hC, ?_, hF, hU'⟩
  rw [← hKD]
  exact hKD'

end DifferentialGeometry.Topology.PiecewiseLinear

end

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsConeBase.exists_isPLHomeomorphOn_of_isPLSphere [FiniteDimensional ℝ E]
    [DecidableEq E] {p : E} {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces]
    (hL : IsConeBase p L) {n : ℕ} (hsph : IsPLSphere n L.space) :
    ∃ g : (Fin (n + 2) → ℝ) → E,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))) (coneComplex hL).space ∧
        g '' stdSimplexBoundary (n + 1) = L.space := by
  obtain ⟨f, hf⟩ := hsph
  obtain ⟨f₀, hf₀⟩ := isPLSphere_simplexBoundary_std n
  have hfin : Finite (simplexBoundary (stdVertices n) (stdVertices_affineIndependent n)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  have hhomeo := hf₀.symm.trans hf
  obtain ⟨g, hg, hgeq, -, -⟩ := exists_isPLHomeomorphOn_coneComplex (isConeBase_std n) hL hhomeo
  rw [coneComplex_std_space] at hg
  refine ⟨g, hg, ?_⟩
  rw [← simplexBoundary_stdVertices_space, hgeq.image_eq, hhomeo.image_eq]

theorem IsTopologicalCellWithInterior.image_of_injOn {n : ℕ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {C I : Set X}
    (hC : IsTopologicalCellWithInterior n C I) {φ : X → Y} (hφ : ContinuousOn φ C)
    (hinj : InjOn φ C) : IsTopologicalCellWithInterior n (φ '' C) (φ '' I) := by
  obtain ⟨θ, rfl⟩ := hC
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  let F : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → φ '' C :=
    fun q => ⟨φ (θ q), mem_image_of_mem φ (θ q).2⟩
  have hF : Continuous F :=
    (hφ.comp_continuous (continuous_subtype_val.comp θ.continuous) fun q => (θ q).2).subtype_mk _
  have hFinj : Function.Injective F := fun q q' h =>
    θ.injective (Subtype.ext (hinj (θ q).2 (θ q').2 (congrArg Subtype.val h)))
  have hFsurj : Function.Surjective F := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨q, hq⟩ := θ.surjective ⟨x, hx⟩
    refine ⟨q, Subtype.ext ?_⟩
    change φ (θ q : X) = φ x
    rw [hq]
  let ψ := (show Continuous (Equiv.ofBijective F ⟨hFinj, hFsurj⟩) from hF).homeoOfEquivCompactToT2
  refine ⟨ψ, ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    exact ⟨ψ q, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨θ q, ⟨θ q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩

protected theorem IsTopologicalCellWithInterior.subset_closure {n : ℕ} {X : Type*} [TopologicalSpace X]
    {C I : Set X} (hC : IsTopologicalCellWithInterior (n + 1) C I) : C ⊆ closure I := by
  obtain ⟨θ, rfl⟩ := hC
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  let O : Set B := {q | ‖(q : EuclideanSpace ℝ (Fin (n + 1)))‖ < 1}
  have hO : closure O = univ := by
    apply eq_univ_of_forall
    intro q
    rw [closure_subtype]
    have himg : ((↑) : B → EuclideanSpace ℝ (Fin (n + 1))) '' O = Metric.ball 0 1 := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact mem_ball_zero_iff.mpr hw
      · intro hz
        exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, mem_ball_zero_iff.mp hz, rfl⟩
    rw [himg, closure_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) one_ne_zero]
    exact q.2
  intro x hx
  have hθ : (⟨x, hx⟩ : C) ∈ closure (θ '' O) := by
    rw [← θ.image_closure, hO, image_univ]
    exact θ.surjective.range_eq ▸ mem_univ _
  exact image_closure_subset_closure_image continuous_subtype_val ⟨_, hθ, rfl⟩

open Classical in
theorem IsTopologicalCellWithInterior.exists_isPLHomeomorphOn_of_isPolyhedron {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D Dint : Set E} (hD : IsTopologicalCellWithInterior 2 D Dint)
    (hDp : IsPolyhedron D) (hJ : IsPLSphere 1 (D \ Dint)) :
    ∃ r : (Fin 3 → ℝ) → E, IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      r '' stdSimplexBoundary 2 = D \ Dint := by
  have hDintD : Dint ⊆ D := by
    obtain ⟨θ, hθ⟩ := id hD
    rw [hθ]
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  have hJD : D \ Dint ⊆ D := sdiff_subset
  let ι : E →ₗ[ℝ] E × ℝ := LinearMap.inl ℝ E ℝ
  have hιinj : Function.Injective ι := LinearMap.inl_injective
  have hιpa : ∀ P : Set E, IsPolyhedron P → IsPiecewiseAffineOn ι P := fun P hP =>
    (isPiecewiseAffineOn_of_affine ι.toAffineMap isOpen_univ).mono_of_isPolyhedron hP
      (subset_univ _)
  have hιpl : ∀ P : Set E, IsPolyhedron P → IsPLHomeomorphOn ι P (ι '' P) := fun P hP =>
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP (hιpa P hP) hιinj.injOn.bijOn_image
  have hJp : IsPolyhedron (D \ Dint) := hJ.isPolyhedron
  have hD'p : IsPolyhedron (ι '' D) := hDp.image_of_isPiecewiseAffineOn (hιpa D hDp) hιinj.injOn
  have hJ'p : IsPolyhedron (ι '' (D \ Dint)) :=
    hJp.image_of_isPiecewiseAffineOn (hιpa _ hJp) hιinj.injOn
  obtain ⟨K₀, hK₀fin, hK₀⟩ := hD'p.exists_simplicialComplex
  have : Finite K₀.faces := hK₀fin.to_subtype
  obtain ⟨A, hAK₀, hAfin, hAJ, -⟩ := exists_isSubdivision_subcomplexes_closedStars_subset_openStar
    K₀ (fun _ : Unit => ι '' (D \ Dint)) (fun _ => hJ'p) (fun _ => hK₀ ▸ image_mono hJD)
  have : Finite A.faces := hAfin.to_subtype
  have hAspace : A.space = ι '' D := hAK₀.space_eq.trans hK₀
  let L := restrict A (ι '' (D \ Dint))
  have hLfin : L.faces.Finite := restrict_faces_finite A _
  have : Finite L.faces := hLfin.to_subtype
  have hLspace : L.space = ι '' (D \ Dint) := hAJ ()
  have hLA : L.faces ⊆ A.faces := restrict_faces_subset A _
  have hA0 : ∀ q ∈ A.space, (q : E × ℝ).2 = 0 := by
    rw [hAspace]
    rintro _ ⟨x, -, rfl⟩
    rfl
  have hL0 : ∀ q ∈ L.space, (q : E × ℝ).2 = 0 :=
    fun q hq => hA0 q (space_mono_of_faces_subset hLA hq)
  have hcb : IsConeBase (((0 : E), (1 : ℝ)) : E × ℝ) L := isConeBase_of_snd_eq_zero L hL0 0
  have hLsph : IsPLSphere 1 L.space := hLspace ▸ hJ.of_isPLHomeomorphOn (hιpl _ hJp)
  obtain ⟨g, hg, hgb⟩ : ∃ g : (Fin 3 → ℝ) → E × ℝ,
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (coneComplex hcb).space ∧
        g '' stdSimplexBoundary 2 = L.space :=
    hcb.exists_isPLHomeomorphOn_of_isPLSphere (n := 1) hLsph
  have hinter : ι '' D ∩ (coneComplex hcb).space = ι '' (D \ Dint) := by
    rw [← hAspace, space_inter_coneComplex_space A L hcb hA0 hLA, hLspace]
  have hS : (capComplex A L hcb hA0 hLA).space = ι '' D ∪ (coneComplex hcb).space := by
    rw [capComplex_space, hAspace]
  have hJ'eq : ι '' D \ ι '' Dint = ι '' (D \ Dint) := (image_sdiff hιinj D Dint).symm
  have hJcone : ι '' (D \ Dint) ⊆ (coneComplex hcb).space :=
    hLspace ▸ space_subset_coneComplex_space hcb
  have hD' : IsTopologicalCellWithInterior 2 (ι '' D) (ι '' Dint) :=
    hD.image_of_injOn ι.continuous_of_finiteDimensional.continuousOn hιinj.injOn
  have hCone : IsTopologicalCellWithInterior 2 (coneComplex hcb).space
      ((coneComplex hcb).space \ g '' stdSimplexBoundary 2) :=
    hg.isTopologicalCellWithInterior
  have hsph : IsTopologicalSphere 2 (capComplex A L hcb hA0 hLA).space := by
    rw [hS]
    refine hD'.isTopologicalSphere_union hCone ?_ ?_
    · rw [hinter, hJ'eq]
    · rw [hgb, hLspace, hJ'eq, sdiff_sdiff_cancel_left hJcone]
  have : Finite (capComplex A L hcb hA0 hLA).faces :=
    (capComplex_faces_finite A L hcb hA0 hLA hAfin hLfin).to_subtype
  have hM := IsTopologicalSphere.isCombinatorialManifold (capComplex A L hcb hA0 hLA) hsph
  have : SimplyConnectedSpace (capComplex A L hcb hA0 hLA).space := by
    obtain ⟨θ⟩ := hsph
    have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
      sphereTwoSimplyConnectedSpace
    exact θ.toHomotopyEquiv.simplyConnectedSpace
  have hSpl : IsPLSphere 2 (capComplex A L hcb hA0 hLA).space :=
    IsCombinatorialManifold.isPLSphere_two_of_simplyConnectedSpace _ hM
  have hdense : A.space ⊆ closure (A.space \ L.space) := by
    rw [hAspace, hLspace, ← hJ'eq, sdiff_sdiff_cancel_left (image_mono hDintD)]
    exact hD'.subset_closure
  have hD'ball : IsPLBall 2 (ι '' D) :=
    hAspace ▸ isPLBall_space_of_isPLSphere_capComplex A L hcb hA0 hLA hLsph hSpl hdense
  obtain ⟨q', hq'⟩ := hD'ball
  have hD'S : ι '' D ⊆ (capComplex A L hcb hA0 hLA).space := hS ▸ subset_union_left
  have hbd := hSpl.inter_closure_sdiff_eq_image_stdSimplexBoundary hq' hD'S
  have hsd : (capComplex A L hcb hA0 hLA).space \ ι '' D =
      (coneComplex hcb).space \ ι '' (D \ Dint) := by
    rw [hS, union_sdiff_left, ← hinter, sdiff_inter_self_eq_sdiff]
  have hgc := hg.isPiecewiseAffineOn.continuousOn
  have hconec : IsClosed (coneComplex hcb).space := by
    rw [← hg.image_eq]
    exact ((Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 3)).image_of_continuousOn hgc).isClosed
  have hcl : closure ((coneComplex hcb).space \ ι '' (D \ Dint)) = (coneComplex hcb).space := by
    refine Subset.antisymm (closure_minimal sdiff_subset hconec) ?_
    rw [← hg.image_eq]
    rintro _ ⟨x, hx, rfl⟩
    have hsub : Analysis.Convex.openSimplex (stdVertices 1) ⊆ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) :=
      openSimplex_stdVertices_subset_stdSimplex (n := 1)
    refine closure_mono ?_ (((hgc x hx).mono hsub).mem_closure_image
      (stdSimplex_subset_closure_openSimplex 1 hx))
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨mem_image_of_mem g (hsub hw), ?_⟩
    rw [← hLspace, ← hgb]
    rintro ⟨w', hw', hww⟩
    have heq : w' = w := hg.bijOn.injOn hw'.1 (hsub hw) hww
    obtain ⟨-, i, hi⟩ := heq ▸ hw'
    exact (((mem_openSimplex_stdVertices_iff 1).mp hw).1 i).ne' hi
  rw [hsd, hcl, hinter] at hbd
  have hπ : IsPLHomeomorphOn (Prod.fst : E × ℝ → E) (ι '' D) D := by
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD'p
      ((isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ E ℝ).toAffineMap
        isOpen_univ).mono_of_isPolyhedron hD'p (subset_univ _)) ?_
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
      change x = y at hxy
      rw [hxy]
    · intro x hx
      exact ⟨ι x, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨Prod.fst ∘ q', hq'.trans hπ, ?_⟩
  rw [image_comp, ← hbd, image_image]
  simp [ι]

end DifferentialGeometry.Topology.PiecewiseLinear

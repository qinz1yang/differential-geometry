module

public import Mathlib.Analysis.Convex.Contractible
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.InnermostDisk
public import DifferentialGeometry.Topology.PiecewiseLinear.SphereSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalMeridianBarrier
public import DifferentialGeometry.Topology.PiecewiseLinear.SolidTorusProduct

public section

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.exists_essential_slice_disk
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ (boundaryComplex 2 D).space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let C := f '' ((boundaryComplex 2 D).space ×ˢ {t})
    let B := f '' (D.space ×ˢ {t})
    ∃ r : (Fin 3 → ℝ) → F,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B ∧ r '' stdSimplexBoundary 2 = C ∧
      IsPLSphere 1 C ∧ B ⊆ M.space ∧ frontier M.space ∩ B = C ∧
      (B \ C).Nonempty ∧ B \ C ⊆ interior M.space ∧ IsConnected (frontier M.space \ C) ∧
      ∃ (hCf : C ⊆ frontier M.space) (hCM : C ⊆ M.space),
        ¬ (⟨Set.inclusion hCf, continuous_inclusion hCf⟩ : C(C, frontier M.space)).Nullhomotopic ∧
        (⟨Set.inclusion hCM, continuous_inclusion hCM⟩ : C(C, M.space)).Nullhomotopic := by
  let J := (boundaryComplex 2 D).space
  let C := f '' (J ×ˢ {t})
  let B := f '' (D.space ×ˢ {t})
  have hJ : IsPLSphere 1 J := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have hJD : J ⊆ D.space := boundaryComplex_space_subset 2 D
  have hfront := hf.frontier_eq_image_side D M hD hM hdim
  have hside := hf.boundary D hD.isCombinatorialManifoldWithBoundary
  have hcore := hside.isPLHomeomorphOn_slice hJ.isPolyhedron ht
  have hslice := hf.isPLHomeomorphOn_slice hD.isPolyhedron ht
  have hD' := hD
  obtain ⟨p, hp⟩ := hD'
  have hcap : IsPLHomeomorphOn (fun x => f (p x, t)) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B :=
    hp.trans hslice
  have hJp : p '' stdSimplexBoundary 2 = J := by
    rw [show J = (boundaryComplex 2 D).space from rfl,
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex D hp,
      simplexBoundary_stdVertices_space]
  have hbd : (fun x => f (p x, t)) '' stdSimplexBoundary 2 = C := by
    dsimp [C]
    rw [prod_singleton, ← hJp, image_image, image_image]
  have hBsub : B ⊆ M.space := by
    rw [← hf.image_eq]
    exact image_mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ ht⟩)
  have hCD : C ⊆ B := image_mono (prod_mono hJD Subset.rfl)
  have hCf : C ⊆ frontier M.space := by
    rw [hfront]
    exact image_mono (fun _ hx => ⟨hx.1, hx.2.symm ▸ ht⟩)
  have hmeet : frontier M.space ∩ B = C := by
    rw [hfront]
    exact hf.image_subcylinder_inter_slice hJD hside.image_top_eq_bottom ht
  have hBint : B \ C ⊆ interior M.space := by
    intro x hx
    by_contra hnot
    exact hx.2 (hmeet.subset ⟨⟨subset_closure (hBsub hx.1), hnot⟩, hx.1⟩)
  have hconn : IsConnected (frontier M.space \ C) := by
    rw [hfront]
    exact hside.isConnected_sdiff_slice hJ.isConnected ht
  have hnon : ¬ (⟨Set.inclusion hCf, continuous_inclusion hCf⟩ :
      C(C, frontier M.space)).Nullhomotopic := by
    intro hn
    let w : C(frontier M.space, f '' (J ×ˢ Icc (0 : ℝ) 1)) := Homeomorph.setCongr hfront
    have hn' := (hn.comp_left (hcore.homeomorph : C(J, C))).comp_right w
    apply hside.not_nullhomotopic_slice hJ hends ht
    convert hn' using 1
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    rfl
  have hnull := (hD.of_isPLHomeomorphOn hslice).nullhomotopic_inclusion hCD hBsub
  obtain ⟨x, hxB, hxnot⟩ := hcap.isConnected_sdiff_image_stdSimplexBoundary.nonempty
  exact ⟨_, hcap, hbd, hJ.of_isPLHomeomorphOn hcore, hBsub, hmeet,
    ⟨x, hxB, fun hxC => hxnot (hbd.symm.subset hxC)⟩,
    hBint, hconn, hCf, hCD.trans hBsub, hnon, hnull⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_disk_in_disk_sdiff_boundary {S D J : Set E}
    (hS : IsPLSphere 2 S) {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D) (hDS : D ⊆ S)
    (hJ : IsPLSphere 1 J) (hJD : J ⊆ D \ r '' stdSimplexBoundary 2) :
    ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ D \ r '' stdSimplexBoundary 2 ∧ q '' stdSimplexBoundary 2 = J := by
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  have hbdD : r '' stdSimplexBoundary 2 ⊆ D := by
    rw [← hr.image_eq]
    exact image_mono fun _ hx => hx.1
  have hbdJ : Disjoint (r '' stdSimplexBoundary 2) J :=
    disjoint_left.mpr fun x hx hy => (hJD hy).2 hx
  obtain ⟨Q, q, hq, hQS, hdis, hqJ⟩ :=
    hS.exists_isPLBall_with_boundary_disjoint_of_isPreconnected
      hr.isPLSphere_image_stdSimplexBoundary.isConnected.isPreconnected
      (hbdD.trans hDS) hJ ((hJD.trans sdiff_subset).trans hDS) hbdJ
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  have hJQ : J ⊆ Q := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun _ hx => hx.1
  have hcover : Q ⊆ D ∪ closure (S \ D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact Or.inl hxD
    · exact Or.inr (subset_closure ⟨hQS hx, hxD⟩)
  have hinter : D ∩ closure (S \ D) = r '' stdSimplexBoundary 2 :=
    hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hr hDS
  have havoid : Q ∩ (D ∩ closure (S \ D)) = ∅ := by
    rw [hinter]
    exact hdis.symm.inter_eq
  have hQD : Q ⊆ D := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hQ.isConnected.isPreconnected
        D (closure (S \ D)) hD.isPolyhedron.isClosed isClosed_closure hcover havoid with h | h
    · exact h
    · obtain ⟨x, hx⟩ := hJ.nonempty
      exact ((hJD hx).2 (hinter.subset ⟨(hJD hx).1, h (hJQ hx)⟩)).elim
  exact ⟨Q, q, hq, fun x hx => ⟨hQD hx, fun hxB => disjoint_left.mp hdis hxB hx⟩, hqJ⟩

theorem IsPLSphere.exists_innermost_subdisk {S D : Set E} (hS : IsPLSphere 2 S)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDS : D ⊆ S) {ι : Type*} [Finite ι] [Nonempty ι] {J : ι → Set E}
    (hJ : ∀ i, IsPLSphere 1 (J i))
    (hJD : ∀ i, J i ⊆ D \ r '' stdSimplexBoundary 2)
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j)) :
    ∃ (i : ι) (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ D \ r '' stdSimplexBoundary 2 ∧ q '' stdSimplexBoundary 2 = J i ∧
      ∀ j, j ≠ i → Disjoint Q (J j) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨Q, q, hq, hQD, hqJ⟩ := hS.exists_disk_in_disk_sdiff_boundary hr hDS (hJ i) (hJD i)
  exact hS.exists_innermost_disk_subset (sdiff_subset.trans hDS) hJ
    (fun j => ((hJD j).trans sdiff_subset).trans hDS) hdisj ⟨i, Q, q, hq, hQD, hqJ⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem frontier_inter_interior_union_subset_inter {X : Type*} [TopologicalSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) :
    frontier A ∩ interior (A ∪ B) ⊆ A ∩ B := by
  rintro x ⟨hxA, hxS⟩
  refine ⟨hA.frontier_subset hxA, ?_⟩
  by_contra hxB
  have hsub : interior (A ∪ B) \ B ⊆ A :=
    fun y hy => (interior_subset hy.1).resolve_right hy.2
  exact hxA.2 (interior_maximal hsub (isOpen_interior.sdiff hB) ⟨hxS, hxB⟩)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem IsCylindricalDiagram.inter_cut_frontier_subset_slices
    {f : E × ℝ → F} {P : Set E} {S K : Set F}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P) (hKS : K ⊆ interior S) :
    K ∩ frontier (f '' (P ×ˢ Icc (0 : ℝ) (1 / 2))) ⊆
      f '' (P ×ˢ {(0 : ℝ)}) ∪ f '' (P ×ˢ {(1 / 2 : ℝ)}) := by
  obtain ⟨A, B, -, -, hA, hB, hAsp, -, hcover, hinter, -⟩ :=
    hf.exists_ball_pair_with_boundary hP (a := 1 / 2) (by norm_num)
  rw [← hAsp, ← hinter]
  intro x hx
  apply frontier_inter_interior_union_subset_inter hA.isPolyhedron.isClosed
    hB.isPolyhedron.isClosed
  exact ⟨hx.2, hcover.symm ▸ hKS hx.1⟩

theorem IsCylindricalDiagram.inter_cut_frontier_nonempty_of_carrier
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)} {P : Set E}
    {S K : Set (EuclideanSpace ℝ (Fin 3))}
    (hf : IsCylindricalDiagram f P S) (hP : IsPLBall 2 P)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) (hK : IsCompact K) (hne : K.Nonempty)
    (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K S) :
    (K ∩ frontier (f '' (P ×ˢ Icc (0 : ℝ) (1 / 2)))).Nonempty := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨A, B, hAfin, -, hA, hB, hAsp, -, hcover, -, -, -, -, h₀A, -⟩ :=
    hf.exists_ball_pair_with_boundary hP (a := 1 / 2) (by norm_num)
  let _ : Finite A.faces := hAfin.to_subtype
  have hSpoly : IsPolyhedron S := hcover ▸ hA.isPolyhedron.union hB.isPolyhedron
  have hu := isPLHomeomorphInto_id_of_isPolyhedron hSpoly
  have htor : IsTopologicalSolidTorus (id '' S) := by
    simpa only [image_id] using hf.isTopologicalSolidTorus_of_eq_ends hP hends
  have hgen' : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K (id '' S) := by
    simpa only [image_id] using hgen
  obtain ⟨x, hxK, hxD⟩ := hu.inter_nonempty_cylindrical_meridian_of_carrier hP hf
    Subset.rfl htor hK hne hgen'
  rw [image_id] at hxD
  have hbd : (boundaryComplex 3 A).space = frontier A.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank (by simp) A
      hA.isCombinatorialManifoldWithBoundary).symm
  exact ⟨x, hxK, hAsp ▸ hbd ▸ h₀A hxD⟩

open Classical in
theorem IsCylindricalDiagram.exists_innermost_cut_disk
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ (boundaryComplex 2 D).space, f (x, 0) = f (x, 1))
    (hdim : Module.finrank ℝ F = 3) {K : Set F} (hKS : K ⊆ interior M.space)
    {ι : Type*} [Finite ι] [Nonempty ι] {J : ι → Set F}
    (hJ : ∀ i, IsPLSphere 1 (J i))
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (htrace : K ∩ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) = ⋃ i, J i) :
    ∃ (i : ι) (Q : Set F) (q : (Fin 3 → ℝ) → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) ∩ interior M.space ∧
      q '' stdSimplexBoundary 2 = J i ∧ Q ∩ K = J i ∧
      ∀ j, j ≠ i → Disjoint Q (J j) := by
  classical
  obtain ⟨A, B, hAfin, -, hA, -, hAsp, -, -, -, hD₀, hD₁, hdis, h₀A, h₁A, -⟩ :=
    hf.exists_ball_pair_with_boundary hD (a := 1 / 2) (by norm_num)
  let _ : Finite A.faces := hAfin.to_subtype
  have hbdA : (boundaryComplex 3 A).space = frontier A.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank hdim A
      hA.isCombinatorialManifoldWithBoundary).symm
  rw [hbdA] at h₀A h₁A
  have hS : IsPLSphere 2 (frontier A.space) := by
    rw [← hbdA]
    exact isPLSphere_boundaryComplex_space_of_isPLBall A hA
  have hJS (i : ι) : J i ⊆ frontier A.space := by
    intro x hx
    rw [hAsp]
    exact (htrace.superset (mem_iUnion.mpr ⟨i, hx⟩)).2
  have hJK (i : ι) : J i ⊆ K :=
    fun _ hx => (htrace.superset (mem_iUnion.mpr ⟨i, hx⟩)).1
  have hplace (i : ι) : J i ⊆ f '' (D.space ×ˢ {(0 : ℝ)}) ∨
      J i ⊆ f '' (D.space ×ˢ {(1 / 2 : ℝ)}) := by
    have hsub := (htrace.superset.trans (hf.inter_cut_frontier_subset_slices hD hKS))
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (hJ i).isConnected.isPreconnected
      _ _ hD₀.isPolyhedron.isClosed hD₁.isPolyhedron.isClosed
      ((subset_iUnion J i).trans hsub)
    rw [hdis.inter_eq, inter_empty]
  have hslice (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (hside : f '' (D.space ×ˢ {t}) ⊆ frontier A.space) {i : ι}
      (hi : J i ⊆ f '' (D.space ×ˢ {t})) :
      ∃ (Q : Set F) (q : (Fin 3 → ℝ) → F),
        IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
        Q ⊆ frontier A.space ∩ interior M.space ∧ q '' stdSimplexBoundary 2 = J i := by
    obtain ⟨r, hr, hrbd, -, -, hmeet, -, hinside, -⟩ :=
      hf.exists_essential_slice_disk D M hD hM hends hdim ht
    have hi' : J i ⊆ f '' (D.space ×ˢ {t}) \ r '' stdSimplexBoundary 2 := by
      intro x hx
      refine ⟨hi hx, ?_⟩
      rw [hrbd]
      intro hxrim
      exact (hmeet.superset hxrim).1.2 (hKS (hJK i hx))
    obtain ⟨Q, q, hq, hQD, hqJ⟩ := hS.exists_disk_in_disk_sdiff_boundary hr hside (hJ i) hi'
    have hQint : Q ⊆ interior M.space := by
      apply (hQD.trans ?_).trans hinside
      rw [hrbd]
    exact ⟨Q, q, hq, fun x hx => ⟨hside (hQD hx).1, hQint hx⟩, hqJ⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hex : ∃ (i : ι) (Q : Set F) (q : (Fin 3 → ℝ) → F),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ frontier A.space ∩ interior M.space ∧ q '' stdSimplexBoundary 2 = J i := by
    rcases hplace i with hi | hi
    · obtain ⟨Q, q, hq⟩ := hslice 0 (by norm_num) h₀A hi
      exact ⟨i, Q, q, hq⟩
    · obtain ⟨Q, q, hq⟩ := hslice (1 / 2) (by norm_num) h₁A hi
      exact ⟨i, Q, q, hq⟩
  obtain ⟨i, Q, q, hq, hQS, hqJ, hQother⟩ :=
    hS.exists_innermost_disk_subset inter_subset_left hJ hJS hdisj hex
  have hJKQ : J i ⊆ Q := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun _ hx => hx.1
  have hQK : Q ∩ K = J i := by
    apply Subset.antisymm
    · rintro x ⟨hxQ, hxK⟩
      have hxtrace : x ∈ ⋃ j, J j := htrace.subset ⟨hxK, hAsp ▸ (hQS hxQ).1⟩
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hxtrace
      by_cases hji : j = i
      · exact hji ▸ hxj
      · exact (disjoint_left.mp (hQother j hji) hxQ hxj).elim
    · exact fun x hx => ⟨hJKQ hx, hJK i hx⟩
  exact ⟨i, Q, q, hq, hAsp ▸ hQS, hqJ, hQK, hQother⟩

open Classical in
theorem IsCylindricalDiagram.exists_innermost_cut_disk_of_carrier
    (D : Geometry.SimplicialComplex ℝ E)
    (M : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : IsCylindricalDiagram f D.space M.space)
    (hends : ∀ x ∈ D.space, f (x, 0) = f (x, 1))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hne : K.Nonempty)
    (hKS : K ⊆ interior M.space) (hgen : DifferentialGeometry.Topology.FundamentalGroup.CarriesFundamentalGroupOnto K M.space)
    {ι : Type*} [Finite ι] {J : ι → Set (EuclideanSpace ℝ (Fin 3))}
    (hJ : ∀ i, IsPLSphere 1 (J i))
    (hdisj : Pairwise fun i j => Disjoint (J i) (J j))
    (htrace : K ∩ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) = ⋃ i, J i) :
    ∃ (i : ι) (Q : Set (EuclideanSpace ℝ (Fin 3)))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q ∧
      Q ⊆ frontier (f '' (D.space ×ˢ Icc (0 : ℝ) (1 / 2))) ∩ interior M.space ∧
      q '' stdSimplexBoundary 2 = J i ∧ Q ∩ K = J i ∧
      ∀ j, j ≠ i → Disjoint Q (J j) := by
  obtain ⟨x, hx⟩ := hf.inter_cut_frontier_nonempty_of_carrier hD hends hK hne hgen
  obtain ⟨i, -⟩ := mem_iUnion.mp (htrace.subset hx)
  let _ : Nonempty ι := ⟨i⟩
  exact hf.exists_innermost_cut_disk D M hD hM
    (fun x hx => hends x (boundaryComplex_space_subset 2 D hx)) (by simp) hKS hJ hdisj htrace

end DifferentialGeometry.Topology.PiecewiseLinear

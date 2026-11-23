/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallPairModel
public import DifferentialGeometry.External.Schoenflies.AccessibleJoin
public import DifferentialGeometry.External.Schoenflies.MatchedArc
public import DifferentialGeometry.External.Schoenflies.PolyArcRealize
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleFourPoints
public import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalArcBall
public import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscutPair
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCrosscutTopology
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section
section ArcComplementAccess

open Set Metric

namespace Schoenflies

theorem PolyArc.polyAccessible_compl_start {n : ℕ} (A : PolyArc n) :
    PolyAccessible A.carrierᶜ (A.vertex 0) := by
  let K := ⋃ i ∈ (Finset.Icc 1 n : Finset ℕ), A.edge i
  have hK : IsCompact K :=
    (Finset.finite_toSet _).isCompact_biUnion fun i _ => A.isCompact_edge (i := i)
  have hpK : A.vertex 0 ∉ K := by
    simp only [K, mem_iUnion, exists_prop, Finset.mem_Icc]
    rintro ⟨i, hi, hx⟩
    exact A.vertex_notMem_edge (by omega) hi.2 (by omega) (by omega) hx
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp hK.isClosed.isOpen_compl _ hpK
  have hnegative (c : ℝ) (hc : c < 0) : A.pt 0 c ∉ A.edge 0 := by
    intro hx
    obtain ⟨d, hd, hcd⟩ := A.mem_edge_iff.mp hx
    rw [A.pt_eq, A.pt_eq, add_right_inj] at hcd
    have hdir : A.tang 0 ≠ 0 := by
      intro hz
      have hh := A.isDirection_tang (i := 0)
      simp [Plane.IsDirection, hz] at hh
    have heq : c = d := (smul_left_injective ℝ hdir) hcd
    linarith [hd.1]
  have havoid (c : ℝ) (hc : c < 0) (hsize : |c| < ε) : A.pt 0 c ∈ A.carrierᶜ := by
    intro hx
    obtain ⟨i, hi, hxi⟩ := A.mem_carrier_iff.mp hx
    by_cases hi0 : i = 0
    · subst i
      exact hnegative c hc hxi
    · have hxball : A.pt 0 c ∈ ball (A.vertex 0) ε := by
        rw [mem_ball, A.dist_pt_vertex]
        exact hsize
      exact hball hxball (mem_iUnion₂.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, hi⟩, hxi⟩)
  have hq := havoid (-ε / 2) (by linarith) (by rw [abs_of_neg (by linarith)]; linarith)
  refine PolyAccessible.of_openSegment hq ?_
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  have heq : a • A.vertex 0 + b • A.pt 0 (-ε / 2) = A.pt 0 (b * (-ε / 2)) := by
    rw [A.pt_eq, A.pt_eq]
    match_scalars <;> nlinarith
  rw [heq]
  apply havoid
  · exact mul_neg_of_pos_of_neg hb (by linarith)
  · rw [abs_of_neg (mul_neg_of_pos_of_neg hb (by linarith))]
    nlinarith

theorem IsArcBetween.polyAccessible_compl_left {A : Set Plane} {a b : Plane}
    (hA : IsArcBetween A a b) (hpoly : IsPolygonal A) : PolyAccessible Aᶜ a := by
  obtain ⟨n, P, hP, hp, -⟩ := isPolyArcCarrier_of_isPolygonal hA hpoly
  simpa only [hP, hp] using P.polyAccessible_compl_start

end Schoenflies
end ArcComplementAccess

section ArcFirstBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLHomeomorphOn.exists_initial_subarc_to_frontier
    {γ : ℝ → E} {P D : Set E} (hγ : IsPLHomeomorphOn γ (Icc 0 1) P)
    (hD : IsClosed D) (h0 : γ 0 ∈ interior D) (h1 : γ 1 ∉ interior D) :
    ∃ (R : Set E) (δ : ℝ → E), IsPLHomeomorphOn δ (Icc 0 1) R ∧
      R ⊆ P ∩ D ∧ δ 0 = γ 0 ∧ δ 1 ∈ frontier D ∧
      R ∩ frontier D = {δ 1} := by
  have hc := hγ.isPiecewiseAffineOn.continuousOn
  have hT : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (interior D)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isOpen_interior.isClosed_compl)
      inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hT.exists_isLeast ⟨1, by norm_num, h1⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1.1 fun heq => ht.2 (heq ▸ h0)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.1.2
  have hbefore : ∀ u ∈ Ico (0 : ℝ) t, γ u ∈ interior D := by
    intro u hu
    by_contra h
    exact hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans ht.1.2⟩, h⟩)
  have hclosed : IsClosed (Icc (0 : ℝ) t ∩ γ ⁻¹' D) :=
    (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc hD
  have hinside : Icc (0 : ℝ) t ⊆ γ ⁻¹' D := by
    have hcl := closure_minimal
      (show Ico (0 : ℝ) t ⊆ Icc 0 t ∩ γ ⁻¹' D from fun u hu =>
        ⟨⟨hu.1, hu.2.le⟩, show γ u ∈ D from interior_subset (hbefore u hu)⟩) hclosed
    rw [closure_Ico ht0.ne] at hcl
    exact hcl.trans inter_subset_right
  have htfr : γ t ∈ frontier D := by
    rw [hD.frontier_eq]
    exact ⟨hinside ⟨ht0.le, le_rfl⟩, ht.2⟩
  let R := γ '' Icc (0 : ℝ) t
  have hR : IsPLHomeomorphOn γ (Icc 0 t) R :=
    hγ.restrict (isPLBall_Icc ht0).isPolyhedron hsub
  obtain ⟨φ, hφ, hφ0, hφ1⟩ :=
    exists_isPLHomeomorphOn_Icc_map_endpoints zero_lt_one ht0
  refine ⟨R, γ ∘ φ, hφ.trans hR, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hγ.bijOn.mapsTo (hsub hu), hinside hu⟩
  · simp only [Function.comp_apply, hφ0]
  · simpa only [Function.comp_apply, hφ1] using htfr
  · simp only [Function.comp_apply, hφ1]
    apply Subset.antisymm
    · rintro _ ⟨⟨u, hu, rfl⟩, hufr⟩
      have hut : u = t := by
        by_contra hne
        exact hufr.2 (hbefore u ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩)
      simp only [hut, mem_singleton_iff]
    · rintro _ rfl
      exact ⟨⟨t, ⟨ht0.le, le_rfl⟩, rfl⟩, htfr⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end ArcFirstBoundary

section HalfArcCrosscut

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem IsPLHomeomorphOn.exists_crosscut_extension_of_boundary_singleton
    {D A : Set Plane} (hD : IsPLBall 2 D) {η : ℝ → Plane}
    (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ frontier D = {η 0}) :
    ∃ (Q R : Set Plane) (γ : ℝ → Plane),
      IsPLHomeomorphOn γ (Icc 0 1) Q ∧ Q = A ∪ R ∧ Q ⊆ D ∧
      A ∩ R = {η 1} ∧ γ 0 = η 0 ∧ γ (1 / 2) = η 1 ∧
      γ '' Icc (0 : ℝ) (1 / 2) = A ∧ Q ∩ frontier D = {γ 0, γ 1} := by
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hη
  have harc : Schoenflies.IsArcBetween A (η 0) (η 1) :=
    ⟨η, hη.isPiecewiseAffineOn.continuousOn, hη.bijOn.injOn, hη.image_eq, rfl, rfl⟩
  have hη0 : η 0 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have hη1 : η 1 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have h1int : η 1 ∈ interior D := by
    apply (mem_interior_iff_notMem_frontier (hAD hη1)).mpr
    intro hfr
    exact harc.ne (hmeet.subset ⟨hη1, hfr⟩).symm
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem D).mp hD.isPolyhedron.isCompact.ne_univ
  have hzA : z ∉ A := fun h => hz (hAD h)
  have h1z : η 1 ≠ z := fun heq => hz (heq ▸ hAD hη1)
  obtain ⟨P, hPpoly, hParc, hPavoid⟩ := Schoenflies.exists_simple_arc_of_polyAccessible
    hA.isPolyhedron.isClosed.isOpen_compl (Schoenflies.arc_complement harc.isArc).isPreconnected
    h1z (harc.reverse.polyAccessible_compl_left (isPolygonal_of_isPLBall_one hA))
    (Schoenflies.polyAccessible_of_mem hzA)
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween
    (isPLBall_one_of_isArcBetween_of_isPolygonal hParc hPpoly) hParc
  obtain ⟨R, α, hα, hRPD, hα0, hα1, hRfr⟩ := hδ.exists_initial_subarc_to_frontier
    hD.isPolyhedron.isClosed (hδ0.symm ▸ h1int)
    (by rw [hδ1]; exact fun h => hz (interior_subset h))
  have hαstart : α 0 = η 1 := hα0.trans hδ0
  have hAR : A ∩ R = {η 1} := by
    apply Subset.antisymm
    · rintro x ⟨hxA, hxR⟩
      by_contra hx1
      have hxz : x ≠ z := fun heq => hzA (heq ▸ hxA)
      exact hPavoid ⟨(hRPD hxR).1, by simp only [mem_insert_iff, mem_singleton_iff]; tauto⟩ hxA
    · rintro _ rfl
      exact ⟨hη1, hαstart ▸ hα.bijOn.mapsTo (by norm_num)⟩
  obtain ⟨γ, hγ, hγ0, hγmid, hγ1⟩ :=
    exists_isPLHomeomorphOn_Icc_concat hη hα hαstart hAR
  refine ⟨A ∪ R, R, γ, hγ, rfl, union_subset hAD (hRPD.trans inter_subset_right),
    hAR, hγ0, hγmid, ?_, ?_⟩
  · have hγarc : Schoenflies.IsArcBetween (A ∪ R) (γ 0) (γ 1) :=
      ⟨γ, hγ.isPiecewiseAffineOn.continuousOn, hγ.bijOn.injOn, hγ.image_eq, rfl, rfl⟩
    have hprefix : Schoenflies.IsArcBetween (γ '' Icc (0 : ℝ) (1 / 2)) (η 0) (η 1) := by
      simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), hγ0, hγmid] using
        Schoenflies.isArcBetween_subarc_of_injOn_I hγ.isPiecewiseAffineOn.continuousOn
          hγ.bijOn.injOn (by norm_num : (0 : ℝ) ∈ Icc 0 1)
          (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1) (by norm_num : (0 : ℝ) ≠ 1 / 2)
    exact (harc.eq_of_subset_arc hprefix hγarc subset_union_left
      ((image_mono (Icc_subset_Icc le_rfl (by norm_num))).trans hγ.image_eq.subset)).symm
  · rw [union_inter_distrib_right, hmeet, hRfr, hγ0, hγ1]
    rfl

end DifferentialGeometry.Topology.PiecewiseLinear
end HalfArcCrosscut

section HalfArcRectangle

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_rectangle_of_boundary_singleton
    {D A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0}) :
    ∃ g : ℝ × ℝ → E,
      IsPLHomeomorphOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) D ∧
      g (0, 0) = η 0 ∧ g (1 / 2, 0) = η 1 ∧
      g '' (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) = A := by
  classical
  obtain ⟨P, ρ, hP, hρ, hρbd⟩ := hr.exists_planarModel
  let σ := Function.invFunOn ρ P
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hη
  let A' := σ '' A
  have hη' : IsPLHomeomorphOn (σ ∘ η) (Icc 0 1) A' :=
    hη.trans (hρ.symm.restrict hA.isPolyhedron hAD)
  have hA'P : A' ⊆ P := (image_mono hAD).trans hρ.symm.image_eq.subset
  have hbdD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hσbd : σ '' (r '' stdSimplexBoundary 2) = frontier P := by
    rw [← hρbd, image_image]
    exact (show EqOn (σ ∘ ρ) id (frontier P) from fun x hx =>
      hρ.bijOn.invOn_invFunOn.1 (hP.isPolyhedron.isClosed.frontier_subset hx)).image_eq.trans
        (image_id _)
  have hmeet' : A' ∩ frontier P = {(σ ∘ η) 0} := by
    rw [← hσbd, ← hρ.symm.bijOn.injOn.image_inter hAD hbdD, hmeet, image_singleton]
    rfl
  obtain ⟨Q, R, γ, hγ, -, hQP, -, hγ0, hγmid, hγA, hγbd⟩ :=
    hη'.exists_crosscut_extension_of_boundary_singleton hP hA'P hmeet'
  obtain ⟨p, hp⟩ := hP
  have hγbd' : Q ∩ (p '' stdSimplexBoundary 2) = {γ 0, γ 1} := by
    rw [hp.image_stdSimplexBoundary]
    exact hγbd
  obtain ⟨f, hf, hfγ⟩ :=
    exists_isPLHomeomorphOn_rectangle_eq_on_crosscut hp hγ hQP hγbd'
  have hη0 : η 0 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have hη1 : η 1 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have hinv : ∀ x ∈ A, ρ (σ x) = x := fun x hx => hρ.bijOn.invOn_invFunOn.2 (hAD hx)
  have hback : ρ '' A' = A := by
    rw [show A' = σ '' A from rfl, image_image]
    exact (show EqOn (ρ ∘ σ) id A from hinv).image_eq.trans (image_id _)
  have hfA : f '' (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) = A' := by
    have heq : EqOn f (γ ∘ Prod.fst) (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) := by
      rintro ⟨x, t⟩ ⟨hx, rfl⟩
      exact hfγ x ⟨hx.1, hx.2.trans (by norm_num)⟩
    rw [heq.image_eq, image_comp, fst_image_prod _ (singleton_nonempty _), hγA]
  refine ⟨ρ ∘ f, hf.trans hρ, ?_, ?_, ?_⟩
  · change ρ (f (0, 0)) = η 0
    rw [hfγ 0 (by norm_num), hγ0]
    exact hinv _ hη0
  · change ρ (f (1 / 2, 0)) = η 1
    rw [hfγ (1 / 2) (by norm_num), hγmid]
    exact hinv _ hη1
  · rw [image_comp, hfA, hback]

end DifferentialGeometry.Topology.PiecewiseLinear
end HalfArcRectangle

section HalfArcDiskPair

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_disk_arc_pair_of_boundary_singleton
    {D A : Set E} {D' A' : Set F}
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0})
    {r' : (Fin 3 → ℝ) → F} (hr' : IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D')
    {η' : ℝ → F} (hη' : IsPLHomeomorphOn η' (Icc 0 1) A') (hAD' : A' ⊆ D')
    (hmeet' : A' ∩ (r' '' stdSimplexBoundary 2) = {η' 0}) :
    ∃ f : E → F, IsPLHomeomorphOn f D D' ∧ f '' A = A' ∧
      f (η 0) = η' 0 ∧ f (η 1) = η' 1 := by
  obtain ⟨g, hg, hg0, hg1, hgA⟩ :=
    exists_isPLHomeomorphOn_rectangle_of_boundary_singleton hr hη hAD hmeet
  obtain ⟨g', hg', hg0', hg1', hgA'⟩ :=
    exists_isPLHomeomorphOn_rectangle_of_boundary_singleton hr' hη' hAD' hmeet'
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let v := Function.invFunOn g P
  have hleft : ∀ z ∈ P, v (g z) = z := fun _ hz => hg.bijOn.invOn_invFunOn.1 hz
  have hAinv : v '' A = Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)} := by
    rw [← hgA, image_image]
    exact (show EqOn (v ∘ g) id (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) from
      fun z hz => hleft z ⟨⟨hz.1.1, hz.1.2.trans (by norm_num)⟩,
        by rw [show z.2 = 0 from hz.2]; norm_num⟩).image_eq.trans (image_id _)
  refine ⟨g' ∘ v, hg.symm.trans hg', ?_, ?_, ?_⟩
  · rw [image_comp, hAinv, hgA']
  · change g' (v (η 0)) = η' 0
    rw [← hg0, hleft (0, 0) (by norm_num [P]), hg0']
  · change g' (v (η 1)) = η' 1
    rw [← hg1, hleft (1 / 2, 0) (by norm_num [P]), hg1']

end DifferentialGeometry.Topology.PiecewiseLinear
end HalfArcDiskPair

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_cone_disk_arc_pair_of_boundary_singleton
    {p : E} {q : F} {L : Geometry.SimplicialComplex ℝ E}
    {L' : Geometry.SimplicialComplex ℝ F} [Finite L.faces] [Finite L'.faces]
    (hL : IsConeBase p L) (hL' : IsConeBase q L')
    (hS : IsPLSphere 2 L.space) (hS' : IsPLSphere 2 L'.space)
    {D A : Set E} {D' A' : Set F} (hDL : D ⊆ L.space) (hDL' : D' ⊆ L'.space)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0})
    {r' : (Fin 3 → ℝ) → F} (hr' : IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D')
    {η' : ℝ → F} (hη' : IsPLHomeomorphOn η' (Icc 0 1) A') (hAD' : A' ⊆ D')
    (hmeet' : A' ∩ (r' '' stdSimplexBoundary 2) = {η' 0}) :
    ∃ G : E → F, IsPLHomeomorphOn G (coneSet p L.space) (coneSet q L'.space) ∧
      G p = q ∧ G '' coneSet p D = coneSet q D' ∧
      G '' coneSet p (r '' stdSimplexBoundary 2) =
        coneSet q (r' '' stdSimplexBoundary 2) ∧
      G '' coneSet p A = coneSet q A' ∧
      G '' segment ℝ p (η 0) = segment ℝ q (η' 0) ∧
      G '' segment ℝ p (η 1) = segment ℝ q (η' 1) := by
  classical
  obtain ⟨f, hf, hfA, hf0, hf1⟩ :=
    exists_isPLHomeomorphOn_disk_arc_pair_of_boundary_singleton
      hr hη hAD hmeet hr' hη' hAD' hmeet'
  obtain ⟨g, hg, hgf⟩ :=
    exists_isPLHomeomorphOn_eqOn_disk_of_isPLSphere_two hS hS' ⟨r, hr⟩ hDL hf hDL'
  have hgD : g '' D = D' := hgf.image_eq.trans hf.image_eq
  have hbdD : r '' stdSimplexBoundary 2 ⊆ D :=
    image_subset_iff.mpr fun _ hz => hr.bijOn.mapsTo hz.1
  have hfbd : f '' (r '' stdSimplexBoundary 2) = r' '' stdSimplexBoundary 2 := by
    rw [← image_comp]
    exact (hr.trans hf).image_stdSimplexBoundary_congr hr'
  have hgbd : g '' (r '' stdSimplexBoundary 2) = r' '' stdSimplexBoundary 2 :=
    (hgf.mono hbdD).image_eq.trans hfbd
  have hgA : g '' A = A' := (hgf.mono hAD).image_eq.trans hfA
  have hη0 : η 0 ∈ D := hAD (hη.bijOn.mapsTo (by norm_num))
  have hη1 : η 1 ∈ D := hAD (hη.bijOn.mapsTo (by norm_num))
  have hg0 : g (η 0) = η' 0 := (hgf hη0).trans hf0
  have hg1 : g (η 1) = η' 1 := (hgf hη1).trans hf1
  obtain ⟨G, hG, -, hGp, -, hpair⟩ := exists_isPLHomeomorphOn_coneComplex_pair hL hL' hg
  rw [coneComplex_space_eq_coneSet hL, coneComplex_space_eq_coneSet hL'] at hG
  have hsegment (z : E) (hz : z ∈ L.space) :
      G '' segment ℝ p z = segment ℝ q (g z) := by
    have h := hpair {z} (singleton_subset_iff.mpr hz)
    rw [image_singleton, coneSet_eq_iUnion_segment (singleton_nonempty z),
      coneSet_eq_iUnion_segment (singleton_nonempty (g z)), biUnion_singleton,
      biUnion_singleton] at h
    exact h
  refine ⟨G, hG, hGp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair D hDL, hgD]
  · rw [hpair _ (hbdD.trans hDL), hgbd]
  · rw [hpair A (hAD.trans hDL), hgA]
  · rw [hsegment (η 0) (hDL hη0), hg0]
  · rw [hsegment (η 1) (hDL hη1), hg1]

end DifferentialGeometry.Topology.PiecewiseLinear

/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.MetricSpace.Thickening
public import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
public import DifferentialGeometry.Topology.Homology.HurewiczOne
public import DifferentialGeometry.Topology.PiecewiseLinear.FaceBallVocabulary
public import DifferentialGeometry.Topology.Simplex.NormedBall

@[expose] public section

section FirstHomologyCarrying

open Set CategoryTheory

universe u

namespace DifferentialGeometry.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

noncomputable def integralOneCycleClass (c : integralSingularCycles 0 X) :
    integralSingularHomology 1 X :=
  (integralSingularHomologyCycleEquiv 0 X).symm (Submodule.Quotient.mk c)

theorem integralOneCycleClass_surjective :
    Function.Surjective (integralOneCycleClass (X := X)) := by
  intro a
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (integralSingularHomologyCycleEquiv 0 X a)
  exact ⟨c, by rw [integralOneCycleClass, hc, AddEquiv.symm_apply_apply]⟩

theorem integralOneCycleClass_eq_iff (c d : integralSingularCycles 0 X) :
    integralOneCycleClass c = integralOneCycleClass d ↔
      ∃ b : (integralSingularChains X).X 2, (integralSingularChains X).d 2 1 b = c.val - d.val := by
  rw [integralOneCycleClass, integralOneCycleClass,
    (integralSingularHomologyCycleEquiv 0 X).symm.injective.eq_iff, Submodule.Quotient.eq]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext hb⟩

theorem mem_ker_sc_one_of_mem_integralSingularCycles (c : integralSingularCycles 0 X) :
    c.val ∈ LinearMap.ker ((integralSingularChains X).sc 1).g.hom := by
  change (integralSingularChains X).d 1 ((ComplexShape.down ℕ).next 1) c.val = 0
  rw [ChainComplex.next_nat_succ 0]
  exact c.property

theorem integralOneCycleClass_eq_moduleHomologyClass (c : integralSingularCycles 0 X) :
    integralOneCycleClass c = moduleHomologyClass ((integralSingularChains X).sc 1)
      ⟨c.val, mem_ker_sc_one_of_mem_integralSingularCycles c⟩ := by
  apply (integralSingularHomologyCycleEquiv 0 X).injective
  rw [integralOneCycleClass, AddEquiv.apply_symm_apply]
  change _ = ((integralSingularChains X).sc' (0 + 2) (0 + 1) 0).moduleCatHomologyIso.hom
    (ShortComplex.homologyMap ((integralSingularChains X).isoSc' (0 + 2) (0 + 1) 0
      (by simp) (by simp)).hom (moduleHomologyClass _ _))
  rw [moduleHomologyClass_map, moduleHomologyClass_quotient]
  rfl

theorem integralSingularChainMap_mem_integralSingularCycles (f : C(X, Y))
    (c : integralSingularCycles 0 X) :
    (integralSingularChainMap f).f 1 c.val ∈ integralSingularCycles 0 Y := by
  rw [LinearMap.mem_ker]
  change (integralSingularChains Y).d (0 + 1) 0 ((integralSingularChainMap f).f (0 + 1) c.val) = 0
  rw [← integralSingularChainMap_boundary 0 f c.val,
    show (integralSingularChains X).d (0 + 1) 0 c.val = 0 from c.property, map_zero]

theorem integralOneCycleClass_map (f : C(X, Y)) (c : integralSingularCycles 0 X)
    (d : integralSingularCycles 0 Y) (h : (integralSingularChainMap f).f 1 c.val = d.val) :
    integralSingularHomologyMap 1 f (integralOneCycleClass c) = integralOneCycleClass d := by
  rw [integralOneCycleClass_eq_moduleHomologyClass, integralOneCycleClass_eq_moduleHomologyClass]
  refine (moduleHomologyClass_map
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) 1).map
      (integralSingularChainMap f)) _).trans ?_
  congr 1
  exact Subtype.ext h

theorem integralPathChain_map (f : C(X, Y)) {x y : X} (p : Path x y) :
    (integralSingularChainMap f).f 1 (integralPathChain p) =
      integralPathChain (p.map f.continuous) := by
  unfold integralPathChain
  rw [integralSimplexChain_map]
  congr 1

theorem hurewiczOne_map (f : C(X, Y)) (x : X) (γ : FundamentalGroup X x) :
    (hurewiczOne (f x) (FundamentalGroup.map f x γ)).toAdd =
      integralSingularHomologyMap 1 f (hurewiczOne x γ).toAdd := by
  induction γ using Path.Homotopic.Quotient.ind with
  | mk p =>
    change integralLoopHomologyClass (p.map f.continuous) =
      integralSingularHomologyMap 1 f (integralLoopHomologyClass p)
    exact (integralOneCycleClass_map f (integralLoopCycle p)
      (integralLoopCycle (p.map f.continuous)) (integralPathChain_map f p)).symm

theorem integralLoopHomologyClass_map (f : C(X, Y)) {x : X} (p : Path x x) :
    integralSingularHomologyMap 1 f (integralLoopHomologyClass p) =
      integralLoopHomologyClass (p.map f.continuous) := by
  simpa only [FundamentalGroup.map_apply, ← Path.Homotopic.Quotient.mk_map p f,
    hurewiczOne_apply] using (hurewiczOne_map f x (Path.Homotopic.Quotient.mk p)).symm

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Carrying

variable {Y : Type u} [TopologicalSpace Y]

theorem CarriesFundamentalGroupOnto.carriesFirstHomologyOnto {J T : Set Y}
    (h : CarriesFundamentalGroupOnto J T) (hJ : J.Nonempty) (hT : IsPathConnected T) :
    CarriesFirstHomologyOnto J T := by
  refine ⟨h.1, fun hJT a => ?_⟩
  obtain ⟨j, hj⟩ := hJ
  have : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp hT
  obtain ⟨γ, hγ⟩ := hurewiczOne_surjective
    ((⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T)) ⟨j, hj⟩) (Multiplicative.ofAdd a)
  obtain ⟨β, rfl⟩ := h.2 hJT ⟨j, hj⟩ γ
  refine ⟨(hurewiczOne (⟨j, hj⟩ : J) β).toAdd, ?_⟩
  rw [← hurewiczOne_map, hγ]
  rfl

theorem CarriesFirstHomologyOnto.mono {J J' T : Set Y} (h : CarriesFirstHomologyOnto J T)
    (hJJ' : J ⊆ J') (hJ'T : J' ⊆ T) : CarriesFirstHomologyOnto J' T := by
  refine ⟨hJ'T, fun hsub t => ?_⟩
  obtain ⟨s, hs⟩ := h.2 h.1 t
  refine ⟨integralSingularHomologyMap 1 ⟨inclusion hJJ', continuous_inclusion hJJ'⟩ s, ?_⟩
  rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp]
  exact hs

theorem CarriesFirstHomologyOnto.of_homotopic {S S' T : Set Y}
    (h : CarriesFirstHomologyOnto S T) (hS'T : S' ⊆ T) (g : C(S, S'))
    (hg : ContinuousMap.Homotopic (⟨inclusion h.1, continuous_inclusion h.1⟩ : C(S, T))
      ((⟨inclusion hS'T, continuous_inclusion hS'T⟩ : C(S', T)).comp g)) :
    CarriesFirstHomologyOnto S' T := by
  refine ⟨hS'T, fun hsub t => ?_⟩
  obtain ⟨s, hs⟩ := h.2 h.1 t
  refine ⟨integralSingularHomologyMap 1 g s, ?_⟩
  have hmap := congrArg (fun F => F s) (integralSingularHomologyMap_homotopic 1 hg)
  rw [integralSingularHomologyMap_comp] at hmap
  exact hmap.symm.trans hs

theorem integralSingularChainMap_inclusion_apply {J T : Set Y} (hJT : J ⊆ T) (n : ℕ)
    (c : (integralSingularChains J).X n) :
    (integralSingularChainMap (singularSubspaceInclusion T)).f n
      ((integralSingularChainMap ⟨inclusion hJT, continuous_inclusion hJT⟩).f n c) =
    (integralSingularChainMap (singularSubspaceInclusion J)).f n c :=
  (congrArg (fun φ : integralSingularChains J ⟶ integralSingularChains Y => φ.f n c)
    (integralSingularChainMap_comp (⟨inclusion hJT, continuous_inclusion hJT⟩ : C(J, T))
      (singularSubspaceInclusion T))).symm

theorem integralSingularChains_d_eq_zero_of_inclusion {Z : Set Y}
    {c : (integralSingularChains Z).X 1}
    (h : (integralSingularChains Y).d 1 0
      ((integralSingularChainMap (singularSubspaceInclusion Z)).f 1 c) = 0) :
    (integralSingularChains Z).d 1 0 c = 0 := by
  apply integralSingularChainInclusion_injective 0 Z
  exact (integralSingularChainMap_boundary 0 (singularSubspaceInclusion Z) c).trans
    (h.trans (map_zero _).symm)

theorem integralSingularChains_d_inclusion_eq_zero {Z : Set Y}
    {c : (integralSingularChains Z).X 1} (h : (integralSingularChains Z).d 1 0 c = 0) :
    (integralSingularChains Y).d 1 0
      ((integralSingularChainMap (singularSubspaceInclusion Z)).f 1 c) = 0 :=
  (integralSingularChainMap_boundary 0 (singularSubspaceInclusion Z) c).symm.trans
    ((congrArg (fun x => (integralSingularChainMap (singularSubspaceInclusion Z)).f 0 x) h).trans
      (map_zero _))

theorem CarriesFirstHomologyOnto.exists_cycle {J T : Set Y} (h : CarriesFirstHomologyOnto J T)
    {z : (integralSingularChains Y).X 1} (hz : z ∈ integralSingularChainsIn 1 T)
    (hzc : (integralSingularChains Y).d 1 0 z = 0) :
    ∃ w ∈ integralSingularChainsIn 1 J, (integralSingularChains Y).d 1 0 w = 0 ∧
      ∃ b ∈ integralSingularChainsIn 2 T, (integralSingularChains Y).d 2 1 b = z - w := by
  rw [integralSingularChainsIn_eq_range] at hz
  obtain ⟨z', rfl⟩ := hz
  have hz' : z' ∈ integralSingularCycles 0 T :=
    LinearMap.mem_ker.mpr (integralSingularChains_d_eq_zero_of_inclusion hzc)
  obtain ⟨s, hs⟩ := h.2 h.1 (integralOneCycleClass ⟨z', hz'⟩)
  obtain ⟨w', rfl⟩ := integralOneCycleClass_surjective s
  rw [integralOneCycleClass_map _ w' ⟨_, integralSingularChainMap_mem_integralSingularCycles
    ⟨inclusion h.1, continuous_inclusion h.1⟩ w'⟩ rfl, integralOneCycleClass_eq_iff] at hs
  obtain ⟨b', hb'⟩ := hs
  refine ⟨(integralSingularChainMap (singularSubspaceInclusion J)).f 1 w'.val, ?_,
    integralSingularChains_d_inclusion_eq_zero w'.property,
    -(integralSingularChainMap (singularSubspaceInclusion T)).f 2 b', ?_, ?_⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨w'.val, rfl⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨-b', map_neg _ b'⟩
  · have hd : (integralSingularChainMap (singularSubspaceInclusion T)).f 1
        ((integralSingularChains T).d 2 1 b') = (integralSingularChains Y).d 2 1
          ((integralSingularChainMap (singularSubspaceInclusion T)).f 2 b') :=
      integralSingularChainMap_boundary 1 _ b'
    have hmap := congrArg (fun x => (integralSingularChainMap (singularSubspaceInclusion T)).f 1 x)
      hb'
    simp only at hmap
    rw [map_sub, integralSingularChainMap_inclusion_apply, hd] at hmap
    rw [map_neg, hmap]
    abel

theorem carriesFirstHomologyOnto_of_forall_cycle {J T : Set Y} (hJT : J ⊆ T)
    (h : ∀ z ∈ integralSingularChainsIn 1 T, (integralSingularChains Y).d 1 0 z = 0 →
      ∃ w ∈ integralSingularChainsIn 1 J, (integralSingularChains Y).d 1 0 w = 0 ∧
        ∃ b ∈ integralSingularChainsIn 2 T, (integralSingularChains Y).d 2 1 b = z - w) :
    CarriesFirstHomologyOnto J T := by
  refine ⟨hJT, fun hsub t => ?_⟩
  obtain ⟨z', rfl⟩ := integralOneCycleClass_surjective t
  have hzT : (integralSingularChainMap (singularSubspaceInclusion T)).f 1 z'.val ∈
      integralSingularChainsIn 1 T := by
    rw [integralSingularChainsIn_eq_range]
    exact ⟨z'.val, rfl⟩
  obtain ⟨w, hw, hwc, b, hb, hbd⟩ := h _ hzT (integralSingularChains_d_inclusion_eq_zero
    z'.property)
  rw [integralSingularChainsIn_eq_range] at hw hb
  obtain ⟨w', rfl⟩ := hw
  obtain ⟨b', rfl⟩ := hb
  have hw' : w' ∈ integralSingularCycles 0 J :=
    LinearMap.mem_ker.mpr (integralSingularChains_d_eq_zero_of_inclusion hwc)
  refine ⟨integralOneCycleClass ⟨w', hw'⟩, ?_⟩
  rw [integralOneCycleClass_map _ ⟨w', hw'⟩ ⟨_, integralSingularChainMap_mem_integralSingularCycles
    ⟨inclusion hsub, continuous_inclusion hsub⟩ ⟨w', hw'⟩⟩ rfl, integralOneCycleClass_eq_iff]
  refine ⟨-b', integralSingularChainInclusion_injective 1 T ?_⟩
  have hd : (integralSingularChainMap (singularSubspaceInclusion T)).f 1
      ((integralSingularChains T).d 2 1 b') = (integralSingularChains Y).d 2 1
        ((integralSingularChainMap (singularSubspaceInclusion T)).f 2 b') :=
    integralSingularChainMap_boundary 1 _ b'
  rw [map_neg, map_neg, hd, hbd, map_sub, integralSingularChainMap_inclusion_apply]
  abel

theorem exists_boundary_of_subsingleton_integralSingularHomology {Z : Set Y}
    (hZ : Subsingleton (integralSingularHomology 1 Z)) {z : (integralSingularChains Y).X 1}
    (hz : z ∈ integralSingularChainsIn 1 Z) (hzc : (integralSingularChains Y).d 1 0 z = 0) :
    ∃ b ∈ integralSingularChainsIn 2 Z, (integralSingularChains Y).d 2 1 b = z := by
  rw [integralSingularChainsIn_eq_range] at hz
  obtain ⟨z', rfl⟩ := hz
  obtain ⟨b', hb'⟩ := (integralSingularHomology_vanishing_iff 0 Z).mp hZ z'
    (integralSingularChains_d_eq_zero_of_inclusion hzc)
  refine ⟨(integralSingularChainMap (singularSubspaceInclusion Z)).f 2 b', ?_, ?_⟩
  · rw [integralSingularChainsIn_eq_range]
    exact ⟨b', rfl⟩
  · exact (integralSingularChainMap_boundary 1 (singularSubspaceInclusion Z) b').symm.trans
      (congrArg (fun x => (integralSingularChainMap (singularSubspaceInclusion Z)).f 1 x) hb')

end Carrying

section MayerVietoris

variable {X : Type u} [TopologicalSpace X]

theorem exists_boundary_sub_mem_integralSingularChainsIn_inter {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hcover : A ∪ B = univ) {z : (integralSingularChains X).X 1}
    (hz : z ∈ integralSingularChainsIn 1 A) (hzc : (integralSingularChains X).d 1 0 z = 0)
    {b : (integralSingularChains X).X 2} (hb : (integralSingularChains X).d 2 1 b = z) :
    ∃ w ∈ integralSingularChainsIn 1 (A ∩ B), (integralSingularChains X).d 1 0 w = 0 ∧
      ∃ a ∈ integralSingularChainsIn 2 A, (integralSingularChains X).d 2 1 a = z - w := by
  have hU : ∀ i, IsOpen (twoSetCover A B i) := by
    intro i
    cases i
    · simpa [twoSetCover] using hA
    · simpa [twoSetCover] using hB
  have hcov : ∀ x, ∃ i, x ∈ twoSetCover A B i := by
    intro x
    have hx : x ∈ A ∪ B := hcover ▸ mem_univ x
    rcases hx with hx | hx
    · exact ⟨false, by simpa [twoSetCover] using hx⟩
    · exact ⟨true, by simpa [twoSetCover] using hx⟩
  have hsmall : z ∈ integralSingularSmallChains 1 (twoSetCover A B) := by
    rw [integralSingularTwoSetSmallChains_eq]
    exact Submodule.mem_sup_left hz
  obtain ⟨c, hc, hcz⟩ :=
    exists_small_boundary_of_boundary 0 (twoSetCover A B) hU hcov z hsmall hzc b hb
  rw [integralSingularTwoSetSmallChains_eq, Submodule.mem_sup] at hc
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := hc
  have hsplit : (integralSingularChains X).d 2 1 c₂ = z - (integralSingularChains X).d 2 1 c₁ := by
    rw [← hcz, map_add]
    abel
  refine ⟨(integralSingularChains X).d 2 1 c₂, ?_, ?_, c₁, hc₁, ?_⟩
  · rw [integralSingularChainsIn_inter]
    refine ⟨?_, integralSingularChainsIn_boundary 1 B hc₂⟩
    rw [hsplit]
    exact Submodule.sub_mem _ hz (integralSingularChainsIn_boundary 1 A hc₁)
  · exact congrArg (fun f : (integralSingularChains X).X 2 ⟶ (integralSingularChains X).X 0 =>
      f c₂) ((integralSingularChains X).d_comp_d 2 1 0)
  · rw [hsplit]
    abel

end MayerVietoris

section Transfer

variable {Y : Type u} [TopologicalSpace Y]

theorem CarriesFirstHomologyOnto.of_mayerVietoris {P Z A B T : Set Y}
    (hP : CarriesFirstHomologyOnto P T) (hA : IsOpen A) (hB : IsOpen B) (hZAB : Z ⊆ A ∪ B)
    (hZ : Subsingleton (integralSingularHomology 1 Z)) (hPZA : P ⊆ Z ∩ A)
    (hZAT : Z ∩ A ⊆ T) : CarriesFirstHomologyOnto (Z ∩ A ∩ B) T := by
  refine carriesFirstHomologyOnto_of_forall_cycle (inter_subset_left.trans hZAT)
    fun t ht htc => ?_
  obtain ⟨w₀, hw₀, hw₀c, b₀, hb₀, hb₀d⟩ := hP.exists_cycle ht htc
  have hw₀Z : w₀ ∈ integralSingularChainsIn 1 Z :=
    integralSingularChainsIn_mono 1 (hPZA.trans inter_subset_left) hw₀
  obtain ⟨b₁, hb₁, hb₁d⟩ := exists_boundary_of_subsingleton_integralSingularHomology hZ hw₀Z hw₀c
  rw [integralSingularChainsIn_eq_range] at hb₁
  obtain ⟨b₁', rfl⟩ := hb₁
  have hw₀Z' := hw₀Z
  rw [integralSingularChainsIn_eq_range] at hw₀Z'
  obtain ⟨w₀', hw₀'⟩ := hw₀Z'
  change (integralSingularChainMap (singularSubspaceInclusion Z)).f 1 w₀' = w₀ at hw₀'
  have hw₀'A : w₀' ∈ integralSingularChainsIn 1 (subspaceIntersection A Z) := by
    rw [integralSingularChainsIn_subspace_iff, hw₀']
    exact integralSingularChainsIn_mono 1 (hPZA.trans inter_subset_right) hw₀
  have hw₀'c : (integralSingularChains Z).d 1 0 w₀' = 0 :=
    integralSingularChains_d_eq_zero_of_inclusion (by rw [hw₀']; exact hw₀c)
  have hb₁' : (integralSingularChains Z).d 2 1 b₁' = w₀' := by
    apply integralSingularChainInclusion_injective 1 Z
    exact (integralSingularChainMap_boundary 1 (singularSubspaceInclusion Z) b₁').trans
      (hb₁d.trans hw₀'.symm)
  have hAZ : IsOpen (subspaceIntersection A Z) := hA.preimage continuous_subtype_val
  have hBZ : IsOpen (subspaceIntersection B Z) := hB.preimage continuous_subtype_val
  have hcov : subspaceIntersection A Z ∪ subspaceIntersection B Z = univ := by
    apply eq_univ_of_forall
    intro x
    exact hZAB x.property
  obtain ⟨w', hw', hw'c, a', ha', ha'd⟩ :=
    exists_boundary_sub_mem_integralSingularChainsIn_inter hAZ hBZ hcov hw₀'A hw₀'c hb₁'
  have hrange : ∀ {n : ℕ} (c : (integralSingularChains Z).X n),
      (integralSingularChainMap (singularSubspaceInclusion Z)).f n c ∈
        integralSingularChainsIn n Z := by
    intro n c
    rw [integralSingularChainsIn_eq_range]
    exact ⟨c, rfl⟩
  refine ⟨(integralSingularChainMap (singularSubspaceInclusion Z)).f 1 w', ?_,
    integralSingularChains_d_inclusion_eq_zero hw'c,
    b₀ + (integralSingularChainMap (singularSubspaceInclusion Z)).f 2 a', ?_, ?_⟩
  · have hAB : (integralSingularChainMap (singularSubspaceInclusion Z)).f 1 w' ∈
        integralSingularChainsIn 1 (A ∩ B) :=
      (integralSingularChainsIn_subspace_iff 1 (A ∩ B) Z w').mp hw'
    rw [inter_assoc, integralSingularChainsIn_inter]
    exact ⟨hrange w', hAB⟩
  · refine Submodule.add_mem _ hb₀ (integralSingularChainsIn_mono 2 hZAT ?_)
    rw [integralSingularChainsIn_inter]
    exact ⟨hrange a', (integralSingularChainsIn_subspace_iff 2 A Z a').mp ha'⟩
  · have hd : (integralSingularChainMap (singularSubspaceInclusion Z)).f 1
        ((integralSingularChains Z).d 2 1 a') = (integralSingularChains Y).d 2 1
          ((integralSingularChainMap (singularSubspaceInclusion Z)).f 2 a') :=
      integralSingularChainMap_boundary 1 _ a'
    have hmap := congrArg (fun x => (integralSingularChainMap (singularSubspaceInclusion Z)).f 1 x)
      ha'd
    simp only at hmap
    rw [map_sub, hw₀', hd] at hmap
    rw [map_add, hb₀d, hmap]
    abel

end Transfer

end DifferentialGeometry.Topology.PiecewiseLinear
end FirstHomologyCarrying

section CellTraceFirstHomology

open Set Metric DifferentialGeometry.Simplex

universe u

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Cell

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.exists_homeomorph {d : ℕ} {S B : Set M} (h : IsPLCellOn d S B) :
    ∃ Φ : Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)) ≃ₜ S,
      ∀ x, ((Φ x : S) : M) ∈ B ↔ (x : Fin (d + 1) → ℝ) ∈ stdSimplexBoundary d := by
  obtain ⟨P, r, u, hr, hu, rfl, rfl⟩ := h
  have hmaps : ∀ x : Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)), u (r x) ∈ u '' P :=
    fun x => ⟨r x, hr.bijOn.mapsTo x.2, rfl⟩
  let f : Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1)) → u '' P := fun x => ⟨u (r x), hmaps x⟩
  have hcont : Continuous f :=
    ((hu.continuousOn.comp hr.isPiecewiseAffineOn.continuousOn hr.bijOn.mapsTo).comp_continuous
      continuous_subtype_val Subtype.property).subtype_mk _
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subtype.ext (hr.bijOn.injOn x.2 y.2
      (hu.injOn (hr.bijOn.mapsTo x.2) (hr.bijOn.mapsTo y.2) (congrArg Subtype.val hxy)))
  have hsurj : Function.Surjective f := by
    rintro ⟨_, p, hp, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hr.bijOn.surjOn hp
    exact ⟨⟨x, hx⟩, rfl⟩
  have : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) :=
    isCompact_iff_compactSpace.mp (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (d + 1)))
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hcont,
    fun x => ?_⟩
  change u (r x) ∈ u '' (r '' stdSimplexBoundary d) ↔ _
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, hyx⟩
    have hxy : (x : Fin (d + 1) → ℝ) = y := (hr.bijOn.injOn hy.1 x.2
      (hu.injOn (hr.bijOn.mapsTo hy.1) (hr.bijOn.mapsTo x.2) hyx)).symm
    rw [hxy]
    exact hy
  · intro hx
    exact ⟨r x, ⟨x, hx, rfl⟩, rfl⟩

end Cell

section Homology

variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.subsingleton_integralSingularHomology_one {d : ℕ} {S B : Set M}
    (h : IsPLCellOn d S B) : Subsingleton (integralSingularHomology 1 S) := by
  obtain ⟨Φ, -⟩ := h.exists_homeomorph
  have : ContractibleSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (d + 1))) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (d + 1))).contractibleSpace
      ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (d + 1))⟩
  have : ContractibleSpace S := Φ.symm.contractibleSpace
  exact integralSingularHomology_subsingleton_of_contractible 1 one_ne_zero S

theorem IsPLCellOn.subsingleton_integralSingularHomology_one_boundary {S B : Set M}
    (h : IsPLCellOn 3 S B) : Subsingleton (integralSingularHomology 1 B) := by
  obtain ⟨Φ, hΦ⟩ := h.exists_homeomorph
  have hBS : B ⊆ S := h.boundary_subset
  let Ψ₁ : boundary (Fin 4) ≃ₜ {s : S // (s : M) ∈ B} :=
    Φ.subtype fun x => ⟨fun hx => (hΦ x).mpr ⟨x.2, hx⟩, fun hx => ((hΦ x).mp hx).2⟩
  let Ψ₂ : {s : S // (s : M) ∈ B} ≃ₜ B :=
    { toFun := fun s => ⟨s.1.1, s.2⟩
      invFun := fun b => ⟨⟨b.1, hBS b.2⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (ULift.{u} (Fin 3))) = 2 + 1 := by simp
  let eU : (Fin 3 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (ULift.{u} (Fin 3)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let Ψ : B ≃ₜ sphere (0 : EuclideanSpace ℝ (ULift.{u} (Fin 3))) 1 :=
    (Ψ₂.symm.trans Ψ₁.symm).trans (stdSimplexNormedBoundarySphereHomeomorph eU)
  have := integralSphereHomology_subsingleton 2 1 (EuclideanSpace ℝ (ULift.{u} (Fin 3))) hdim
    one_ne_zero (by norm_num)
  exact (integralSingularHomologyHomotopyEquiv 1 Ψ.toHomotopyEquiv).toEquiv.subsingleton

end Homology

theorem dist_radialDeformation_le (p : punctured (Fin 4)) (t : unitInterval)
    (hp : minimumCoordinate p.val ≤ 1 / 8) :
    dist (radialDeformation (t, p)).val p.val ≤ 6 * minimumCoordinate p.val := by
  have hm0 : 0 ≤ minimumCoordinate p.val := minimumCoordinate_nonneg p.val
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
  intro i
  have hxi0 : 0 ≤ p.val.val i := p.val.property.1 i
  have hxi1 : p.val.val i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => p.val.property.1 j) (Finset.mem_univ i)).trans_eq
      p.val.property.2
  change dist ((1 - (t : ℝ)) * p.val.val i + (t : ℝ) * ((p.val.val i - minimumCoordinate p.val) /
    (1 - (Fintype.card (Fin 4) : ℝ) * minimumCoordinate p.val))) (p.val.val i) ≤ _
  simp only [Fintype.card_fin, Nat.cast_ofNat, Real.dist_eq]
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hD : (1 : ℝ) / 2 ≤ 1 - 4 * minimumCoordinate p.val := by linarith
  have hDne : 1 - 4 * minimumCoordinate p.val ≠ 0 := by linarith
  have hI : (1 - 4 * minimumCoordinate p.val) * (1 - 4 * minimumCoordinate p.val)⁻¹ = 1 :=
    mul_inv_cancel₀ hDne
  have key : (1 - (t : ℝ)) * p.val.val i + t * ((p.val.val i - minimumCoordinate p.val) /
      (1 - 4 * minimumCoordinate p.val)) - p.val.val i =
        t * minimumCoordinate p.val * (4 * p.val.val i - 1) /
          (1 - 4 * minimumCoordinate p.val) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination ((t : ℝ) * p.val.val i) * hI
  rw [key, abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 - 4 * minimumCoordinate p.val),
    div_le_iff₀ (by linarith), abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hm0]
  have h4 : |4 * p.val.val i - 1| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod : (t : ℝ) * minimumCoordinate p.val * |4 * p.val.val i - 1| ≤
      1 * minimumCoordinate p.val * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_right ht1 hm0) h4 (abs_nonneg _) (by positivity)
  nlinarith

section Trace

variable {M : Type u} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

theorem IsPLCellOn.carriesFirstHomologyOnto_inter_interior {C Bd C' T R : Set M}
    (hC : IsPLCellOn 3 C Bd) (hC' : IsCompact C')
    (hC'1 : Subsingleton (integralSingularHomology 1 C')) (hRC' : R ⊆ C')
    (hRC : R ⊆ interior C) (hCC' : C ∩ C' ⊆ interior T) (hR : CarriesFirstHomologyOnto R T) :
    CarriesFirstHomologyOnto (Bd ∩ interior T) T := by
  obtain ⟨Φ, hΦ⟩ := hC.exists_homeomorph
  have : CompactSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin 4)) :=
    isCompact_iff_compactSpace.mp (Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin 4))
  have he : Continuous fun x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) => ((Φ x : C) : M) :=
    continuous_subtype_val.comp Φ.continuous
  have hK : IsCompact (C ∩ C') := hC.isCompact.inter_right hC'.isClosed
  obtain ⟨ε, hε, hKε⟩ := hK.exists_thickening_subset_open isOpen_interior hCC'
  obtain ⟨η, hη, hunif⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous he) ε hε
  obtain ⟨δ, hδ, hδ8, hδη⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ 6 * δ < η :=
    ⟨min (1 / 8) (η / 8), by positivity, min_le_left _ _, by
      have := min_le_right (1 / 8 : ℝ) (η / 8)
      linarith⟩
  obtain ⟨Cm, hCmdef⟩ : ∃ Cm : Set M, Cm = (fun x : Convexity.StdSimplex.coordinateSet ℝ (Fin 4) => ((Φ x : C) : M)) ''
      {x | δ ≤ minimumCoordinate x} := ⟨_, rfl⟩
  have hCmc : IsCompact Cm := by
    rw [hCmdef]
    exact (isClosed_le continuous_const continuous_minimumCoordinate).isCompact.image he
  have hCmC : Cm ⊆ interior C := by
    rw [hCmdef, ← hC.sdiff_boundary_eq_interior]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(Φ x).2, fun hB => ?_⟩
    obtain ⟨-, i, hi⟩ := (hΦ x).mp hB
    have hle := minimumCoordinate_le x i
    change minimumCoordinate x ≤ (x : Fin 4 → ℝ) i at hle
    rw [hi] at hle
    change δ ≤ minimumCoordinate x at hx
    linarith
  obtain ⟨A, hAdef⟩ : ∃ A : Set M, A = interior C ∩ (C' \ interior T)ᶜ := ⟨_, rfl⟩
  have hA : IsOpen A := by
    rw [hAdef]
    exact isOpen_interior.inter (hC'.isClosed.sdiff isOpen_interior).isOpen_compl
  have hB : IsOpen Cmᶜ := hCmc.isClosed.isOpen_compl
  have hint : ∀ {z}, z ∈ C → z ∈ C' → z ∉ C' \ interior T :=
    fun hzC hzC' hz => hz.2 (hCC' ⟨hzC, hzC'⟩)
  have hZ : C' ⊆ A ∪ Cmᶜ := by
    intro z hz
    by_cases hzm : z ∈ Cm
    · left
      rw [hAdef]
      exact ⟨hCmC hzm, hint (interior_subset (hCmC hzm)) hz⟩
    · exact Or.inr hzm
  have hPZA : R ⊆ C' ∩ A := by
    intro z hz
    refine ⟨hRC' hz, ?_⟩
    rw [hAdef]
    exact ⟨hRC hz, hint (interior_subset (hRC hz)) (hRC' hz)⟩
  have hZAT : C' ∩ A ⊆ T := by
    rintro z ⟨hz, hzA⟩
    rw [hAdef] at hzA
    by_contra hzT
    exact hzA.2 ⟨hz, fun hi => hzT (interior_subset hi)⟩
  have h1 := hR.of_mayerVietoris hA hB hZ hC'1 hPZA hZAT
  obtain ⟨S, hSdef⟩ : ∃ S : Set M, S = C' ∩ A ∩ Cmᶜ := ⟨_, rfl⟩
  rw [← hSdef] at h1
  have hSmem : ∀ z ∈ S, z ∈ C' ∩ A ∩ Cmᶜ := by
    intro z hz
    rw [hSdef] at hz
    exact hz
  have hSC : ∀ w ∈ S, w ∈ C := by
    intro w hw
    have hw' := (hSmem w hw).1.2
    rw [hAdef] at hw'
    exact interior_subset hw'.1
  have hSK : ∀ w ∈ S, w ∈ C ∩ C' := fun w hw => ⟨hSC w hw, (hSmem w hw).1.1⟩
  let x : S → Convexity.StdSimplex.coordinateSet ℝ (Fin 4) := fun w => Φ.symm ⟨w.1, hSC w.1 w.2⟩
  have hx : Continuous x := Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hex : ∀ w : S, ((Φ (x w) : C) : M) = w := by
    intro w
    change ((Φ (Φ.symm ⟨w.1, hSC w.1 w.2⟩) : C) : M) = w
    rw [Φ.apply_symm_apply]
  have hxm : ∀ w : S, minimumCoordinate (x w) < δ := by
    intro w
    by_contra hle
    refine (hSmem w w.2).2 ?_
    rw [hCmdef]
    exact ⟨x w, le_of_not_gt hle, hex w⟩
  have hxp : ∀ w : S, x w ∈ punctured (Fin 4) := by
    intro w hbar
    have hlt := hxm w
    rw [hbar] at hlt
    obtain ⟨i, hi⟩ := exists_minimumCoordinate (Convexity.StdSimplex.coordinateBarycenter : Convexity.StdSimplex.coordinateSet ℝ (Fin 4))
    rw [hi, Convexity.StdSimplex.coordinateBarycenter_apply] at hlt
    norm_num at hlt
    linarith
  let p : S → punctured (Fin 4) := fun w => ⟨x w, hxp w⟩
  have hp : Continuous p := hx.subtype_mk _
  let F : unitInterval × S → M := fun q => ((Φ (radialDeformation (q.1, p q.2)).val : C) : M)
  have hF : Continuous F :=
    he.comp (continuous_subtype_val.comp (radialDeformation.continuous.comp
      (continuous_fst.prodMk (hp.comp continuous_snd))))
  have hFK : ∀ q, F q ∈ thickening ε (C ∩ C') := by
    intro q
    refine mem_thickening_iff.mpr ⟨q.2, hSK q.2 q.2.2, ?_⟩
    have hdist : dist (radialDeformation (q.1, p q.2)).val (x q.2) < η :=
      (dist_radialDeformation_le (p q.2) q.1 ((hxm q.2).le.trans hδ8)).trans_lt
        (by linarith [hxm q.2])
    have hlt := hunif hdist
    rw [hex q.2] at hlt
    exact hlt
  have hFT : ∀ q, F q ∈ T := fun q => interior_subset (hKε (hFK q))
  have hF1 : ∀ w : S, F (1, w) ∈ Bd := by
    intro w
    have h1w : (radialDeformation (1, p w)).val = (radialRetraction (p w)).val :=
      congrArg Subtype.val (radialDeformation.apply_one (p w))
    change ((Φ (radialDeformation (1, p w)).val : C) : M) ∈ Bd
    rw [h1w]
    exact (hΦ _).mpr ⟨(radialRetraction (p w)).val.2, (radialRetraction (p w)).2⟩
  have hF0 : ∀ w : S, F (0, w) = w := by
    intro w
    have h0w : (radialDeformation (0, p w)).val = x w :=
      congrArg Subtype.val (radialDeformation.apply_zero (p w))
    change ((Φ (radialDeformation (0, p w)).val : C) : M) = w
    rw [h0w]
    exact hex w
  have hS'T : Bd ∩ thickening ε (C ∩ C') ⊆ T := fun z hz => interior_subset (hKε hz.2)
  let g : C(S, ↥(Bd ∩ thickening ε (C ∩ C'))) :=
    ⟨fun w => ⟨F (1, w), hF1 w, hFK (1, w)⟩,
      (hF.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hg : ContinuousMap.Homotopic (⟨inclusion h1.1, continuous_inclusion h1.1⟩ : C(S, T))
      ((⟨inclusion hS'T, continuous_inclusion hS'T⟩ : C(↥(Bd ∩ thickening ε (C ∩ C')), T)).comp
        g) :=
    ⟨{ toFun := fun q => ⟨F q, hFT q⟩
       continuous_toFun := hF.subtype_mk _
       map_zero_left := fun w => Subtype.ext (hF0 w)
       map_one_left := fun _ => rfl }⟩
  exact (h1.of_homotopic hS'T g hg).mono
    (fun z hz => ⟨hz.1, hKε hz.2⟩) (fun z hz => interior_subset hz.2)

end Trace

section Frontier

variable {Y : Type u} [TopologicalSpace Y]

theorem CarriesFirstHomologyOnto.inter_frontier_of_homotopic {S T N : Set Y}
    (h : CarriesFirstHomologyOnto (S ∩ interior T) T) (hS : IsClosed S) (hT : IsClosed T)
    (hS1 : Subsingleton (integralSingularHomology 1 S)) (hN : IsOpen N)
    (hSN : S ∩ frontier T ⊆ N) (g : C(↥(S ∩ interior T ∩ N), ↥(S ∩ frontier T)))
    (hg : ContinuousMap.Homotopic
      (⟨inclusion fun _ hx => interior_subset hx.1.2, continuous_inclusion _⟩ :
        C(↥(S ∩ interior T ∩ N), T))
      ((⟨inclusion fun _ hx => hT.frontier_subset hx.2, continuous_inclusion _⟩ :
        C(↥(S ∩ frontier T), T)).comp g)) :
    CarriesFirstHomologyOnto (S ∩ frontier T) T := by
  have hB : IsOpen ((T ∩ S) \ N)ᶜ := ((hT.inter hS).sdiff hN).isOpen_compl
  have hZ : S ⊆ interior T ∪ ((T ∩ S) \ N)ᶜ := by
    intro z hz
    by_cases hzi : z ∈ interior T
    · exact Or.inl hzi
    · right
      rintro ⟨⟨hzT, -⟩, hzN⟩
      refine hzN (hSN ⟨hz, ?_⟩)
      rw [hT.frontier_eq]
      exact ⟨hzT, hzi⟩
  have h1 := h.of_mayerVietoris isOpen_interior hB hZ hS1 subset_rfl
    (fun z hz => interior_subset hz.2)
  have heq : S ∩ interior T ∩ ((T ∩ S) \ N)ᶜ = S ∩ interior T ∩ N := by
    ext z
    constructor
    · rintro ⟨⟨hzS, hzT⟩, hzN⟩
      refine ⟨⟨hzS, hzT⟩, ?_⟩
      by_contra hn
      exact hzN ⟨⟨interior_subset hzT, hzS⟩, hn⟩
    · rintro ⟨⟨hzS, hzT⟩, hzN⟩
      exact ⟨⟨hzS, hzT⟩, fun hc => hc.2 hzN⟩
  rw [heq] at h1
  exact h1.of_homotopic (fun _ hx => hT.frontier_subset hx.2) g hg

end Frontier

end DifferentialGeometry.Topology.PiecewiseLinear
end CellTraceFirstHomology

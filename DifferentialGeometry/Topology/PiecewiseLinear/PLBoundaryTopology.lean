/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDouble
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CrossSeamResolvedCell
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryCrossing
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheoremLocalModels
public import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.ProjectedBoundaryHalfSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.CircleAnnulusOrientation
public import DifferentialGeometry.Topology.PiecewiseLinear.DisjointGluing
public import Mathlib.Topology.Homotopy.Equiv
public import DifferentialGeometry.Topology.VanKampen.BoundaryCollarInjection

@[expose] public section

section BoundaryAdaptation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def IsPLHalfSpacePairAt {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (W H : Set M) (z : M) : Prop :=
  ∃ (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ),
    e ∈ (plGroupoid 3).maximalAtlas M ∧ ℓ ≠ 0 ∧ z ∈ e.source ∧
      (∀ y ∈ e.source, y ∈ W ↔ 0 ≤ ℓ (e y)) ∧
      ∀ y ∈ e.source, y ∈ H ↔ ℓ (e y) = 0

def IsPLBoundarySide {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D : SingularTwoCell M) (W BdM : Set M) : Prop :=
  D '' D.domain ⊆ W ∧
    IsClosed W ∧
    IsClosed BdM ∧
    D '' (D.domain \ frontier D.domain) ⊆ interior W ∧
    ∀ z ∈ D '' frontier D.domain, IsPLHalfSpacePairAt W BdM z

theorem IsPLBoundarySide.image_sdiff_frontier_subset_interior_sdiff {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {D : SingularTwoCell M} {W BdM : Set M} (hside : IsPLBoundarySide D W BdM)
    (hproper : D.domain ∩ ⇑D ⁻¹' BdM = frontier D.domain) :
    D '' (D.domain \ frontier D.domain) ⊆ interior (W \ BdM) := by
  obtain ⟨-, -, hBd, hint, -⟩ := hside
  have hsub : interior W ∩ BdMᶜ ⊆ interior (W \ BdM) := by
    rw [Set.sdiff_eq, interior_inter, hBd.isOpen_compl.interior_eq]
  rintro _ ⟨x, hx, rfl⟩
  refine hsub ⟨hint ⟨x, hx, rfl⟩, fun hmem => hx.2 ?_⟩
  rw [← hproper]
  exact ⟨hx.1, hmem⟩

def hasPLBoundarySeamTubeCharts (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] : Prop :=
  ∀ (D : SingularTwoCell M) (BdM B W : Set M)
    (hD : NormalSingularCellData D BdM B)
    (c : hD.singularSet.Branch), hD.singularSet.IsBoundaryBranch c →
    IsPLBoundarySide D W BdM →
    (∀ z ∈ Set.range D.boundary, B ∈ 𝓝[BdM] z) →
    ∃ (U : Set M) (T : CrossSeamTubeData hD c U),
      Nonempty (PLSeamTubeChart M T.chart) ∧
        T.chart '' spliceCylinder ⊆ W ∧
        T.chart '' spliceCylinder ∩ BdM = T.chart '' spliceEndDisks ∧
        ∀ z ∈ T.chart '' spliceEndDisks, B ∈ 𝓝[BdM] z

open Classical in
theorem isPLBoundarySide_double
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (boundaryComplex 3 K).space)
    ∀ {D : SingularTwoCell (double 3 K).space},
      MapsTo D D.domain C →
      D.domain ∩ D ⁻¹' Bd = frontier D.domain →
      IsPLBoundarySide D C Bd := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
    (ι '' (boundaryComplex 3 K).space)
  change ∀ {D : SingularTwoCell (double 3 K).space},
    MapsTo D D.domain C →
    D.domain ∩ D ⁻¹' Bd = frontier D.domain →
    IsPLBoundarySide D C Bd
  intro D hmap hproper
  obtain ⟨x₀, hx₀⟩ := D.isPLBall_domain.nonempty
  have hDx₀ := hmap hx₀
  change (D x₀ : E × E × ℝ) ∈ ι '' K.space at hDx₀
  obtain ⟨y₀, hy₀, -⟩ := hDx₀
  let p : K.space := ⟨y₀, hy₀⟩
  have hC : C = ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (glued₂ K (boundaryComplex 3 K) id).space := by
    rw [glued₂_space]
  let _ : Finite (glued₂ K (boundaryComplex 3 K) id).faces :=
    (glued₂_faces_finite K (boundaryComplex 3 K) id).to_subtype
  have hclosed : IsClosed C := by
    rw [hC]
    exact (isPolyhedron_space (glued₂ K (boundaryComplex 3 K) id)).isClosed.preimage
      continuous_subtype_val
  have hfront : frontier C = Bd := by
    rw [hC]
    exact frontier_preimage_glued₂_space_in_double K hK
  have hinterior : interior C = C \ Bd := by
    rw [← self_sdiff_frontier C, hfront]
  have hBdclosed : IsClosed Bd := by
    rw [← hfront]
    exact isClosed_frontier
  refine ⟨image_subset_iff.mpr hmap, hclosed, hBdclosed, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hinterior]
    refine ⟨hmap hx.1, ?_⟩
    intro hyBd
    have hxfront : x ∈ frontier D.domain := by
      rw [← hproper]
      exact ⟨hx.1, hyBd⟩
    exact hx.2 hxfront
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hyBd : D x ∈ Bd := by
      have hpair : x ∈ D.domain ∩ D ⁻¹' Bd := by
        rw [hproper]
        exact hx
      exact hpair.2
    have hyfront : D x ∈ frontier C := by
      rw [hfront]
      exact hyBd
    obtain ⟨e, ℓ, he, hℓ, hye, hCmem, hBdmem⟩ :=
      exists_halfSpace_chart_glued₂_space_in_double K hK p (D x) hyfront
    refine ⟨e, ℓ, he, hℓ, hye, ?_, ?_⟩
    · exact hCmem
    · intro z hz
      have hBdmem' := hBdmem z hz
      change z ∈ frontier C ↔ ℓ (e z) = 0 at hBdmem'
      rw [hfront] at hBdmem'
      exact hBdmem'

open Classical in
theorem isPLBoundarySide_double_of_normal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    letI := combinatorialChartedSpace (double 3 K)
      (isCombinatorialManifold_double_succ_succ K hK)
    let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
    let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
    let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
      (ι '' (boundaryComplex 3 K).space)
    ∀ {D : SingularTwoCell (double 3 K).space} {B : Set (double 3 K).space},
      NormalSingularCellData D Bd B → MapsTo D D.domain C →
      IsPLBoundarySide D C Bd := by
  classical
  let _ := combinatorialChartedSpace (double 3 K)
    (isCombinatorialManifold_double_succ_succ K hK)
  let ι := simplicialMap K (glueEmbed₂ (boundaryComplex 3 K) id)
  let C := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹' (ι '' K.space)
  let Bd := ((↑) : (double 3 K).space → E × E × ℝ) ⁻¹'
    (ι '' (boundaryComplex 3 K).space)
  change ∀ {D : SingularTwoCell (double 3 K).space} {B : Set (double 3 K).space},
    NormalSingularCellData D Bd B → MapsTo D D.domain C →
    IsPLBoundarySide D C Bd
  intro D B hD hmap
  apply isPLBoundarySide_double K hK hmap
  simpa only using hD.preimage_boundary_eq_frontier

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryAdaptation

section BoundaryCollarExtension

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_annulus_of_isPLCirclePositive
    {S : Set E} {A : Set F} {ρ : E × ℝ → F} {u : E → E}
    (hS : IsPLSphere 1 S) (hρ : IsPLHomeomorphOn ρ (S ×ˢ Icc (0 : ℝ) 1) A)
    (hu : IsPLHomeomorphOn u S S) (hpos : IsPLCirclePositive S u) :
    ∃ g : F → F, IsPLHomeomorphOn g A A ∧
      (∀ x ∈ S, g (ρ (x, 0)) = ρ (x, 0)) ∧
      (∀ x ∈ S, g (ρ (x, 1)) = ρ (u x, 1)) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦ1⟩ := isPLPseudoIsotopicToId_of_isPLCirclePositive hS hu hpos
  refine ⟨ρ ∘ Φ ∘ Function.invFunOn ρ (S ×ˢ Icc (0 : ℝ) 1),
    (hρ.symm.trans hΦ).trans hρ, ?_, ?_⟩
  · intro x hx
    change ρ (Φ (Function.invFunOn ρ (S ×ˢ Icc (0 : ℝ) 1) (ρ (x, 0)))) = ρ (x, 0)
    rw [hρ.bijOn.invOn_invFunOn.1 ⟨hx, by norm_num⟩, hΦ0 x hx]
  · intro x hx
    change ρ (Φ (Function.invFunOn ρ (S ×ˢ Icc (0 : ℝ) 1) (ρ (x, 1)))) = ρ (u x, 1)
    rw [hρ.bijOn.invOn_invFunOn.1 ⟨hx, by norm_num⟩, hΦ1 x hx]

theorem exists_isPLHomeomorphOn_of_circle_collars
    {ι : Type*} [Finite ι] {S : ι → Set E} {A : ι → Set F} {B : Set F}
    {ρ : ι → E × ℝ → F} {u : ι → E → E}
    (hS : ∀ i, IsPLSphere 1 (S i)) (hB : IsPolyhedron B)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (S i ×ˢ Icc (0 : ℝ) 1) (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hinter : ∀ i, A i ∩ B ⊆ ρ i '' (S i ×ˢ ({0} : Set ℝ)))
    (hu : ∀ i, IsPLHomeomorphOn (u i) (S i) (S i))
    (hpos : ∀ i, IsPLCirclePositive (S i) (u i)) :
    ∃ g : F → F, IsPLHomeomorphOn g (B ∪ ⋃ i, A i) (B ∪ ⋃ i, A i) ∧
      EqOn g id B ∧
      (∀ i, EqOn g id (ρ i '' (S i ×ˢ ({0} : Set ℝ)))) ∧
      (∀ i x, x ∈ S i → g (ρ i (x, 1)) = ρ i (u i x, 1)) ∧
      ∀ i, g '' A i = A i := by
  classical
  have hA (i : ι) : IsPolyhedron (A i) := by
    rw [← (hρ i).image_eq]
    exact ((hS i).isPolyhedron.prod isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
      (hρ i).isPiecewiseAffineOn (hρ i).bijOn.injOn
  have hlocal (i : ι) :=
    exists_isPLHomeomorphOn_annulus_of_isPLCirclePositive (hS i) (hρ i) (hu i) (hpos i)
  choose f hf hf0 hf1 using hlocal
  obtain ⟨q, hq, hqf⟩ :=
    exists_isPLHomeomorphOn_iUnion_of_pairwise_disjoint hA hf hdis hdis
  have hq0 (i : ι) : EqOn q id (ρ i '' (S i ×ˢ ({0} : Set ℝ))) := by
    rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    have ht0 : t = 0 := ht
    subst t
    exact (hqf i ((hρ i).bijOn.mapsTo ⟨hx, by norm_num⟩)).trans (hf0 i x hx)
  have hqB : EqOn q id ((⋃ i, A i) ∩ B) := by
    rintro x ⟨hx, hxB⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact hq0 i (hinter i ⟨hi, hxB⟩)
  have hidq : EqOn id q (B ∩ ⋃ i, A i) := by
    intro x hx
    exact (hqB ⟨hx.2, hx.1⟩).symm
  obtain ⟨g, hg, hgB, hgq⟩ := exists_isPLHomeomorphOn_union hB (IsPolyhedron.iUnion hA)
    hB.isPLHomeomorphOn_id hq hidq (fun x hx => ⟨x, hx, rfl⟩)
  refine ⟨g, hg, hgB, ?_, ?_, ?_⟩
  · intro i x hx
    have hxA : x ∈ A i := by
      obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx
      have ht0 : t = 0 := ht
      subst t
      exact (hρ i).bijOn.mapsTo ⟨hy, by norm_num⟩
    exact (hgq (mem_iUnion.mpr ⟨i, hxA⟩)).trans (hq0 i hx)
  · intro i x hx
    have hxA := (hρ i).bijOn.mapsTo (show (x, (1 : ℝ)) ∈ S i ×ˢ Icc (0 : ℝ) 1 from
      ⟨hx, by norm_num⟩)
    exact (hgq (mem_iUnion.mpr ⟨i, hxA⟩)).trans ((hqf i hxA).trans (hf1 i x hx))
  · intro i
    calc
      g '' A i = f i '' A i := image_congr fun x hx =>
        (hgq (mem_iUnion.mpr ⟨i, hx⟩)).trans (hqf i hx)
      _ = A i := (hf i).image_eq

theorem IsPLHomeomorphOn.exists_extension_of_positive_boundary_corrections
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {ι : Type*} [Finite ι] {S : ι → Set E} {A : ι → Set F} {B : Set F} {P : Set D}
    {ρ : ι → E × ℝ → F} {u : ι → E → E} {σ : ι → E → D} {f : D → F}
    (hf : IsPLHomeomorphOn f P (B ∪ ⋃ i, A i))
    (hS : ∀ i, IsPLSphere 1 (S i)) (hB : IsPolyhedron B)
    (hρ : ∀ i, IsPLHomeomorphOn (ρ i) (S i ×ˢ Icc (0 : ℝ) 1) (A i))
    (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hinter : ∀ i, A i ∩ B ⊆ ρ i '' (S i ×ˢ ({0} : Set ℝ)))
    (hu : ∀ i, IsPLHomeomorphOn (u i) (S i) (S i))
    (hpos : ∀ i, IsPLCirclePositive (S i) (u i))
    (hboundary : ∀ i x, x ∈ S i → f (σ i x) = ρ i (x, 1)) :
    ∃ g : D → F, IsPLHomeomorphOn g P (B ∪ ⋃ i, A i) ∧
      EqOn g f (f ⁻¹' B) ∧
      ∀ i x, x ∈ S i → g (σ i x) = ρ i (u i x, 1) := by
  obtain ⟨q, hq, hqB, -, hq1, -⟩ :=
    exists_isPLHomeomorphOn_of_circle_collars hS hB hρ hdis hinter hu hpos
  refine ⟨q ∘ f, hf.trans hq, ?_, ?_⟩
  · intro x hx
    exact hqB hx
  · intro i x hx
    change q (f (σ i x)) = ρ i (u i x, 1)
    rw [hboundary i x hx]
    exact hq1 i x hx

end DifferentialGeometry.Topology.PiecewiseLinear

end BoundaryCollarExtension

section BoundaryCollarHomotopy

open Set
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X} (c : TwoSidedCollar e)

private noncomputable def domainDeformationValue (K : Set X)
    (q : unitInterval × c.domainNeighborhood K) : X := by
  classical
  exact if hx : q.2.val ∈ c.range then
    let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    c.toFun (p.1, (1 - q.1.val) * p.2 + q.1.val * min p.2 0)
  else q.2.val

private theorem domainDeformationValue_eq_of_mem {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0)
    (q : unitInterval × c.domainNeighborhood K) (hq : q.2.val ∈ K) :
    c.domainDeformationValue K q = q.2.val := by
  classical
  unfold domainDeformationValue
  split_ifs with hx
  · let p := c.homeomorphRange.symm ⟨q.2.val, hx⟩
    have hp : c.toFun p = q.2.val :=
      congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨q.2.val, hx⟩)
    have ht : p.2 ≤ 0 := (hside p).mp (hp.symm ▸ hq)
    change c.toFun (p.1, (1 - q.1.val) * p.2 + q.1.val * min p.2 0) = q.2.val
    rw [min_eq_left ht, show (1 - q.1.val) * p.2 + q.1.val * p.2 = p.2 by ring]
    exact hp
  · rfl

private theorem continuous_domainDeformationValue {K : Set X}
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    Continuous (c.domainDeformationValue K) := by
  let A : Set (unitInterval × c.domainNeighborhood K) :=
    (fun q => q.2.val) ⁻¹' interior K
  let C : Set (unitInterval × c.domainNeighborhood K) :=
    (fun q => q.2.val) ⁻¹' c.range
  have hv : Continuous (fun q : unitInterval × c.domainNeighborhood K => q.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hA : IsOpen A := isOpen_interior.preimage hv
  have hC : IsOpen C := c.isOpen_range.preimage hv
  have hcover : A ∪ C = univ := eq_univ_of_forall fun q => q.2.property
  rw [← continuousOn_univ, ← hcover, continuousOn_union_iff_of_isOpen hA hC]
  constructor
  · exact hv.continuousOn.congr
      (fun q hq => c.domainDeformationValue_eq_of_mem hside q (interior_subset hq))
  · rw [continuousOn_iff_continuous_domRestrict]
    let j : C → c.range := fun q => ⟨q.val.2.val, q.property⟩
    have hj : Continuous j := (hv.comp continuous_subtype_val).subtype_mk _
    have hp := c.homeomorphRange.symm.continuous.comp hj
    have ht : Continuous (fun q : C => q.val.1.val) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hg : Continuous (fun q : C => c.toFun
        ((c.homeomorphRange.symm (j q)).1,
          (1 - q.val.1.val) * (c.homeomorphRange.symm (j q)).2 +
            q.val.1.val * min (c.homeomorphRange.symm (j q)).2 0)) :=
      c.isOpenEmbedding_toFun.continuous.comp ((continuous_fst.comp hp).prodMk
        (((continuous_const.sub ht).mul (continuous_snd.comp hp)).add
          (ht.mul ((continuous_snd.comp hp).min continuous_const))))
    exact hg.congr fun q => by
      classical
      change _ = c.domainDeformationValue K q.val
      unfold domainDeformationValue
      rw [dite_eq_left (show q.val.2.val ∈ c.range from q.property)]

private theorem domainDeformationValue_mem (K : Set X)
    (q : unitInterval × c.domainNeighborhood K) :
    c.domainDeformationValue K q ∈ c.domainNeighborhood K := by
  classical
  unfold domainDeformationValue
  split_ifs with hx
  · exact Or.inr ⟨_, rfl⟩
  · exact q.2.property

noncomputable def domainHomotopyEquiv {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) :
    K ≃ₕ c.domainNeighborhood K where
  toFun := c.domainInclusion hK hfront
  invFun := c.domainRetraction hside
  left_inv := by
    have heq : (c.domainRetraction hside).comp (c.domainInclusion hK hfront) =
        ContinuousMap.id K := by
      apply ContinuousMap.ext
      exact c.domainRetraction_leftInverse hK hfront hside
    rw [heq]
  right_inv := by
    apply ContinuousMap.Homotopic.symm
    refine ⟨{
      toFun := fun q => ⟨c.domainDeformationValue K q, c.domainDeformationValue_mem K q⟩
      continuous_toFun := (c.continuous_domainDeformationValue hside).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      classical
      unfold domainDeformationValue
      split_ifs with hx
      · change c.toFun ((c.homeomorphRange.symm ⟨x.val, hx⟩).1,
          (1 - (0 : ℝ)) * (c.homeomorphRange.symm ⟨x.val, hx⟩).2 +
            0 * min (c.homeomorphRange.symm ⟨x.val, hx⟩).2 0) = x.val
        simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact congrArg Subtype.val (c.homeomorphRange.apply_symm_apply ⟨x.val, hx⟩)
      · rfl
    · intro x
      apply Subtype.ext
      classical
      change c.domainDeformationValue K (1, x) = _
      unfold domainDeformationValue
      split_ifs with hx
      · change c.toFun (_, (1 - (1 : ℝ)) * _ + 1 * min _ 0) =
          (if hy : x.val ∈ c.range then
            c.toFun ((c.homeomorphRange.symm ⟨x.val, hy⟩).1,
              min (c.homeomorphRange.symm ⟨x.val, hy⟩).2 0) else x.val)
        rw [dite_eq_left hx]
        simp
      · change x.val = (if hy : x.val ∈ c.range then _ else x.val)
        rw [dite_eq_right hx]

theorem domainHomotopyEquiv_apply {K : Set X} (hK : IsClosed K)
    (hfront : frontier K ⊆ Set.range e)
    (hside : ∀ p : B × ℝ, c.toFun p ∈ K ↔ p.2 ≤ 0) (x : K) :
    (c.domainHomotopyEquiv hK hfront hside x : X) = x.val := rfl

end DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation.TwoSidedCollar

end BoundaryCollarHomotopy

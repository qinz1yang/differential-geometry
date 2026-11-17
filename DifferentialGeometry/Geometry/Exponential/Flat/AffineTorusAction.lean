module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Connected.TotallyDisconnected
public import DifferentialGeometry.Analysis.LinearAlgebra.EuclideanDeck
public import DifferentialGeometry.Geometry.Exponential.Flat.AffineTranslations
public import DifferentialGeometry.Geometry.Exponential.Flat.AffinePrimitiveCharacter
public import DifferentialGeometry.Geometry.Exponential.Flat.Bieberbach
public import DifferentialGeometry.Geometry.Exponential.Flat.FlatTorusCoords
public import DifferentialGeometry.Topology.Covering.LatticeCovector

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Module Submodule DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.FlatSurface

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "T3" => ((AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) × AddCircle (1 : ℝ))

private def affineTorusAmbientDiffeomorph (g : E3 ≃ᵃⁱ[ℝ] E3) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 where
  toEquiv := g.toEquiv
  contMDiff_toFun := by
    have hs : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun x => g.linearIsometryEquiv x + g 0) :=
      (g.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff).add
        contMDiff_const
    exact hs.congr (fun x => affineIsometry_apply g x)
  contMDiff_invFun := by
    let L := g.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    have hs : ContMDiff (𝓡 3) (𝓡 3) ∞
        (fun x => g.symm.linearIsometryEquiv x + g.symm 0) :=
      L.contDiff.contMDiff.add contMDiff_const
    exact hs.congr (fun x => affineIsometry_apply g.symm x)

theorem periodicTriple_eq_iff_sub_mem_affineTranslationModule {G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)}
    {b : Basis (Fin 3) ℝ E3}
    {hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G} {x y : E3} :
    periodicTriple b x = periodicTriple b y ↔ y - x ∈ affineTranslationModule G := by
  rw [← hb, periodicTriple_eq_iff, Submodule.mem_span_range_iff_exists_fun ℤ]
  exact exists_congr fun m => eq_comm

private theorem affineTorus_linear_mem_iff {G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)}
    {g : G} {v : E3} :
    (g : E3 ≃ᵃⁱ[ℝ] E3).linearIsometryEquiv v ∈ affineTranslationModule G ↔
      v ∈ affineTranslationModule G := by
  constructor
  · intro hv
    have hi := affineTranslationModule_linear_mem G g⁻¹ hv
    have he := congrArg (fun L : E3 ≃ₗᵢ[ℝ] E3 => L v)
      ((affineLinearHom.comp G.subtype).map_mul g⁻¹ g)
    simp only [inv_mul_cancel, map_one] at he
    change v = (g⁻¹ : G).val.linearIsometryEquiv (g.val.linearIsometryEquiv v) at he
    rw [← he] at hi
    exact hi
  · exact affineTranslationModule_linear_mem G g

theorem affineTorus_cover_exists (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (g : G) :
    ∃ e : T3 ≃ₘ⟮addTripleModel, addTripleModel⟯ T3,
      ∀ x, e (periodicTriple b x) = periodicTriple b ((g : E3 ≃ᵃⁱ[ℝ] E3) x) := by
  let a := affineTorusAmbientDiffeomorph (g : E3 ≃ᵃⁱ[ℝ] E3)
  have hq : IsLocalDiffeomorph (𝓡 3) addTripleModel ∞ (periodicTriple b ∘ a) := by
    intro x
    exact (a.isLocalDiffeomorph x).comp addTripleModel T3
      (periodicTriple_isLocalDiffeomorph b (a x))
  apply exists_diffeomorph_of_same_cover_fibres (periodicTriple b) (periodicTriple b ∘ a)
    (periodicTriple_isLocalDiffeomorph b) hq (periodicTriple_surjective b)
    ((periodicTriple_surjective b).comp a.surjective)
  intro x y
  change periodicTriple b x = periodicTriple b y ↔
    periodicTriple b ((g : E3 ≃ᵃⁱ[ℝ] E3) x) = periodicTriple b ((g : E3 ≃ᵃⁱ[ℝ] E3) y)
  rw [periodicTriple_eq_iff_sub_mem_affineTranslationModule (hb := hb), periodicTriple_eq_iff_sub_mem_affineTranslationModule (hb := hb)]
  have he : (g : E3 ≃ᵃⁱ[ℝ] E3) y - (g : E3 ≃ᵃⁱ[ℝ] E3) x =
      (g : E3 ≃ᵃⁱ[ℝ] E3).linearIsometryEquiv (y - x) := by
    exact ((g : E3 ≃ᵃⁱ[ℝ] E3).map_vsub y x).symm
  change y - x ∈ affineTranslationModule G ↔
    (g : E3 ≃ᵃⁱ[ℝ] E3) y - (g : E3 ≃ᵃⁱ[ℝ] E3) x ∈ affineTranslationModule G
  rw [he]
  exact affineTorus_linear_mem_iff.symm

def affineTorusDiffeomorph (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (g : G) :
    T3 ≃ₘ⟮addTripleModel, addTripleModel⟯ T3 :=
  (affineTorus_cover_exists G b hb g).choose

theorem affineTorusDiffeomorph_apply (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (g : G) (x : E3) :
    affineTorusDiffeomorph G b hb g (periodicTriple b x) =
      periodicTriple b ((g : E3 ≃ᵃⁱ[ℝ] E3) x) :=
  (affineTorus_cover_exists G b hb g).choose_spec x

def affineTorusHom (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) :
    G →* (T3 ≃ₜ T3) where
  toFun g := (affineTorusDiffeomorph G b hb g).toHomeomorph
  map_one' := by
    apply Homeomorph.ext
    intro z
    obtain ⟨x, rfl⟩ := periodicTriple_surjective b z
    exact affineTorusDiffeomorph_apply G b hb 1 x
  map_mul' g h := by
    apply Homeomorph.ext
    intro z
    obtain ⟨x, rfl⟩ := periodicTriple_surjective b z
    change affineTorusDiffeomorph G b hb (g * h) (periodicTriple b x) =
      affineTorusDiffeomorph G b hb g (affineTorusDiffeomorph G b hb h (periodicTriple b x))
    rw [affineTorusDiffeomorph_apply, affineTorusDiffeomorph_apply,
      affineTorusDiffeomorph_apply]
    rfl

theorem affineTorusHom_apply (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (g : G) (x : E3) :
    affineTorusHom G b hb g (periodicTriple b x) =
      periodicTriple b ((g : E3 ≃ᵃⁱ[ℝ] E3) x) :=
  affineTorusDiffeomorph_apply G b hb g x

theorem affineTorusHom_contMDiff (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (g : G) :
    ContMDiff addTripleModel addTripleModel ∞ (affineTorusHom G b hb g) :=
  (affineTorusDiffeomorph G b hb g).contMDiff

theorem affineTorusHom_symm_contMDiff (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3))
    (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) (g : G) :
    ContMDiff addTripleModel addTripleModel ∞ (affineTorusHom G b hb g).symm :=
  (affineTorusDiffeomorph G b hb g).symm.contMDiff

theorem affineTorusHom_ker (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (b : Basis (Fin 3) ℝ E3)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G) :
    (affineTorusHom G b hb).ker = affineTranslationKernel G := by
  ext g
  change affineTorusHom G b hb g = 1 ↔ (g : E3 ≃ᵃⁱ[ℝ] E3).linearIsometryEquiv = 1
  constructor
  · intro hg
    have hm (x : E3) : (g : E3 ≃ᵃⁱ[ℝ] E3) x - x ∈ affineTranslationModule G := by
      apply (periodicTriple_eq_iff_sub_mem_affineTranslationModule (hb := hb)).mp
      rw [← affineTorusHom_apply G b hb g x, hg]
      rfl
    let L := affineTranslationModule G
    let instTranslationDiscrete : DiscreteTopology L := by
      let e : L ≃ₜ Submodule.span ℤ (Set.range b) :=
        Homeomorph.setCongr (congrArg (fun K : Submodule ℤ E3 => (K : Set E3)) hb.symm)
      exact DiscreteTopology.of_continuous_injective e.continuous e.injective
    let δ : E3 → L := fun x => ⟨(g : E3 ≃ᵃⁱ[ℝ] E3) x - x, hm x⟩
    have hδ : Continuous δ :=
      ((g : E3 ≃ᵃⁱ[ℝ] E3).continuous.sub continuous_id).subtype_mk hm
    have hc (x : E3) : (g : E3 ≃ᵃⁱ[ℝ] E3) x - x = (g : E3 ≃ᵃⁱ[ℝ] E3) 0 := by
      have he : δ x = δ 0 := PreconnectedSpace.constant inferInstance hδ
      simpa only [δ, sub_zero] using congrArg Subtype.val he
    apply LinearIsometryEquiv.ext
    intro x
    change (g : E3 ≃ᵃⁱ[ℝ] E3).linearIsometryEquiv x = x
    have he := hc x
    rw [affineIsometry_apply] at he
    linear_combination (norm := abel) he
  · intro hg
    have ht : (g : E3 ≃ᵃⁱ[ℝ] E3) =
        AffineIsometryEquiv.constVAdd ℝ E3 ((g : E3 ≃ᵃⁱ[ℝ] E3) 0) := by
      apply AffineIsometryEquiv.ext
      intro x
      rw [affineIsometry_apply, hg]
      simp [AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, add_comm]
    have hzero : (g : E3 ≃ᵃⁱ[ℝ] E3) 0 ∈ affineTranslationModule G := by
      change AffineIsometryEquiv.constVAdd ℝ E3 ((g : E3 ≃ᵃⁱ[ℝ] E3) 0) ∈ G
      rw [← ht]
      exact g.property
    apply Homeomorph.ext
    intro z
    obtain ⟨x, rfl⟩ := periodicTriple_surjective b z
    rw [affineTorusHom_apply]
    apply Eq.symm
    apply (periodicTriple_eq_iff_sub_mem_affineTranslationModule (hb := hb)).mpr
    have hdelta : (g : E3 ≃ᵃⁱ[ℝ] E3) x - x = (g : E3 ≃ᵃⁱ[ℝ] E3) 0 := by
      rw [affineIsometry_apply (g : E3 ≃ᵃⁱ[ℝ] E3) x, hg]
      change x + (g : E3 ≃ᵃⁱ[ℝ] E3) 0 - x = (g : E3 ≃ᵃⁱ[ℝ] E3) 0
      abel
    rw [hdelta]
    exact hzero

section CyclicCoordinate

variable {V : Type*} [instV : NormedAddCommGroup V]
  [instInner : InnerProductSpace ℝ V] [instFD : FiniteDimensional ℝ V]

open DifferentialGeometry.Geometry.FlatEuclidean

theorem exists_cyclicAffine_planeCoordinate {ι : Type*} [instIndex : Finite ι]
    (hdim : finrank ℝ V = 3) (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) (b : Basis ι ℝ V)
    (hb : Submodule.span ℤ (Set.range b) = affineTranslationModule G)
    (g : G) (hg : g ≠ 1) (hfree : ∀ γ : G, γ ≠ 1 → ∀ x, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (p : ℕ) (hp : 0 < p) (horder : g.val.linearIsometryEquiv ^ p = 1)
    (hcyclic : ∀ γ : G, ∃ k : ℤ,
      γ.val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ k) :
    ∃ ell : V →L[ℝ] ℝ, Surjective ell ∧
      (∀ γ : G, ∀ v, ell (γ.val.linearIsometryEquiv v) = ell v) ∧
      (∀ γ : G, ∃ m : ℤ, ell (γ.val 0) = m) ∧
      ∀ γ : G, ell (γ.val 0) = 0 → ∀ x, γ.val x = x + γ.val 0 := by
  obtain ⟨ell, hel, hlin, hint, _hlat⟩ :=
    DifferentialGeometry.Topology.Covering.exists_invariant_integer_covector G b hb g (hfree g hg) p hp horder hcyclic
  have hspan : Submodule.span ℝ (affineTranslationModule G : Set V) = ⊤ := by
    rw [← hb, Submodule.span_span_of_tower, b.span_eq]
  obtain ⟨a, ha, hasurj, _hker, haint, _hprim⟩ :=
    DifferentialGeometry.Geometry.Exponential.exists_primitive_affine_covector G ell hel hlin hint hspan
  let ell' : V →L[ℝ] ℝ := a • ell
  have hlin' (γ : G) (v : V) : ell' (γ.val.linearIsometryEquiv v) = ell' v := by
    change a * ell (γ.val.linearIsometryEquiv v) = a * ell v
    rw [hlin]
  refine ⟨ell', hasurj, hlin', haint, ?_⟩
  intro γ hzero x
  by_cases he : γ = 1
  · subst γ
    simp
  · exact affine_translation_of_zero_coordinate hdim ell' hasurj γ.val
      (hlin' γ) hzero (hdet γ) (hfree γ he) x

theorem exists_cyclicFreeAction_planeCoordinate (hdim : finrank ℝ V = 3)
    (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : V, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (g : G) (hg : g ≠ 1)
    (hcyclic : ∀ γ : G, ∃ k : ℤ,
      γ.val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ k) :
    ∃ ell : V →L[ℝ] ℝ, Surjective ell ∧
      (∀ γ : G, ∀ v, ell (γ.val.linearIsometryEquiv v) = ell v) ∧
      (∀ γ : G, ∃ m : ℤ, ell (γ.val 0) = m) ∧
      ∀ γ : G, ell (γ.val 0) = 0 → ∀ x, γ.val x = x + γ.val 0 := by
  obtain ⟨b, hb, hfinite⟩ := exists_bieberbach_lattice G hdisc hcov hfree
  let φ := affineLinearHom.comp G.subtype
  let instQuotient : Finite (G ⧸ φ.ker) := hfinite
  let instRange : Finite φ.range :=
    Finite.of_equiv (G ⧸ φ.ker) (QuotientGroup.quotientKerEquivRange φ).toEquiv
  let a : φ.range := ⟨φ g, ⟨g, rfl⟩⟩
  obtain ⟨p, hp, hporder⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  have horder : g.val.linearIsometryEquiv ^ p = 1 := congrArg Subtype.val hporder
  exact exists_cyclicAffine_planeCoordinate hdim G b hb g hg hfree hdet p hp horder hcyclic

theorem exists_cyclicDeck_planeCoordinate (hdim : finrank ℝ V = 3)
    (G : Subgroup (V ≃ᵃⁱ[ℝ] V)) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖(a : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ B})
    (hcov : ∀ x : V, ∃ k : G, ‖x - (k : V ≃ᵃⁱ[ℝ] V) 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : V, γ.val x ≠ x)
    (hdet : ∀ γ : G, 0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (hcyclic : IsCyclic (affineLinearHom.comp G.subtype).range) :
    ∃ ell : V →L[ℝ] ℝ, Surjective ell ∧
      (∀ γ : G, ∀ v, ell (γ.val.linearIsometryEquiv v) = ell v) ∧
      (∀ γ : G, ∃ m : ℤ, ell (γ.val 0) = m) ∧
      ∀ γ : G, ell (γ.val 0) = 0 → ∀ x, γ.val x = x + γ.val 0 := by
  classical
  let φ := affineLinearHom.comp G.subtype
  let instCyclic : IsCyclic φ.range := hcyclic
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := φ.range)
  obtain ⟨g, hg⟩ := a.property
  have hgen (γ : G) : ∃ k : ℤ,
      γ.val.linearIsometryEquiv = g.val.linearIsometryEquiv ^ k := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (ha ⟨φ γ, ⟨γ, rfl⟩⟩)
    refine ⟨k, ?_⟩
    have hv := congrArg Subtype.val hk
    change a.val ^ k = φ γ at hv
    rw [← hg] at hv
    exact hv.symm
  by_cases hgone : g = 1
  · have htrivial (γ : G) : γ.val.linearIsometryEquiv = 1 := by
      obtain ⟨k, hk⟩ := hgen γ
      rw [hk, hgone]
      change (1 : V ≃ₗᵢ[ℝ] V) ^ k = 1
      simp
    obtain ⟨b, hb, _hf⟩ := exists_bieberbach_lattice G hdisc hcov hfree
    let i : Fin (finrank ℝ V) := ⟨0, by omega⟩
    have hbi : b i ∈ affineTranslationModule G := by
      rw [← hb]
      exact Submodule.subset_span ⟨i, rfl⟩
    let g' : G := ⟨AffineIsometryEquiv.constVAdd ℝ V (b i), hbi⟩
    have hg' : g' ≠ 1 := by
      intro he
      have hz := congrArg (fun a : G => a.val 0) he
      have hb0 : b i = 0 := by simpa [g'] using hz
      exact b.ne_zero i hb0
    have hgen' (γ : G) : ∃ k : ℤ,
        γ.val.linearIsometryEquiv = g'.val.linearIsometryEquiv ^ k := by
      exact ⟨0, by simpa using htrivial γ⟩
    exact exists_cyclicFreeAction_planeCoordinate hdim G hdisc hcov hfree hdet g' hg' hgen'
  · exact exists_cyclicFreeAction_planeCoordinate hdim G hdisc hcov hfree hdet g hgone hgen

end CyclicCoordinate

end DifferentialGeometry.Geometry.FlatSurface

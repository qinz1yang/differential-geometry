/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.CoarseGeometry.PseudoIsometry
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.ContinuousAction
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Metric
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.StabilizerCompactness
import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Transitivity
import DifferentialGeometry.Geometry.Comparison.FiniteSubgroupFixedPoint

open DifferentialGeometry.ProjectiveOrthogonalGroup

namespace DifferentialGeometry.EquivariantMap

open DifferentialGeometry.Hyperbolic
open DifferentialGeometry.HyperbolicAction
open DifferentialGeometry.HyperbolicFaithful
open DifferentialGeometry.HyperbolicTransitive
open DifferentialGeometry.StabilizerCompact
open DifferentialGeometry.ContinuousAction
open Matrix

variable {n : ℕ}

@[instance_reducible]
noncomputable def subAction (hn : 1 ≤ n) (Γ : Subgroup (PO n 1)) : MulAction Γ (HUpper n) :=
  letI := poMulAction hn
  MulAction.compHom _ Γ.subtype

theorem subAction_smul (hn : 1 ≤ n) (Γ : Subgroup (PO n 1)) (γ : Γ) (x : HUpper n) :
    let := subAction hn Γ
    let := poMulAction hn
    γ • x = (γ : PO n 1) • x := rfl

theorem isCompact_stabilizer (hn : 1 ≤ n) (x : HUpper n) :
    letI := poMulAction hn
    IsCompact {g : PO n 1 | g • x = x} := by
  let := poMulAction hn
  obtain ⟨g₀, hg₀⟩ := exists_po_smul_basepoint hn x
  have hg₀' : g₀ • (basepointH : HUpper n) = x := hg₀
  have hset : {g : PO n 1 | g • x = x}
      = (fun h => g₀ * h * g₀⁻¹) '' {h : PO n 1 | h • (basepointH : HUpper n) = basepointH} := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hh
      refine ⟨g₀⁻¹ * h * g₀, ?_, by group⟩
      show (g₀⁻¹ * h * g₀) • (basepointH : HUpper n) = basepointH
      rw [mul_smul, mul_smul, hg₀', hh, ← hg₀', smul_smul, inv_mul_cancel, one_smul]
    · rintro ⟨h', hh', rfl⟩
      show (g₀ * h' * g₀⁻¹) • x = x
      rw [← hg₀']
      have e0 : g₀⁻¹ • (g₀ • (basepointH : HUpper n)) = basepointH := by
        rw [smul_smul, inv_mul_cancel, one_smul]
      rw [mul_smul, mul_smul, e0, hh']
  rw [hset]
  exact (isCompact_stabilizer_basepoint hn).image
    ((continuous_const_mul g₀).mul_const g₀⁻¹)

theorem finite_stabilizer (hn : 1 ≤ n) (Γ : Subgroup (PO n 1))
    (disc : IsDiscrete (SetLike.coe Γ)) (x : HUpper n) :
    Finite ↥(@MulAction.stabilizer Γ (HUpper n) _ (subAction hn Γ) x) := by
  let := poMulAction hn
  let := subAction hn Γ
  have hSclosed : IsClosed {g : PO n 1 | g • x = x} := by
    have hcont : Continuous fun g : PO n 1 => g • x :=
      (continuous_po_smul hn).comp (Continuous.prodMk continuous_id continuous_const)
    exact isClosed_singleton.preimage hcont
  have hTcompact : IsCompact (SetLike.coe Γ ∩ {g : PO n 1 | g • x = x}) :=
    (isCompact_stabilizer hn x).of_isClosed_subset
      ((DifferentialGeometry.ProjectiveOrthogonalGroup.Center.isClosed_of_discrete hn Γ disc).inter hSclosed) Set.inter_subset_right
  have hTfin : (SetLike.coe Γ ∩ {g : PO n 1 | g • x = x} : Set (PO n 1)).Finite :=
    hTcompact.finite (disc.mono Set.inter_subset_left)
  have hrange : Set.range (fun γ : ↥(MulAction.stabilizer Γ x) => ((γ : Γ) : PO n 1))
      = (SetLike.coe Γ ∩ {g : PO n 1 | g • x = x}) := by
    ext g
    constructor
    · rintro ⟨γ, rfl⟩
      refine ⟨(γ : Γ).prop, ?_⟩
      have hγ := γ.prop
      rw [MulAction.mem_stabilizer_iff] at hγ
      rw [subAction_smul] at hγ
      exact hγ
    · rintro ⟨hgΓ, hgx⟩
      refine ⟨⟨⟨g, hgΓ⟩, ?_⟩, rfl⟩
      rw [MulAction.mem_stabilizer_iff, subAction_smul]
      exact hgx
  have : Finite (Set.range (fun γ : ↥(MulAction.stabilizer Γ x) => ((γ : Γ) : PO n 1))) := by
    rw [hrange]
    exact hTfin
  exact Finite.of_injective_finite_range (fun a b h => Subtype.ext (Subtype.ext h))

noncomputable def orbitRadius (hn : 1 ≤ n) (F : Subgroup (PO n 1)) [Fintype ↥F] : ℝ :=
  letI := poMulAction hn
  Finset.univ.sup' ⟨1, Finset.mem_univ 1⟩
    (fun f : ↥F => dist basepointH ((f : PO n 1) • (basepointH : HUpper n)))

theorem dist_le_orbitRadius (hn : 1 ≤ n) (F : Subgroup (PO n 1)) [Fintype ↥F] (f : ↥F) :
    letI := poMulAction hn
    dist basepointH ((f : PO n 1) • (basepointH : HUpper n)) ≤ orbitRadius hn F := by
  let := poMulAction hn
  exact Finset.le_sup'
    (fun f : ↥F => dist basepointH ((f : PO n 1) • (basepointH : HUpper n))) (Finset.mem_univ f)

theorem orbitRadius_nonneg (hn : 1 ≤ n) (F : Subgroup (PO n 1)) [Fintype ↥F] :
    0 ≤ orbitRadius hn F := by
  let := poMulAction hn
  exact dist_nonneg.trans (dist_le_orbitRadius hn F 1)

theorem exists_fixed_point_of_finite_subgroup (hn : 1 ≤ n) (F : Subgroup (PO n 1))
    [Fintype ↥F] :
    letI := poMulAction hn
    ∃ y : HUpper n, (∀ g : PO n 1, g ∈ F → g • y = y)
      ∧ ∀ f₀ : ↥F, dist y ((f₀ : PO n 1) • (basepointH : HUpper n))
          ≤ orbitRadius hn F := by
  classical
  let := poMulAction hn
  let A : MulAction ↥F (HUpper n) := subAction hn F
  have hact : ∀ g : ↥F, Isometry (fun y : HUpper n => A.smul g y) := by
    intro g
    apply Isometry.of_dist_eq
    intro x y
    rw [show A.smul g x = (g : PO n 1) • x by exact subAction_smul hn F g x,
      show A.smul g y = (g : PO n 1) • y by exact subAction_smul hn F g y]
    exact po_dist_smul hn (g : PO n 1) x y
  have hD : ∀ g : ↥F, dist basepointH (A.smul g basepointH) ≤ orbitRadius hn F := by
    intro g
    rw [show A.smul g basepointH = (g : PO n 1) • (basepointH : HUpper n) by
      exact subAction_smul hn F g basepointH]
    exact dist_le_orbitRadius hn F g
  obtain ⟨y, hfix, hbound⟩ :=
    @exists_fixed_point_dist_le_of_isometric_action n ↥F _ A (inferInstance : Finite ↥F)
      hn basepointH hact (orbitRadius hn F) hD
  refine ⟨y, ?_, ?_⟩
  · intro g hg
    change (g : PO n 1) • y = y
    have h := hfix ⟨g, hg⟩
    rw [subAction_smul hn F ⟨g, hg⟩ y] at h
    exact h
  · intro f
    have h := hbound f
    rw [subAction_smul hn F f (basepointH : HUpper n)] at h
    exact h


section EquivariantMap

variable (hn : 1 ≤ n) (Γ Λ : Subgroup (PO n 1)) (f : Γ ≃* Λ)

def fpo : Γ →* PO n 1 := Λ.subtype.comp f.toMonoidHom

theorem fpo_apply (γ : Γ) : fpo Γ Λ f γ = ((f γ : Λ) : PO n 1) := rfl

noncomputable def orbRep (x : HUpper n) : HUpper n :=
  letI := subAction hn Γ
  Quotient.out (⟦x⟧ : MulAction.orbitRel.Quotient Γ (HUpper n))

theorem orbRep_spec (x : HUpper n) :
    letI := subAction hn Γ
    ∃ γ : Γ, γ • orbRep hn Γ x = x := by
  let := subAction hn Γ
  have h : (⟦orbRep hn Γ x⟧ : MulAction.orbitRel.Quotient Γ (HUpper n)) = ⟦x⟧ :=
    Quotient.out_eq' _
  have h2 : (orbRep hn Γ x) ∈ MulAction.orbit Γ x := Quotient.eq'.mp h
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp h2
  exact ⟨γ⁻¹, by rw [← hγ, smul_smul, inv_mul_cancel, one_smul]⟩

theorem orbRep_smul (δ : Γ) (x : HUpper n) :
    letI := subAction hn Γ
    orbRep hn Γ (δ • x) = orbRep hn Γ x := by
  let := subAction hn Γ
  change Quotient.out (⟦δ • x⟧ : MulAction.orbitRel.Quotient Γ (HUpper n)) = _
  congr 1
  exact Quotient.eq'.mpr (MulAction.mem_orbit x δ)

noncomputable def stabImage (r : HUpper n) : Subgroup (PO n 1) :=
  Subgroup.map Λ.subtype
    (Subgroup.map f.toMonoidHom (@MulAction.stabilizer Γ (HUpper n) _ (subAction hn Γ) r))

theorem finite_subgroupMap {G G' : Type*} [Group G] [Group G'] (φ : G →* G')
    (H : Subgroup G) [Finite ↥H] : Finite ↥(Subgroup.map φ H) := by
  have hsurj : Function.Surjective
      (fun x : ↥H => (⟨φ x, Subgroup.mem_map.mpr ⟨x, x.prop, rfl⟩⟩ : ↥(Subgroup.map φ H))) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨⟨x, hx⟩, rfl⟩
  exact Finite.of_surjective _ hsurj

theorem finite_stabImage (disc_Γ : IsDiscrete (SetLike.coe Γ)) (r : HUpper n) :
    Finite ↥(stabImage hn Γ Λ f r) := by
  have := finite_stabilizer hn Γ disc_Γ r
  have := finite_subgroupMap f.toMonoidHom
    (@MulAction.stabilizer Γ (HUpper n) _ (subAction hn Γ) r)
  exact finite_subgroupMap Λ.subtype
    (Subgroup.map f.toMonoidHom (@MulAction.stabilizer Γ (HUpper n) _ (subAction hn Γ) r))

noncomputable def stabFix (disc_Γ : IsDiscrete (SetLike.coe Γ)) (r : HUpper n) : HUpper n :=
  letI := finite_stabImage hn Γ Λ f disc_Γ r
  letI := Fintype.ofFinite ↥(stabImage hn Γ Λ f r)
  Classical.choose (exists_fixed_point_of_finite_subgroup hn (stabImage hn Γ Λ f r))

theorem stabFix_spec (disc_Γ : IsDiscrete (SetLike.coe Γ)) (r : HUpper n) (s : Γ)
    (hs : s ∈ @MulAction.stabilizer Γ (HUpper n) _ (subAction hn Γ) r) :
    letI := poMulAction hn
    fpo Γ Λ f s • stabFix hn Γ Λ f disc_Γ r = stabFix hn Γ Λ f disc_Γ r := by
  let := poMulAction hn
  let := finite_stabImage hn Γ Λ f disc_Γ r
  let := Fintype.ofFinite ↥(stabImage hn Γ Λ f r)
  have hspec := (Classical.choose_spec
    (exists_fixed_point_of_finite_subgroup hn (stabImage hn Γ Λ f r))).1
  apply hspec
  change Λ.subtype (f s) ∈ stabImage hn Γ Λ f r
  exact Subgroup.mem_map.mpr ⟨f s, Subgroup.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩

noncomputable def equivMap (disc_Γ : IsDiscrete (SetLike.coe Γ)) (x : HUpper n) : HUpper n :=
  letI := poMulAction hn
  fpo Γ Λ f (Classical.choose (orbRep_spec hn Γ x)) • stabFix hn Γ Λ f disc_Γ (orbRep hn Γ x)

theorem equivMap_isFEquivariant (disc_Γ : IsDiscrete (SetLike.coe Γ)) :
    PseudoIsometry.IsFEquivariant f hn (equivMap hn Γ Λ f disc_Γ) := by
  let := poMulAction hn
  let := subAction hn Γ
  intro δ x
  change equivMap hn Γ Λ f disc_Γ (δ • x) = fpo Γ Λ f δ • equivMap hn Γ Λ f disc_Γ x
  set r : HUpper n := orbRep hn Γ x with hrdef
  set γ₁ : Γ := Classical.choose (orbRep_spec hn Γ (δ • x))
  set γ₂ : Γ := Classical.choose (orbRep_spec hn Γ x)
  have hγ₁ : γ₁ • r = δ • x := by
    have h := Classical.choose_spec (orbRep_spec hn Γ (δ • x))
    rw [← show γ₁ = Classical.choose (orbRep_spec hn Γ (δ • x)) from rfl] at h
    rw [orbRep_smul hn Γ δ x] at h
    exact h
  have hγ₂ : γ₂ • r = x := Classical.choose_spec (orbRep_spec hn Γ x)
  have hstab : ((δ * γ₂)⁻¹ * γ₁ : Γ) ∈ MulAction.stabilizer Γ r := by
    rw [MulAction.mem_stabilizer_iff]
    rw [subAction_smul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_mul, mul_smul]
    have e2 : (γ₁ : PO n 1) • r = (δ : PO n 1) • x := by
      rw [← subAction_smul hn Γ γ₁ r, ← subAction_smul hn Γ δ x]
      exact hγ₁
    have hγ₂' : (γ₂ : PO n 1) • r = x := by
      rw [← subAction_smul]
      exact hγ₂
    have e3 : (δ : PO n 1) • x = ((δ : PO n 1) * (γ₂ : PO n 1)) • r := by
      rw [← hγ₂', smul_smul]
    rw [e2, e3, smul_smul, inv_mul_cancel, one_smul]
  have hfix := stabFix_spec hn Γ Λ f disc_Γ r _ hstab
  have hγ₁eq : fpo Γ Λ f γ₁ • stabFix hn Γ Λ f disc_Γ r
      = fpo Γ Λ f (δ * γ₂) • stabFix hn Γ Λ f disc_Γ r := by
    have h1 : fpo Γ Λ f (((δ * γ₂)⁻¹ * γ₁ : Γ)) • (stabFix hn Γ Λ f disc_Γ r)
        = stabFix hn Γ Λ f disc_Γ r := hfix
    rw [map_mul, map_inv] at h1
    have h2 : fpo Γ Λ f (δ * γ₂) •
        (((fpo Γ Λ f (δ * γ₂))⁻¹ * fpo Γ Λ f γ₁) • stabFix hn Γ Λ f disc_Γ r)
        = fpo Γ Λ f γ₁ • stabFix hn Γ Λ f disc_Γ r := by
      rw [smul_smul, mul_inv_cancel_left]
    rw [h1] at h2
    exact h2.symm
  change fpo Γ Λ f γ₁ • stabFix hn Γ Λ f disc_Γ (orbRep hn Γ (δ • x))
    = fpo Γ Λ f δ • (fpo Γ Λ f γ₂ • stabFix hn Γ Λ f disc_Γ (orbRep hn Γ x))
  rw [orbRep_smul hn Γ δ x, ← hrdef, hγ₁eq, map_mul, mul_smul]

end EquivariantMap

theorem exists_fEquivariant (hn : 1 ≤ n) (Γ Λ : Subgroup (PO n 1))
    (disc_Γ : IsDiscrete (SetLike.coe Γ)) (f : Γ ≃* Λ) :
    ∃ Φ : HUpper n → HUpper n, PseudoIsometry.IsFEquivariant f hn Φ :=
  ⟨equivMap hn Γ Λ f disc_Γ, equivMap_isFEquivariant hn Γ Λ f disc_Γ⟩

end DifferentialGeometry.EquivariantMap

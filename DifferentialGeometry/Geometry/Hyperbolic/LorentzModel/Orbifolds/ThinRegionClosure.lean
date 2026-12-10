module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections
public import DifferentialGeometry.Topology.GroupAction.Quotient
public import DifferentialGeometry.Topology.GroupAction.Saturation

@[expose] public section

open scoped Pointwise

noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds

open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel (poMulAction)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary (BoundaryH poBoundaryMulAction)
open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer interiorHomeomorph)
open DifferentialGeometry.ElementaryEnds (mem_setStabilizer)

variable {n : ℕ} (hn : 1 ≤ n) (Γ : Subgroup (PO n 1))

local notation "Q" => @MulAction.orbitRel.Quotient Γ (HUpper n) _ (EquivariantMaps.subAction hn Γ)
local notation "π" => Quotient.mk (@MulAction.orbitRel Γ (HUpper n) _ (EquivariantMaps.subAction hn Γ))

section Saturation

variable (hΓ : IsDiscrete (SetLike.coe Γ)) {r : ℝ} {S : Set (BoundaryH n)}
  {A : Set (HUpper n)}

local notation "P" => endStabilizer hn Γ S

include hΓ in
theorem isClosed_saturation_of_subset_thinRegion (hA : IsClosed A)
    (hsub : A ⊆ thinRegion hn Γ r S)
    (hinv : ∀ γ : P, ∀ p ∈ A, (poMulAction hn).smul (γ : PO n 1) p ∈ A) :
    IsClosed (⋃ γ : Γ, (fun p => (poMulAction hn).smul (γ : PO n 1) p) '' A) := by
  let := poMulAction hn
  let := poBoundaryMulAction hn
  let := EquivariantMaps.subAction hn Γ
  have hcont : ContinuousConstSMul Γ (HUpper n) :=
    ⟨fun γ => (ContinuousAction.continuous_po_smul hn).comp
      (continuous_const.prodMk continuous_id)⟩
  refine @DifferentialGeometry.GroupAction.isClosed_saturation_of_subset_locallyFinite
    Γ (HUpper n) (Set (BoundaryH n)) _ _ _ hcont _ (thinRegion hn Γ r)
    (locallyFinite_thinRegion hn Γ hΓ r) ?_ A hA S hsub ?_
  · intro γ T
    exact image_thinRegion hn Γ r T γ
  · intro γ hγ x hx
    have hγS : (fun ξ : BoundaryH n => (poBoundaryMulAction hn).smul (γ : PO n 1) ξ) '' S = S := by
      rw [MulAction.mem_stabilizer_iff] at hγ
      rw [Subgroup.smul_def] at hγ
      change (fun ξ : BoundaryH n => (poBoundaryMulAction hn).smul (γ : PO n 1) ξ) '' S = S at hγ
      exact hγ
    let a : P := ⟨γ, γ.property, (mem_setStabilizer hn S (γ : PO n 1)).mpr hγS⟩
    change (poMulAction hn).smul (γ : PO n 1) x ∈ A
    exact hinv a x hx

include hΓ in
theorem isClosed_quotient_of_subset_thinRegion (hA : IsClosed A)
    (hsub : A ⊆ thinRegion hn Γ r S)
    (hinv : ∀ γ : P, ∀ p ∈ A, (poMulAction hn).smul (γ : PO n 1) p ∈ A) :
    IsClosed (π '' A) := by
  let := poMulAction hn
  let := EquivariantMaps.subAction hn Γ
  exact DifferentialGeometry.GroupAction.isClosed_orbitImage_of_isClosed_saturation A
    (isClosed_saturation_of_subset_thinRegion hn Γ hΓ hA hsub hinv)

end Saturation

section Inclusion

variable (S : Set (BoundaryH n)) (A : Set (HUpper n))

local notation "P" => endStabilizer hn Γ S
local notation "πP" => Quotient.mk (@MulAction.orbitRel P (HUpper n) _ (EquivariantMaps.subAction hn P))

def stabilizerQuotientInclusion : C(πP '' A, Q) := by
  let := EquivariantMaps.subAction hn Γ
  let := EquivariantMaps.subAction hn P
  let f := (ContinuousMap.id (HUpper n)).orbitQuotientMap
    (Subgroup.inclusion (show P ≤ Γ from inf_le_left)) (by intro γ x; rfl)
  exact f.comp ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem stabilizerQuotientInclusion_mk (p : HUpper n) (hp : p ∈ A) :
    stabilizerQuotientInclusion hn Γ S A ⟨πP p, ⟨p, hp, rfl⟩⟩ = π p := rfl

theorem range_stabilizerQuotientInclusion :
    Set.range (stabilizerQuotientInclusion hn Γ S A) = π '' A := by
  ext z
  constructor
  · rintro ⟨⟨q, p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨πP p, ⟨p, hp, rfl⟩⟩, rfl⟩

theorem isClosedEmbedding_stabilizerQuotientInclusion (hΓ : IsDiscrete (SetLike.coe Γ))
    {r : ℝ} (hA : IsClosed A) (hsub : A ⊆ thinRegion hn Γ r S)
    (hinv : ∀ γ : P, ∀ p ∈ A, (poMulAction hn).smul (γ : PO n 1) p ∈ A) :
    _root_.Topology.IsClosedEmbedding (stabilizerQuotientInclusion hn Γ S A) := by
  apply _root_.Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (stabilizerQuotientInclusion hn Γ S A).continuous
  · rintro ⟨q, p, hp, rfl⟩ ⟨q', p', hp', rfl⟩ h
    change π p = π p' at h
    obtain ⟨γ, hγ⟩ := Quotient.exact h
    have hleft := smul_mem_thinRegion hn Γ r (hsub hp') γ
    change (poMulAction hn).smul (γ : PO n 1) p' = p at hγ
    rw [hγ] at hleft
    have hright := hsub hp
    let _ := hright.1
    have hlabel := hleft.2.unique
      (hΓ.mono (Orbifolds.closedSmallSubgroup_le hn Γ r p)) hright.2
    apply Subtype.ext
    exact Quotient.sound ⟨⟨γ, γ.property, (mem_setStabilizer hn S γ).mpr hlabel⟩, hγ⟩
  · intro C hC
    have hpre : πP ⁻¹' (πP '' A) = A := by
      apply Set.Subset.antisymm
      · rintro p ⟨q, hq, he⟩
        obtain ⟨γ, hγ⟩ := Quotient.exact he.symm
        exact hγ ▸ hinv γ q hq
      · exact Set.subset_preimage_image _ _
    have hPA : IsClosed (πP '' A) := by
      let := EquivariantMaps.subAction hn P
      have hsat : IsClosed (⋃ γ : P, γ • A) := by
        have hunion : (⋃ γ : P, γ • A) = A := by
          apply Set.Subset.antisymm
          · intro x hx
            obtain ⟨γ, hx⟩ := Set.mem_iUnion.mp hx
            obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.mp hx
            change (poMulAction hn).smul (γ : PO n 1) a ∈ A
            exact hinv γ a ha
          · intro x hx
            exact Set.mem_iUnion.mpr ⟨1, by simpa using hx⟩
        rw [hunion]
        exact hA
      exact DifferentialGeometry.GroupAction.isClosed_orbitImage_of_isClosed_saturation A hsat
    let B : Set (HUpper n) := πP ⁻¹' (Subtype.val '' C)
    have hB : IsClosed B :=
      (hPA.isClosedMap_subtype_val C hC).preimage continuous_quotient_mk'
    have hBsub : B ⊆ A := by
      intro p hp
      rw [← hpre]
      obtain ⟨q, _, he⟩ := hp
      change πP p ∈ πP '' A
      rw [← he]
      exact q.property
    have hBinv (γ : P) (p : HUpper n) (hp : p ∈ B) :
        (poMulAction hn).smul (γ : PO n 1) p ∈ B := by
      change πP ((poMulAction hn).smul (γ : PO n 1) p) ∈ Subtype.val '' C
      have he : πP ((poMulAction hn).smul (γ : PO n 1) p) = πP p :=
        Quotient.sound ⟨γ, rfl⟩
      rw [he]
      exact hp
    have he : (stabilizerQuotientInclusion hn Γ S A) '' C = π '' B := by
      ext z
      constructor
      · rintro ⟨⟨q, p, hp, rfl⟩, hCp, rfl⟩
        exact ⟨p, ⟨⟨πP p, ⟨p, hp, rfl⟩⟩, hCp, rfl⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨q, hCq, he⟩ := hp
        refine ⟨q, hCq, ?_⟩
        have hq : q = ⟨πP p, ⟨p, hBsub ⟨q, hCq, he⟩, rfl⟩⟩ := Subtype.ext he
        rw [hq]
        rfl
    rw [he]
    exact isClosed_quotient_of_subset_thinRegion hn Γ hΓ hB (hBsub.trans hsub) hBinv

end Inclusion

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds

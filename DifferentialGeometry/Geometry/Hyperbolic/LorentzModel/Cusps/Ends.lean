module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.Correspondence
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.Truncation
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.Cylinder
public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Orbifolds.ThinRegionClosure
public import DifferentialGeometry.Topology.Ends.Cylindrical

@[expose] public section

section


noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary (BoundaryH poBoundaryMulAction)
open MeasureTheory (HasFundamentalDomain covolume)

section

variable {n : ℕ}

abbrev Cusp (hn : 1 ≤ n) (Γ : Subgroup (PO n 1)) : Type :=
  letI := poBoundaryMulAction hn
  letI : MulAction Γ (BoundaryH n) := MulAction.compHom _ Γ.subtype
  Quotient ((MulAction.orbitRel Γ (BoundaryH n)).comap
    (Subtype.val : {ξ : BoundaryH n // IsCuspCenter hn Γ ξ} → BoundaryH n))

def Cusp.mk {hn : 1 ≤ n} {Γ : Subgroup (PO n 1)}
    (ξ : {ξ : BoundaryH n // IsCuspCenter hn Γ ξ}) : Cusp hn Γ :=
  Quotient.mk _ ξ

theorem Cusp.mk_eq_mk_iff {hn : 1 ≤ n} {Γ : Subgroup (PO n 1)}
    (ξ η : {ξ : BoundaryH n // IsCuspCenter hn Γ ξ}) :
    Cusp.mk ξ = Cusp.mk η ↔
      ∃ γ : Γ, (poBoundaryMulAction hn).smul (γ : PO n 1) η.val = ξ.val :=
  Quotient.eq

def cuspCount (hn : 1 ≤ n) (Γ : Subgroup (PO n 1)) : ℕ∞ :=
  ENat.card (Cusp hn Γ)

end

namespace FiniteCuspTruncation

open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps (Cusp IsCuspCenter cuspCount)

variable {n : ℕ} {hn : 1 ≤ n} {Γ : Subgroup (PO n 1)} {r ε : ℝ}

def cuspEquiv (D : FiniteCuspTruncation hn Γ r) (hdim : 3 ≤ n)
    (hΓ : IsDiscrete (SetLike.coe Γ)) [HasFundamentalDomain Γ (PO n 1)]
    (hcov : covolume Γ (PO n 1) ≠ ⊤) (hr : 0 < r) (hre : r < ε)
    (hgeom : ∀ x : Hyperbolic.HUpper n,
      LorentzModel.Boundary.ElementaryGeometry hn (Margulis.smallSubgroup hn Γ ε x)) :
    D.centers ≃ Cusp hn Γ := by
  let f : D.centers → Cusp hn Γ := fun ξ => Cusp.mk
    ⟨ξ.val, Cusps.isCuspCenter_of_thinRegion hn hdim Γ hΓ hcov hr hre hgeom
      (D.region_nonempty ξ)⟩
  apply Equiv.ofBijective f
  constructor
  · intro ξ η h
    obtain ⟨γ, hγ⟩ := (Cusp.mk_eq_mk_iff _ _).mp h
    exact (D.distinct_orbits η ξ γ hγ).symm
  · intro q
    induction q using Quotient.inductionOn with
    | _ ξ =>
      have hξ := ξ.property.thinRegion_nonempty hΓ hr
        (fun x => Orbifolds.closedSmallSubgroup_geometry hn Γ hre x (hgeom x))
      obtain ⟨γ, hγ⟩ := D.covers_centers ξ.val hξ
      refine ⟨⟨(poBoundaryMulAction hn).smul (γ : PO n 1) ξ.val, hγ⟩, ?_⟩
      exact (Cusp.mk_eq_mk_iff _ _).mpr ⟨γ, rfl⟩

@[simp] theorem cuspEquiv_apply (D : FiniteCuspTruncation hn Γ r) (hdim : 3 ≤ n)
    (hΓ : IsDiscrete (SetLike.coe Γ)) [HasFundamentalDomain Γ (PO n 1)]
    (hcov : covolume Γ (PO n 1) ≠ ⊤) (hr : 0 < r) (hre : r < ε)
    (hgeom : ∀ x : Hyperbolic.HUpper n,
      LorentzModel.Boundary.ElementaryGeometry hn (Margulis.smallSubgroup hn Γ ε x))
    (ξ : D.centers) :
    D.cuspEquiv hdim hΓ hcov hr hre hgeom ξ = Cusp.mk
      ⟨ξ.val, Cusps.isCuspCenter_of_thinRegion hn hdim Γ hΓ hcov hr hre hgeom
        (D.region_nonempty ξ)⟩ := rfl

theorem cuspCount_eq_ncard_centers (D : FiniteCuspTruncation hn Γ r) (hdim : 3 ≤ n)
    (hΓ : IsDiscrete (SetLike.coe Γ)) [HasFundamentalDomain Γ (PO n 1)]
    (hcov : covolume Γ (PO n 1) ≠ ⊤) (hr : 0 < r) (hre : r < ε)
    (hgeom : ∀ x : Hyperbolic.HUpper n,
      LorentzModel.Boundary.ElementaryGeometry hn (Margulis.smallSubgroup hn Γ ε x)) :
    cuspCount hn Γ = D.centers.ncard := by
  rw [cuspCount, ← ENat.card_congr (D.cuspEquiv hdim hΓ hcov hr hre hgeom),
    ENat.card_coe_set_eq, D.finite_centers.cast_ncard_eq]

theorem ncard_centers_eq {s δ : ℝ}
    (D : FiniteCuspTruncation hn Γ r) (E : FiniteCuspTruncation hn Γ s) (hdim : 3 ≤ n)
    (hΓ : IsDiscrete (SetLike.coe Γ)) [HasFundamentalDomain Γ (PO n 1)]
    (hcov : covolume Γ (PO n 1) ≠ ⊤) (hr : 0 < r) (hs : 0 < s)
    (hre : r < ε) (hsd : s < δ)
    (hgeomε : ∀ x : Hyperbolic.HUpper n,
      LorentzModel.Boundary.ElementaryGeometry hn (Margulis.smallSubgroup hn Γ ε x))
    (hgeomδ : ∀ x : Hyperbolic.HUpper n,
      LorentzModel.Boundary.ElementaryGeometry hn (Margulis.smallSubgroup hn Γ δ x)) :
    D.centers.ncard = E.centers.ncard := by
  exact_mod_cast (D.cuspCount_eq_ncard_centers hdim hΓ hcov hr hre hgeomε).symm.trans
    (E.cuspCount_eq_ncard_centers hdim hΓ hcov hs hsd hgeomδ)

end FiniteCuspTruncation



variable {n : ℕ}

theorem finite_cusp (hn : 1 ≤ n) (hdim : 2 ≤ n)
    (Γ : Subgroup (PO n 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    [HasFundamentalDomain Γ (PO n 1)] (hcov : covolume Γ (PO n 1) ≠ ⊤) :
    Finite (Cusp hn Γ) := by
  obtain ⟨ε, hε, hgeom⟩ := LorentzModel.Boundary.exists_margulis_geometry_constant hn
  have hr : 0 < ε / 2 := half_pos hε
  have hre : ε / 2 < ε := half_lt_self hε
  obtain ⟨A, hA, hcover⟩ := Orbifolds.exists_finite_parabolic_representatives
    hn hdim Γ hΓ hcov hr hre (hgeom Γ hΓ)
  let B := A ∩ {ξ : BoundaryH n | IsCuspCenter hn Γ ξ}
  let : Finite B := hA.inter_of_left _
  let f : B → Cusp hn Γ := fun ξ => Cusp.mk ⟨ξ.val, ξ.property.2⟩
  apply Finite.of_surjective f
  intro q
  induction q using Quotient.inductionOn with
  | _ ξ =>
    obtain ⟨γ, hγ⟩ := hcover ξ.val ξ.property
    refine ⟨⟨(poBoundaryMulAction hn).smul (γ : PO n 1) ξ.val,
      hγ, ξ.property.smul γ⟩, ?_⟩
    exact (Cusp.mk_eq_mk_iff _ _).mpr ⟨γ, rfl⟩

theorem cuspCount_lt_top (hn : 1 ≤ n) (hdim : 2 ≤ n)
    (Γ : Subgroup (PO n 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    [HasFundamentalDomain Γ (PO n 1)] (hcov : covolume Γ (PO n 1) ≠ ⊤) :
    cuspCount hn Γ < ⊤ :=
  ENat.card_lt_top.mpr (finite_cusp hn hdim Γ hΓ hcov)



end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps

end
end

section


namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Busemann (horoball)

variable {n : ℕ} {hn : 1 ≤ n} {Γ : Subgroup (PO n 1)} {r : ℝ}
  (D : FiniteCuspTruncation hn Γ r) (hΓ : IsDiscrete (SetLike.coe Γ)) (ξ : D.centers)

include hΓ in
theorem horoballQuotientInclusion_isClosedEmbedding :
    Topology.IsClosedEmbedding (D.horoballQuotientInclusion ξ) := by
  apply Orbifolds.isClosedEmbedding_stabilizerQuotientInclusion hn Γ {ξ.val}
    (horoball ξ.val (D.level ξ)) hΓ
    (isClosed_le (Horosphere.continuous_busemann ξ.val) continuous_const)
    ((D.horoball_inside ξ).trans interior_subset)
  intro γ p hp
  let δ : Γ := ⟨γ, γ.property.1⟩
  have hfix := (CrossSections.mem_endStabilizer_singleton hn Γ ξ.val γ).mp γ.property
  rw [← (D.precisely_invariant hΓ ξ δ).1 hfix.2]
  exact ⟨p, hp, rfl⟩

end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.FiniteCuspTruncation

end


noncomputable section

namespace DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal (PO)
open DifferentialGeometry.Hyperbolic (HUpper)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel (poMulAction)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Boundary (poBoundaryMulAction)
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps.CrossSections (endStabilizer)
open DifferentialGeometry.Busemann (busemann horosphere horoball)
open DifferentialGeometry.AsymptoticRays (rayTo)
open MeasureTheory (HasFundamentalDomain covolume)
open DifferentialGeometry.Topology.Ends (endCount endCount_eq_card_of_finite_cylindrical_ends)

namespace FiniteCuspTruncation

variable {n : ℕ} {hn : 1 ≤ n} {Γ : Subgroup (PO n 1)} {r : ℝ}
  (D : FiniteCuspTruncation hn Γ r) (hΓ : IsDiscrete (SetLike.coe Γ)) (ξ : D.centers)

local notation "P" => endStabilizer hn Γ (Set.singleton ξ.val)
local notation "πP" => Quotient.mk
  (@MulAction.orbitRel P (HUpper n) _ (EquivariantMaps.subAction hn P))
local notation "πΓ" => Quotient.mk
  (@MulAction.orbitRel Γ (HUpper n) _ (EquivariantMaps.subAction hn Γ))
local notation "QΓ" => @MulAction.orbitRel.Quotient Γ (HUpper n) _
  (EquivariantMaps.subAction hn Γ)

def horoballCylinderMap :
    C((πP '' horosphere ξ.val (D.level ξ)) × Set.Ici (0 : ℝ), QΓ) :=
  (D.horoballQuotientInclusion ξ).comp
    ⟨(D.horoballQuotientHomeomorph hΓ ξ).symm,
      (D.horoballQuotientHomeomorph hΓ ξ).symm.continuous⟩

@[simp] theorem horoballCylinderMap_apply_mk (p : HUpper n)
    (hp : p ∈ horosphere ξ.val (D.level ξ)) (t : Set.Ici (0 : ℝ)) :
    D.horoballCylinderMap hΓ ξ (⟨πP p, ⟨p, hp, rfl⟩⟩, t) =
      πΓ (rayTo p ξ.val t.val) := rfl

theorem horoballCylinderMap_isClosedEmbedding :
    _root_.Topology.IsClosedEmbedding (D.horoballCylinderMap hΓ ξ) :=
  (D.horoballQuotientInclusion_isClosedEmbedding hΓ ξ).comp
    (D.horoballQuotientHomeomorph hΓ ξ).symm.isClosedEmbedding

theorem horoballCylinderMap_image_pos :
    (D.horoballCylinderMap hΓ ξ) '' {z | 0 < z.2.val} =
      πΓ '' {p | busemann ξ.val p < D.level ξ} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨⟨q, p, hp, rfl⟩, t⟩, ht, rfl⟩
    refine ⟨rayTo p ξ.val t.val, ?_, rfl⟩
    change busemann ξ.val (rayTo p ξ.val t.val) < D.level ξ
    rw [Horosphere.busemann_rayTo, show busemann ξ.val p = D.level ξ from hp]
    exact sub_lt_self _ ht
  · rintro _ ⟨p, hp, rfl⟩
    have hp' : busemann ξ.val p < D.level ξ := hp
    let q : πP '' horoball ξ.val (D.level ξ) := ⟨πP p, ⟨p, by
      change busemann ξ.val p ≤ D.level ξ
      exact hp'.le, rfl⟩⟩
    refine ⟨D.horoballQuotientHomeomorph hΓ ξ q, ?_, ?_⟩
    · change 0 < D.level ξ - busemann ξ.val p
      exact sub_pos.mpr hp
    · change D.horoballQuotientInclusion ξ
        ((D.horoballQuotientHomeomorph hΓ ξ).symm
          (D.horoballQuotientHomeomorph hΓ ξ q)) = πΓ p
      rw [Homeomorph.symm_apply_apply]
      rfl

include hΓ in
theorem pairwise_disjoint_image_horoball :
    Pairwise fun ξ η : D.centers =>
      Disjoint (πΓ '' horoball ξ.val (D.level ξ)) (πΓ '' horoball η.val (D.level η)) := by
  intro ξ η hξη
  apply Set.disjoint_left.mpr
  rintro q ⟨p, hp, hpq⟩ ⟨s, hs, hsq⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact (hpq.trans hsq.symm)
  have hne : (poBoundaryMulAction hn).smul (γ : PO n 1) η.val ≠
      (poBoundaryMulAction hn).smul (1 : PO n 1) ξ.val := by
    intro h
    have hfix := h.trans ((poBoundaryMulAction hn).one_smul ξ.val)
    exact hξη (D.distinct_orbits η ξ γ hfix).symm
  have hd := D.disjoint_horoballs hΓ η ξ γ 1 hne
  exact Set.disjoint_left.mp hd ⟨s, hs, hγ⟩
    ⟨p, hp, (poMulAction hn).one_smul p⟩

theorem compl_iUnion_image_open_horoball :
    (⋃ ξ : D.centers, πΓ '' {p | busemann ξ.val p < D.level ξ})ᶜ =
      πΓ '' truncatedSet hn Γ D.centers D.level := by
  ext q
  constructor
  · intro hq
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective q
    refine ⟨p, ?_, rfl⟩
    intro hp
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hp
    obtain ⟨γ, s, hs, hsp⟩ := Set.mem_iUnion.mp hξ
    apply hq
    have hps : πΓ p = πΓ s := Quotient.sound ⟨γ, hsp⟩
    exact Set.mem_iUnion.mpr ⟨ξ, s, hs, hps.symm⟩
  · rintro ⟨p, hp, hpq⟩ hq
    obtain ⟨ξ, s, hs, hsq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨γ, hγ⟩ := Quotient.exact (hpq.trans hsq.symm)
    exact hp (Set.mem_iUnion.mpr ⟨ξ, Set.mem_iUnion.mpr ⟨γ, s, hs, hγ⟩⟩)

include hΓ in
theorem endCount_quotient_eq_ncard_centers (hdim : 2 ≤ n)
    [HasFundamentalDomain Γ (PO n 1)] (hcov : covolume Γ (PO n 1) ≠ ⊤)
    {ε : ℝ} (hr : 0 < r) (hre : r < ε)
    (hgeom : ∀ p : HUpper n,
      LorentzModel.Boundary.ElementaryGeometry hn (Margulis.smallSubgroup hn Γ ε p)) :
    endCount QΓ = (D.centers.ncard : ℕ∞) := by
  let C (ξ : D.centers) : Type :=
    (Quotient.mk (@MulAction.orbitRel (endStabilizer hn Γ {ξ.val}) (HUpper n) _
      (EquivariantMaps.subAction hn (endStabilizer hn Γ {ξ.val})))) ''
        horosphere ξ.val (D.level ξ)
  let e (ξ : D.centers) : C ξ × Set.Ici (0 : ℝ) → QΓ := D.horoballCylinderMap hΓ ξ
  let : Finite D.centers := D.finite_centers
  let : ∀ ξ : D.centers, CompactSpace (C ξ) := fun ξ =>
    isCompact_iff_compactSpace.mp (D.isCompact_quotient_horosphere hΓ ξ hdim hcov hr hre hgeom)
  let : ∀ ξ : D.centers, ConnectedSpace (C ξ) := fun ξ =>
    isConnected_iff_connectedSpace.mp (D.isConnected_quotient_horosphere ξ)
  have he (ξ : D.centers) : _root_.Topology.IsClosedEmbedding (e ξ) :=
    D.horoballCylinderMap_isClosedEmbedding hΓ ξ
  have hopen (ξ : D.centers) : IsOpen (e ξ '' {p | 0 < p.2.val}) := by
    change IsOpen ((D.horoballCylinderMap hΓ ξ) '' {p | 0 < p.2.val})
    rw [D.horoballCylinderMap_image_pos hΓ ξ]
    let := EquivariantMaps.subAction hn Γ
    let : ContinuousConstSMul Γ (HUpper n) :=
      ⟨fun γ => (ContinuousAction.continuous_po_smul hn).comp
        (continuous_const.prodMk continuous_id)⟩
    apply (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := HUpper n)).isOpenMap
    exact isOpen_lt (Horosphere.continuous_busemann ξ.val) continuous_const
  have hdisjoint : Pairwise fun ξ η : D.centers =>
      Disjoint (e ξ '' {p | 0 < p.2.val}) (e η '' {p | 0 < p.2.val}) := by
    intro ξ η hξη
    change Disjoint ((D.horoballCylinderMap hΓ ξ) '' {p | 0 < p.2.val})
      ((D.horoballCylinderMap hΓ η) '' {p | 0 < p.2.val})
    rw [D.horoballCylinderMap_image_pos hΓ ξ, D.horoballCylinderMap_image_pos hΓ η]
    have hsub (ζ : D.centers) :
        {p | busemann ζ.val p < D.level ζ} ⊆ horoball ζ.val (D.level ζ) := by
      intro p hp
      change busemann ζ.val p ≤ D.level ζ
      exact le_of_lt hp
    exact (D.pairwise_disjoint_image_horoball hΓ hξη).mono
      (Set.image_mono (hsub ξ)) (Set.image_mono (hsub η))
  have hcore : IsCompact (⋃ ξ : D.centers, e ξ '' {p | 0 < p.2.val})ᶜ := by
    have heq : (⋃ ξ : D.centers, e ξ '' {p | 0 < p.2.val}) =
        ⋃ ξ : D.centers, πΓ '' {p | busemann ξ.val p < D.level ξ} := by
      congr 1
      funext ξ
      exact D.horoballCylinderMap_image_pos hΓ ξ
    rw [heq, D.compl_iUnion_image_open_horoball]
    exact D.isCompact_quotient
  simpa only [Nat.card_coe_set_eq] using
    endCount_eq_card_of_finite_cylindrical_ends C e he hopen hdisjoint hcore

end FiniteCuspTruncation



variable {n : ℕ}

theorem endCount_quotient_eq_cuspCount (hn : 1 ≤ n) (hdim : 3 ≤ n)
    (Γ : Subgroup (PO n 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    [HasFundamentalDomain Γ (PO n 1)] (hcov : covolume Γ (PO n 1) ≠ ⊤) :
    letI := EquivariantMaps.subAction hn Γ
    endCount (MulAction.orbitRel.Quotient Γ (HUpper n)) = cuspCount hn Γ := by
  obtain ⟨ε, hε, hgeom⟩ := LorentzModel.Boundary.exists_margulis_geometry_constant hn
  have hr : 0 < ε / 2 := half_pos hε
  have hre : ε / 2 < ε := half_lt_self hε
  have hn2 : 2 ≤ n := (show 2 ≤ 3 by decide).trans hdim
  obtain ⟨D⟩ := Cusps.exists_finite_cusp_truncation hn hn2 Γ hΓ hcov
    hr hre (hgeom Γ hΓ)
  exact (D.endCount_quotient_eq_ncard_centers hΓ hn2 hcov hr hre (hgeom Γ hΓ)).trans
    (D.cuspCount_eq_ncard_centers hdim hΓ hcov hr hre (hgeom Γ hΓ)).symm



end DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Cusps

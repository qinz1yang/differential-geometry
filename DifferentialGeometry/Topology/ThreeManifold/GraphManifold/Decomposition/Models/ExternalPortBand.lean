module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Geometry.Metric.RadialAnnulus
public import DifferentialGeometry.Topology.Manifold.ProductBoundary
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Invertibility

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

structure BandRadii where
  r0 : ℝ
  r1 : ℝ
  twist : Fin 2
  r0_ge : 1 / 2 ≤ r0
  r0_le : r0 ≤ 3
  r1_ge : 1 / 2 ≤ r1
  r1_le : r1 ≤ 3
  ne : r0 ≠ r1

variable (B : ExternalPort.BandRadii)

theorem BandRadii.r0_pos : 0 < B.r0 := by linarith [B.r0_ge]

theorem BandRadii.r1_pos : 0 < B.r1 := by linarith [B.r1_ge]

theorem BandRadii.sub_ne : B.r1 - B.r0 ≠ 0 := sub_ne_zero.mpr B.ne.symm

def bandFn (p : PlaneLift.{0} × Circle) : ℝ :=
  sqDist 0 B.r0 p.1.down * sqDist 0 B.r1 p.1.down

def bandSet : Set (PlaneLift.{0} × Circle) := {p | bandFn B p ≤ 0}

theorem contDiff_bandProfile : ContDiff ℝ ∞ (fun z : ℂ => sqDist 0 B.r0 z * sqDist 0 B.r1 z) :=
  (contDiff_sqDist _ _).mul (contDiff_sqDist _ _)

theorem contMDiff_bandFn :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (bandFn B) :=
  ((contDiff_bandProfile B).contMDiff.comp contMDiff_planeLift_down).comp contMDiff_fst

theorem sqDist_zero_eq (r : ℝ) (z : ℂ) : sqDist 0 r z = (‖z‖ - r) * (‖z‖ + r) := by
  rw [sqDist, sub_zero]
  ring

variable {B} in
theorem bandProfile_eq_zero_iff {z : ℂ} :
    sqDist 0 B.r0 z * sqDist 0 B.r1 z = 0 ↔ ‖z‖ = B.r0 ∨ ‖z‖ = B.r1 := by
  rw [show sqDist 0 B.r0 z = ‖z‖ ^ 2 - B.r0 ^ 2 by simp [sqDist],
    show sqDist 0 B.r1 z = ‖z‖ ^ 2 - B.r1 ^ 2 by simp [sqDist]]
  change radialAnnulusProfile B.r0 B.r1 z = 0 ↔ _
  exact radialAnnulus_profile_eq_zero_iff B.r0_pos B.r1_pos
variable {B} in
theorem bandProfile_nonpos_iff {z : ℂ} :
    sqDist 0 B.r0 z * sqDist 0 B.r1 z ≤ 0 ↔ (‖z‖ - B.r0) * (‖z‖ - B.r1) ≤ 0 := by
  rw [show sqDist 0 B.r0 z = ‖z‖ ^ 2 - B.r0 ^ 2 by simp [sqDist],
    show sqDist 0 B.r1 z = ‖z‖ ^ 2 - B.r1 ^ 2 by simp [sqDist]]
  change radialAnnulusProfile B.r0 B.r1 z ≤ 0 ↔ _
  exact radialAnnulus_profile_nonpos_iff B.r0_pos B.r1_pos
variable {B} in
theorem mem_bandSet_iff {p : PlaneLift.{0} × Circle} :
    p ∈ bandSet B ↔ (‖p.1.down‖ - B.r0) * (‖p.1.down‖ - B.r1) ≤ 0 :=
  bandProfile_nonpos_iff

theorem between_bounds {ρ : ℝ} (h : (ρ - B.r0) * (ρ - B.r1) ≤ 0) : 1 / 2 ≤ ρ ∧ ρ ≤ 3 := by
  rcases le_total B.r0 B.r1 with hle | hle
  · have h1 : B.r0 ≤ ρ := by nlinarith
    have h2 : ρ ≤ B.r1 := by nlinarith
    exact ⟨B.r0_ge.trans h1, h2.trans B.r1_le⟩
  · have h1 : B.r1 ≤ ρ := by nlinarith
    have h2 : ρ ≤ B.r0 := by nlinarith
    exact ⟨B.r1_ge.trans h1, h2.trans B.r0_le⟩

theorem bandProfile_regular {z : ℂ} (hz : sqDist 0 B.r0 z * sqDist 0 B.r1 z = 0) :
    fderiv ℝ (fun w => sqDist 0 B.r0 w * sqDist 0 B.r1 w) z ≠ 0 := by
  have hz' : radialAnnulusProfile B.r0 B.r1 z = 0 := by
    simpa [radialAnnulusProfile, sqDist] using hz
  have hx := (radialAnnulus_profile_eq_zero_iff B.r0_pos B.r1_pos).mp hz'
  have hm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ)
      (radialAnnulusProfile B.r0 B.r1) z ≠ 0 := by
    rcases lt_or_gt_of_ne B.ne with hlt | hgt
    · exact radialAnnulus_mfderiv_ne_zero B.r0_pos hlt hx
    · rw [show radialAnnulusProfile B.r0 B.r1 = radialAnnulusProfile B.r1 B.r0 by
        funext w
        simp only [radialAnnulusProfile]
        ring]
      exact radialAnnulus_mfderiv_ne_zero B.r1_pos hgt hx.symm
  rw [show (fun w => sqDist 0 B.r0 w * sqDist 0 B.r1 w) =
      radialAnnulusProfile B.r0 B.r1 by
    funext w
    simp [radialAnnulusProfile, sqDist]]
  rwa [mfderiv_eq_fderiv] at hm
theorem bandFn_regular (p : PlaneLift.{0} × Circle) (hp : bandFn B p = 0) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) (bandFn B) p ≠ 0 := by
  refine DifferentialGeometry.Topology.Manifold.mfderiv_ne_zero_of_comp (J := 𝓘(ℝ, ℂ))
    (s := fun w : ℂ => ((ULift.up w : PlaneLift.{0}), p.2)) (y := p.1.down)
    ((contMDiff_bandFn B).mdifferentiableAt (by simp))
    ((contMDiff_planeLift_up.prodMk contMDiff_const).mdifferentiableAt (by simp)) ?_
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w => sqDist 0 B.r0 w * sqDist 0 B.r1 w) p.1.down ≠ 0
  rw [mfderiv_eq_fderiv]
  exact bandProfile_regular B hp

def bandAtlas : SmoothBoundaryAtlas (𝓘(ℝ, ℂ).prod (𝓡 1)) 3 (bandSet B) :=
  SmoothBoundaryAtlas.regularSublevel (𝓘(ℝ, ℂ).prod (𝓡 1)) (n := 2) EuclideanSpace.finrank_complex_prod_euclideanOne
    (contMDiff_bandFn B) 0 (bandFn_regular B)

def BandPiece : Type := bandSet B

instance bandTop : TopologicalSpace (BandPiece B) :=
  inferInstanceAs (TopologicalSpace (bandSet B))

instance bandCharts : ChartedSpace (EuclideanHalfSpace 3) (BandPiece B) :=
  (bandAtlas B).toChartedSpace

instance bandSmooth : IsManifold (𝓡∂ 3) ∞ (BandPiece B) := (bandAtlas B).isManifold

instance bandT2 : T2Space (BandPiece B) := inferInstanceAs (T2Space (bandSet B))

instance bandSecondCountable : SecondCountableTopology (BandPiece B) :=
  inferInstanceAs (SecondCountableTopology (bandSet B))

theorem bandSet_subset : bandSet B ⊆ productSet.{0} 2 := by
  intro p hp
  have hb := between_bounds B (mem_bandSet_iff.mp hp)
  exact (mem_planarSet_iff (Or.inl rfl) p.1).mpr ((mem_planarModel_two _).mpr ⟨hb.2, hb.1⟩)

instance bandCompact : CompactSpace (BandPiece B) := by
  change CompactSpace (bandSet B)
  refine isCompact_iff_compactSpace.mp ?_
  have hc : IsCompact (productSet.{0} 2) := by
    rw [productSet_eq_prod]
    exact (isCompact_planarSet (Or.inl rfl)).prod isCompact_univ
  exact hc.of_isClosed_subset (isClosed_le (contMDiff_bandFn B).continuous continuous_const)
    (bandSet_subset B)

def BandPiece.val {B : BandRadii} (p : BandPiece B) : PlaneLift.{0} × Circle :=
  Subtype.val (p : bandSet B)

theorem contMDiff_bandVal :
    ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞ (BandPiece.val : BandPiece B → _) :=
  (bandAtlas B).contMDiff_subtype_val

def bandRadius (s : ℝ) : ℝ := B.r0 + (B.r1 - B.r0) * s

theorem bandRadius_between (s : Icc (0 : ℝ) 1) :
    (bandRadius B s - B.r0) * (bandRadius B s - B.r1) ≤ 0 := by
  have h : (bandRadius B s - B.r0) * (bandRadius B s - B.r1) =
      (B.r1 - B.r0) ^ 2 * ((s : ℝ) * ((s : ℝ) - 1)) := by
    unfold bandRadius
    ring
  rw [h]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (mul_nonpos_of_nonneg_of_nonpos s.2.1 (by linarith [s.2.2]))

theorem bandRadius_pos (s : Icc (0 : ℝ) 1) : 0 < bandRadius B s := by
  linarith [(between_bounds B (bandRadius_between B s)).1]

theorem norm_bandPoint (s : Icc (0 : ℝ) 1) (u : Circle) :
    ‖(bandRadius B s) • planarTwist B.twist (u : ℂ)‖ = bandRadius B s := by
  rw [norm_smul, norm_planarTwist, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (bandRadius_pos B s).le]

def bandProductMap (q : Torus × Icc (0 : ℝ) 1) : BandPiece B :=
  ⟨(ULift.up ((bandRadius B q.2) • planarTwist B.twist (q.1.1 : ℂ)), q.1.2), by
    apply (mem_bandSet_iff (B := B)).mpr
    change (‖(bandRadius B q.2) • planarTwist B.twist (q.1.1 : ℂ)‖ - B.r0) *
      (‖(bandRadius B q.2) • planarTwist B.twist (q.1.1 : ℂ)‖ - B.r1) ≤ 0
    rw [norm_bandPoint]
    exact bandRadius_between B q.2⟩

theorem bandProductMap_val (q : Torus × Icc (0 : ℝ) 1) :
    (bandProductMap B q).val =
      (ULift.up ((bandRadius B q.2) • planarTwist B.twist (q.1.1 : ℂ)), q.1.2) :=
  rfl

theorem norm_bandProductMap (q : Torus × Icc (0 : ℝ) 1) :
    ‖(bandProductMap B q).val.1.down‖ = bandRadius B q.2 :=
  norm_bandPoint B q.2 q.1.1

theorem bandPiece_norm_between (p : BandPiece B) :
    (‖p.val.1.down‖ - B.r0) * (‖p.val.1.down‖ - B.r1) ≤ 0 :=
  (mem_bandSet_iff (B := B) (p := p.val)).mp (Subtype.property (p : bandSet B))

theorem bandPiece_norm_bounds (p : BandPiece B) :
    1 / 2 ≤ ‖p.val.1.down‖ ∧ ‖p.val.1.down‖ ≤ 3 :=
  between_bounds B (bandPiece_norm_between B p)

theorem bandPiece_ne_zero (p : BandPiece B) : p.val.1.down ≠ 0 :=
  norm_pos_iff.mp (by linarith [(bandPiece_norm_bounds B p).1])

theorem bandCoord_mem (p : BandPiece B) :
    (‖p.val.1.down‖ - B.r0) / (B.r1 - B.r0) ∈ Icc (0 : ℝ) 1 := by
  have hb := bandPiece_norm_between B p
  have hd := B.sub_ne
  set s := (‖p.val.1.down‖ - B.r0) / (B.r1 - B.r0) with hs
  have hkey : s * (s - 1) ≤ 0 := by
    have h1 : s * (s - 1) = (‖p.val.1.down‖ - B.r0) * (‖p.val.1.down‖ - B.r1) /
        (B.r1 - B.r0) ^ 2 := by
      rw [hs]
      field_simp
      ring
    rw [h1]
    exact div_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
  constructor
  · by_contra h
    rw [not_le] at h
    nlinarith
  · by_contra h
    rw [not_le] at h
    nlinarith

def bandProductInv (p : BandPiece B) : Torus × Icc (0 : ℝ) 1 :=
  ((unitOf (planarTwist B.twist p.val.1.down), p.val.2),
    ⟨(‖p.val.1.down‖ - B.r0) / (B.r1 - B.r0), bandCoord_mem B p⟩)

theorem bandProduct_left_inv (q : Torus × Icc (0 : ℝ) 1) :
    bandProductInv B (bandProductMap B q) = q := by
  have hr := bandRadius_pos B q.2
  apply Prod.ext
  · apply Prod.ext
    · change unitOf (planarTwist B.twist ((bandRadius B q.2) •
        planarTwist B.twist (q.1.1 : ℂ))) = q.1.1
      rw [planarTwist_smul, planarTwist_planarTwist]
      exact unitOf_smul hr q.1.1
    · rfl
  · apply Subtype.ext
    change (‖(bandProductMap B q).val.1.down‖ - B.r0) / (B.r1 - B.r0) = q.2.val
    rw [norm_bandProductMap]
    unfold bandRadius
    field_simp [B.sub_ne]
    ring

theorem bandProduct_right_inv (p : BandPiece B) :
    bandProductMap B (bandProductInv B p) = p := by
  apply Subtype.ext
  change (ULift.up ((bandRadius B (bandProductInv B p).2) •
    planarTwist B.twist ((unitOf (planarTwist B.twist p.val.1.down) : Circle) : ℂ)), p.val.2) =
      p.val
  have hr : bandRadius B (bandProductInv B p).2 = ‖p.val.1.down‖ := by
    change B.r0 + (B.r1 - B.r0) * ((‖p.val.1.down‖ - B.r0) / (B.r1 - B.r0)) = _
    field_simp [B.sub_ne]
    ring
  rw [hr]
  apply Prod.ext
  · apply ULift.ext
    change ‖p.val.1.down‖ • planarTwist B.twist
      ((unitOf (planarTwist B.twist p.val.1.down) : Circle) : ℂ) = p.val.1.down
    rw [← planarTwist_smul, ← norm_planarTwist B.twist p.val.1.down, norm_smul_unitOf,
      planarTwist_planarTwist]
  · rfl

theorem bandProductMap_smooth :
    ContMDiff (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) ∞ (bandProductMap B) := by
  apply ((bandAtlas B).contMDiff_iff_subtype_val _).mpr
  have hs : ContMDiff (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : Torus × Icc (0 : ℝ) 1 => bandRadius B q.2) :=
    contMDiff_const.add (contMDiff_const.mul (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have ht : ContMDiff (torusModel.prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞
      (fun q : Torus × Icc (0 : ℝ) 1 => planarTwist B.twist (q.1.1 : ℂ)) :=
    (contDiff_planarTwist B.twist).contMDiff.comp
      (contMDiff_circle_coe.comp (contMDiff_fst.comp contMDiff_fst))
  exact (contMDiff_planeLift_up.comp (hs.smul ht)).prodMk (contMDiff_snd.comp contMDiff_fst)

theorem bandProductInv_smooth :
    ContMDiff (𝓡∂ 3) (torusModel.prod (𝓡∂ 1)) ∞ (bandProductInv B) := by
  have hz : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun p : BandPiece B => p.val.1.down) :=
    contMDiff_planeLift_down.comp (contMDiff_fst.comp (contMDiff_bandVal B))
  have hfirst : ContMDiff (𝓡∂ 3) (𝓡 1) ∞
      (fun p : BandPiece B => unitOf (planarTwist B.twist p.val.1.down)) := by
    intro p
    have hne : planarTwist B.twist p.val.1.down ≠ 0 := by
      intro h
      apply bandPiece_ne_zero B p
      rw [← norm_eq_zero, ← norm_planarTwist B.twist, h, norm_zero]
    exact (contMDiffOn_unitOf.contMDiffAt (isOpen_ne.mem_nhds hne)).comp p
      (((contDiff_planarTwist B.twist).contMDiff.comp hz) p)
  have hn : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun p : BandPiece B => ‖p.val.1.down‖) := by
    intro p
    exact (contDiffAt_norm ℝ (bandPiece_ne_zero B p)).contMDiffAt.comp p hz.contMDiffAt
  have htime : ContMDiff (𝓡∂ 3) (𝓡∂ 1) ∞
      (fun p : BandPiece B => (bandProductInv B p).2) := by
    apply contMDiff_iff_comp_subtypeVal_Icc.mpr
    exact ⟨((hn.sub contMDiff_const).div_const _).continuous.subtype_mk _,
      (hn.sub contMDiff_const).div_const _⟩
  exact (hfirst.prodMk (contMDiff_snd.comp (contMDiff_bandVal B))).prodMk htime

def bandProduct :
    (Torus × Icc (0 : ℝ) 1) ≃ₘ⟮torusModel.prod (𝓡∂ 1), 𝓡∂ 3⟯ BandPiece B where
  toFun := bandProductMap B
  invFun := bandProductInv B
  left_inv := bandProduct_left_inv B
  right_inv := bandProduct_right_inv B
  contMDiff_toFun := bandProductMap_smooth B
  contMDiff_invFun := bandProductInv_smooth B

theorem bandProduct_apply (q : Torus × Icc (0 : ℝ) 1) :
    bandProduct B q = bandProductMap B q :=
  rfl

instance bandConnected : ConnectedSpace (BandPiece B) :=
  (bandProduct B).toHomeomorph.connectedSpace_iff.mp inferInstance

local instance carrierCharts :
    ChartedSpace (EuclideanHalfSpace 3) annulusCircleCarrier.{0}.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) (productSet.{0} 2)
  exact inferInstance

local instance carrierSmooth : IsManifold (𝓡∂ 3) ∞ annulusCircleCarrier.{0}.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ (productSet.{0} 2)
  exact inferInstance

def bandToCarrier (p : BandPiece B) : annulusCircleCarrier.{0}.Carrier :=
  ⟨p.val, bandSet_subset B (Subtype.property (p : bandSet B))⟩

theorem bandToCarrier_val (p : BandPiece B) : (bandToCarrier B p).val = p.val :=
  rfl

theorem contMDiff_carrierVal :
    ContMDiff (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1)) ∞
      (Subtype.val : annulusCircleCarrier.{0}.Carrier → PlaneLift.{0} × Circle) :=
  (productAtlas.{0} 2).contMDiff_subtype_val

theorem bandToCarrier_smooth :
    ContMDiff (𝓡∂ 3) annulusCircleCarrier.{0}.model ∞ (bandToCarrier B) :=
  ((productAtlas.{0} 2).contMDiff_iff_subtype_val (bandToCarrier B)).mpr
    (contMDiff_bandVal B)

theorem bandToCarrier_injective : Injective (bandToCarrier B) := by
  intro p q hpq
  have h := congrArg
    (Subtype.val : annulusCircleCarrier.{0}.Carrier → PlaneLift.{0} × Circle) hpq
  exact Subtype.ext h

theorem bandToCarrier_mfderiv (p : BandPiece B) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (bandToCarrier B) p) := by
  have hw : Bijective (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1))
      (Subtype.val : annulusCircleCarrier.{0}.Carrier → PlaneLift.{0} × Circle)
      (bandToCarrier B p)) :=
    (productAtlas.{0} 2).mfderiv_subtypeVal_bijective (bandToCarrier B p)
  have hc : Bijective (mfderiv (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1))
      ((Subtype.val : annulusCircleCarrier.{0}.Carrier → PlaneLift.{0} × Circle) ∘
        bandToCarrier B) p) :=
    (bandAtlas B).mfderiv_subtypeVal_bijective p
  have hchain := mfderiv_comp p (contMDiff_carrierVal.mdifferentiableAt (by simp))
    ((bandToCarrier_smooth B).mdifferentiableAt (by simp))
  have hcomp := hchain ▸ hc
  exact Function.Bijective.of_comp_left
    (f := mfderiv (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1))
      (Subtype.val : annulusCircleCarrier.{0}.Carrier → PlaneLift.{0} × Circle)
      (bandToCarrier B p))
    (g := mfderiv (𝓡∂ 3) (𝓡∂ 3) (bandToCarrier B) p) hcomp hw.1

def bandPiece : PieceEmbedding annulusCircleCarrier.{0} := by
  letI : SecondCountableTopology (BandPiece B) :=
    TopologicalSpace.secondCountableTopology_induced (BandPiece B)
      (PlaneLift.{0} × Circle) Subtype.val
  exact
    { Piece := BandPiece B
      map := bandToCarrier B
      smooth := bandToCarrier_smooth B
      mfderiv_bijective := bandToCarrier_mfderiv B
      injective := bandToCarrier_injective B }

theorem bandPiece_map : (bandPiece B).map = bandToCarrier B :=
  rfl

theorem range_bandPiece :
    range (bandPiece B).map =
      {x : annulusCircleCarrier.{0}.Carrier |
        (‖x.val.1.down‖ - B.r0) * (‖x.val.1.down‖ - B.r1) ≤ 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact bandPiece_norm_between B p
  · intro hx
    refine ⟨(⟨x.val, (mem_bandSet_iff (B := B) (p := x.val)).mpr hx⟩ : bandSet B), ?_⟩
    exact Subtype.ext rfl

variable {B} in
theorem bandPiece_isBoundaryPoint_iff {p : BandPiece B} :
    (𝓡∂ 3).IsBoundaryPoint p ↔ ‖p.val.1.down‖ = B.r0 ∨ ‖p.val.1.down‖ = B.r1 := by
  erw [SmoothBoundaryAtlas.regularSublevel_isBoundaryPoint_iff (𝓘(ℝ, ℂ).prod (𝓡 1)) (n := 2)
    EuclideanSpace.finrank_complex_prod_euclideanOne (contMDiff_bandFn B) 0 (bandFn_regular B)]
  exact bandProfile_eq_zero_iff

def bandEndRadius (b : Bool) : ℝ := if b then B.r1 else B.r0

theorem bandRadius_iccEnd (b : Bool) :
    bandRadius B (GraphManifold.iccEnd b) = bandEndRadius B b := by
  cases b <;> simp [bandRadius, bandEndRadius, GraphManifold.iccEnd]

def bandEnd (b : Bool) (t : Torus) : BandPiece B := bandProduct B (t, GraphManifold.iccEnd b)

theorem bandEnd_continuous (b : Bool) : Continuous (bandEnd B b) :=
  (bandProduct B).continuous.comp (continuous_id.prodMk continuous_const)

theorem norm_bandEnd (b : Bool) (t : Torus) :
    ‖(bandEnd B b t).val.1.down‖ = bandEndRadius B b := by
  rw [bandEnd, bandProduct_apply, norm_bandProductMap, bandRadius_iccEnd]

theorem bandEnd_range (b : Bool) :
    range (bandEnd B b) = {p | ‖p.val.1.down‖ = bandEndRadius B b} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_bandEnd B b t
  · intro hp
    have ht : (bandProductInv B p).2 = GraphManifold.iccEnd b := by
      apply Subtype.ext
      change (‖p.val.1.down‖ - B.r0) / (B.r1 - B.r0) = (GraphManifold.iccEnd b).val
      have hp' : ‖p.val.1.down‖ = bandEndRadius B b := hp
      rw [hp']
      cases b
      · simp [bandEndRadius, GraphManifold.iccEnd]
      · simp [bandEndRadius, GraphManifold.iccEnd, div_self B.sub_ne]
    refine ⟨(bandProductInv B p).1, ?_⟩
    change bandProductMap B ((bandProductInv B p).1, GraphManifold.iccEnd b) = p
    rw [← ht]
    exact bandProduct_right_inv B p

theorem band_boundary_eq :
    (𝓡∂ 3).boundary (BandPiece B) =
      range (bandEnd B false) ∪ range (bandEnd B true) := by
  have h0 : iccEnd false = (0 : Icc (0 : ℝ) 1) := Subtype.ext rfl
  have h1 : iccEnd true = (1 : Icc (0 : ℝ) 1) := Subtype.ext rfl
  rw [← (bandProduct B).image_boundary (by simp), boundary_prod_eq_ends]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with hq | hq
    · left
      have hq' : q = (q.1, (0 : Icc (0 : ℝ) 1)) :=
        Prod.ext rfl (by simpa using hq.2)
      refine ⟨q.1, ?_⟩
      rw [bandEnd, hq', h0]
    · right
      have hq' : q = (q.1, (1 : Icc (0 : ℝ) 1)) :=
        Prod.ext rfl (by simpa using hq.2)
      refine ⟨q.1, ?_⟩
      rw [bandEnd, hq', h1]
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨(t, iccEnd false), Or.inl ⟨mem_univ t, Subtype.ext (by simp [iccEnd])⟩, rfl⟩
    · exact ⟨(t, iccEnd true), Or.inr ⟨mem_univ t, Subtype.ext (by simp [iccEnd])⟩, rfl⟩
theorem bandEnd_in_boundary (b : Bool) :
    range (bandEnd B b) ⊆ (𝓡∂ 3).boundary (BandPiece B) := by
  rw [band_boundary_eq]
  cases b
  · exact subset_union_left
  · exact subset_union_right

def bandEndPoint (b : Bool) : BandPiece B := bandEnd B b (1, 1)

def bandCoord (p : BandPiece B) : ℝ := (‖p.val.1.down‖ - B.r0) / (B.r1 - B.r0)

theorem continuous_bandCoord : Continuous (bandCoord B) :=
  ((continuous_norm.comp (contMDiff_planeLift_down.continuous.comp (continuous_fst.comp
    (contMDiff_bandVal B).continuous))).sub continuous_const).div_const _

theorem bandCoord_of_boundary {p : BandPiece B} (hp : (𝓡∂ 3).IsBoundaryPoint p) :
    bandCoord B p = 0 ∨ bandCoord B p = 1 := by
  rcases bandPiece_isBoundaryPoint_iff.mp hp with h | h
  · left
    simp [bandCoord, h]
  · right
    simp [bandCoord, h, div_self B.sub_ne]

theorem bandCoord_bandEnd (b : Bool) (t : Torus) :
    bandCoord B (bandEnd B b t) = if b then 1 else 0 := by
  rw [bandCoord, norm_bandEnd]
  cases b
  · simp [bandEndRadius]
  · simp [bandEndRadius, div_self B.sub_ne]

variable {B} in
theorem bandCoord_eq_iff {p : BandPiece B} {b : Bool} :
    bandCoord B p = (if b then 1 else 0) ↔ ‖p.val.1.down‖ = bandEndRadius B b := by
  rw [bandCoord]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, bandEndRadius]
    rw [div_eq_zero_iff, sub_eq_zero]
    exact ⟨fun h => h.resolve_right B.sub_ne, Or.inl⟩
  · simp only [↓reduceIte, bandEndRadius]
    rw [div_eq_one_iff_eq B.sub_ne, sub_left_inj]

private theorem bandEnd_coord_const_XPI {X : Type} [TopologicalSpace X]
    (f : X → ℝ) (hf : Continuous f) {s : Set X} (hs : IsPreconnected s)
    (hvalues : ∀ x ∈ s, f x = 0 ∨ f x = 1) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have hzero : (0 : ℝ) < 1 / 2 := by norm_num
  have hone : (1 / 2 : ℝ) < 1 := by norm_num
  have hcover : s ⊆ {z | f z < 1 / 2} ∪ {z | 1 / 2 < f z} := by
    intro z hz
    rcases hvalues z hz with h | h
    · left
      change f z < 1 / 2
      rw [h]
      exact hzero
    · right
      change 1 / 2 < f z
      rw [h]
      exact hone
  have hdis : Disjoint {z : X | f z < 1 / 2} {z | 1 / 2 < f z} := by
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact lt_asymm (show f z < 1 / 2 from hz) (show 1 / 2 < f z from hw)
  rcases hs.subset_or_subset (isOpen_lt hf continuous_const)
    (isOpen_lt continuous_const hf) hdis hcover with hl | hr
  · have hconstant : ∀ z ∈ s, f z = 0 := by
      intro z hz
      rcases hvalues z hz with h | h
      · exact h
      · have hzlt : f z < 1 / 2 := hl hz
        rw [h] at hzlt
        exact False.elim (lt_asymm hone hzlt)
    exact (hconstant x hx).trans (hconstant y hy).symm
  · have hconstant : ∀ z ∈ s, f z = 1 := by
      intro z hz
      rcases hvalues z hz with h | h
      · have hzlt : 1 / 2 < f z := hr hz
        rw [h] at hzlt
        exact False.elim (lt_asymm hzero hzlt)
      · exact h
    exact (hconstant x hx).trans (hconstant y hy).symm

theorem bandEnd_component (b : Bool) :
    connectedComponentIn ((𝓡∂ 3).boundary (BandPiece B)) (bandEndPoint B b) =
      range (bandEnd B b) := by
  have h0 : iccEnd false = (0 : Icc (0 : ℝ) 1) := Subtype.ext rfl
  have h1 : iccEnd true = (1 : Icc (0 : ℝ) 1) := Subtype.ext rfl
  have hbdy : ((1, 1), iccEnd b) ∈
      (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1) := by
    rw [boundary_prod_eq_ends]
    cases b
    · exact Or.inl ⟨mem_univ _, Subtype.ext (by simp [iccEnd])⟩
    · exact Or.inr ⟨mem_univ _, Subtype.ext (by simp [iccEnd])⟩
  have hmap := (bandProduct B).toHomeomorph.image_connectedComponentIn
    (s := (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1)) hbdy
  have himg : bandProduct B ''
      (torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1) =
      (𝓡∂ 3).boundary (BandPiece B) :=
    (bandProduct B).image_boundary (by simp)
  rw [Diffeomorph.coe_toHomeomorph] at hmap
  rw [himg] at hmap
  have hslice : connectedComponentIn
      ((torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1))
      ((1, 1), iccEnd b) = Set.prod univ ({iccEnd b} : Set (Icc (0 : ℝ) 1)) := by
    cases b
    · rw [h0]
      simpa using connectedComponentIn_boundary_prod_zero
        (I := torusModel) (B := Torus) (p := (1, 1))
    · rw [h1]
      simpa using connectedComponentIn_boundary_prod_one
        (I := torusModel) (B := Torus) (p := (1, 1))
  have hleft : bandProduct B '' connectedComponentIn
      ((torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1))
      ((1, 1), iccEnd b) = range (bandEnd B b) := by
    rw [hslice]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : q = (q.1, iccEnd b) :=
        Prod.ext rfl (by simpa using hq.2)
      exact ⟨q.1, by rw [hq']; rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t, iccEnd b), ⟨mem_univ t, rfl⟩, rfl⟩
  calc connectedComponentIn ((𝓡∂ 3).boundary (BandPiece B)) (bandEndPoint B b)
      = connectedComponentIn ((𝓡∂ 3).boundary (BandPiece B))
          (bandProduct B ((1, 1), iccEnd b)) := rfl
    _ = bandProduct B '' connectedComponentIn
          ((torusModel.prod (𝓡∂ 1)).boundary (Torus × Icc (0 : ℝ) 1))
          ((1, 1), iccEnd b) := hmap.symm
    _ = range (bandEnd B b) := hleft
def bandModelFace (b : Bool) : ModelBoundaryFace (bandPiece B) :=
  ⟨range (bandEnd B b), bandEndPoint B b,
    bandEnd_in_boundary B b (mem_range_self (1, 1)), (bandEnd_component B b).symm⟩

theorem bandModelFace_val (b : Bool) :
    (bandModelFace B b).1 = range fun t => bandProduct B (t, GraphManifold.iccEnd b) :=
  rfl

theorem bandModelFace_cases (F : ModelBoundaryFace (bandPiece B)) :
    F = bandModelFace B false ∨ F = bandModelFace B true := by
  obtain ⟨p, hp, hF⟩ := F.property
  have key : ∀ b : Bool, p ∈ range (bandEnd B b) → F = bandModelFace B b := by
    intro b hpb
    apply Subtype.ext
    rw [hF]
    change connectedComponentIn ((𝓡∂ 3).boundary (BandPiece B)) p = range (bandEnd B b)
    rw [← bandEnd_component B b]
    symm
    apply connectedComponentIn_eq
    rw [bandEnd_component B b]
    exact hpb
  have hp' : p ∈ range (bandEnd B false) ∪ range (bandEnd B true) := by
    rw [← band_boundary_eq]
    exact hp
  rcases hp' with h | h
  · exact Or.inl (key false h)
  · exact Or.inr (key true h)

theorem range_bandEnd_map (b : Bool) :
    (range fun t => (bandPiece B).map (bandEnd B b t)) =
      {x : annulusCircleCarrier.{0}.Carrier | ‖x.val.1.down‖ = bandEndRadius B b} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_bandEnd B b t
  · intro hx
    have hx' : (‖x.val.1.down‖ - B.r0) * (‖x.val.1.down‖ - B.r1) ≤ 0 := by
      have hx2 : ‖x.val.1.down‖ = bandEndRadius B b := hx
      rw [hx2]
      cases b <;> simp [bandEndRadius]
    let q : BandPiece B := (⟨x.val, (mem_bandSet_iff (B := B) (p := x.val)).mpr hx'⟩ : bandSet B)
    have hq : q ∈ range (bandEnd B b) := by
      rw [bandEnd_range]
      exact hx
    obtain ⟨t, ht⟩ := hq
    refine ⟨t, ?_⟩
    change bandToCarrier B (bandEnd B b t) = x
    rw [ht]
    exact Subtype.ext rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ExternalPort

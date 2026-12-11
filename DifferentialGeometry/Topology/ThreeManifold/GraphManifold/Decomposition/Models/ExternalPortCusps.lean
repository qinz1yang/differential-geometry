module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortBand
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TorusMonodromy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCusps

abbrev carrierW : CompactCarrier.{0} := annulusCircleCarrier.{0}

abbrev portsE : Geometrization.GraphPresentation.BoundaryTori carrierW 2 := productBoundaryTori.{0} 2 (Or.inl rfl)

local instance carrierChartsCusps :
    ChartedSpace (EuclideanHalfSpace 3) carrierW.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) (productSet.{0} 2)
  exact inferInstance

local instance carrierSmoothCusps : IsManifold (𝓡∂ 3) ∞ carrierW.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ (productSet.{0} 2)
  exact inferInstance

def rad (x : carrierW.Carrier) : ℝ := ‖x.val.1.down‖

theorem continuous_rad : Continuous rad :=
  continuous_norm.comp (contMDiff_planeLift_down.continuous.comp
    (continuous_fst.comp continuous_subtype_val))

theorem rad_bounds (x : carrierW.Carrier) : 1 / 2 ≤ rad x ∧ rad x ≤ 3 :=
  torusMonodromyNormBounds x

theorem rad_pos (x : carrierW.Carrier) : 0 < rad x := by
  linarith [(rad_bounds x).1]

theorem carrier_ne_zero (x : carrierW.Carrier) : x.val.1.down ≠ 0 :=
  norm_pos_iff.mp (rad_pos x)

theorem carrier_isBoundaryPoint_iff {x : carrierW.Carrier} :
    (𝓡∂ 3).IsBoundaryPoint x ↔ rad x = 1 / 2 ∨ rad x = 3 := by
  refine (productSet_isBoundaryPoint_iff.{0} 2 x).trans ?_
  rw [planarFunction_eq_zero_iff (Or.inl rfl), Fin.exists_fin_two]
  simp [planarCenter, planarRadius, rad, or_comm]

theorem mem_carrier_interior {x : carrierW.Carrier} (h1 : 1 / 2 < rad x)
    (h2 : rad x < 3) : x ∈ carrierW.interior := by
  change (𝓡∂ 3).IsInteriorPoint x
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, carrier_isBoundaryPoint_iff]
  rintro (h | h) <;> linarith

def radialFn (c σ : ℝ) (p : PlaneLift.{0} × Circle) : ℝ := c + σ * ‖p.1.down‖ ^ 2

theorem contMDiff_radialFn (c σ : ℝ) :
    ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ (radialFn c σ) := by
  have h1 : ContDiff ℝ ∞ (fun w : ℂ => c + σ * ‖w‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))
  exact (h1.contMDiff.comp contMDiff_planeLift_down).comp contMDiff_fst

theorem radialFn_regular {c σ : ℝ} (hσ : σ ≠ 0) (p : PlaneLift.{0} × Circle)
    (hp : p.1.down ≠ 0) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) (radialFn c σ) p ≠ 0 := by
  refine DifferentialGeometry.Topology.Manifold.mfderiv_ne_zero_of_comp (J := 𝓘(ℝ, ℂ))
    (s := fun w : ℂ => ((ULift.up w : PlaneLift.{0}), p.2)) (y := p.1.down)
    ((contMDiff_radialFn c σ).mdifferentiableAt (by simp))
    ((contMDiff_planeLift_up.prodMk contMDiff_const).mdifferentiableAt (by simp)) ?_
  change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w : ℂ => c + σ * ‖w‖ ^ 2) p.1.down ≠ 0
  rw [mfderiv_eq_fderiv]
  have hq : HasFDerivAt (fun w : ℂ => ‖w‖ ^ 2)
      (2 • (innerSL ℝ p.1.down).comp (ContinuousLinearMap.id ℝ ℂ)) p.1.down :=
    (hasFDerivAt_id p.1.down).norm_sq
  rw [((hq.const_mul σ).const_add c).fderiv]
  intro h
  have h1 := DFunLike.congr_fun h p.1.down
  change σ * ((2 : ℕ) • inner ℝ p.1.down p.1.down) = 0 at h1
  rw [real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat] at h1
  have hn : ‖p.1.down‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  exact mul_ne_zero hσ (mul_ne_zero two_ne_zero hn) h1

theorem carrier_regular_of_ambient {F : PlaneLift.{0} × Circle → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ F) (x : carrierW.Carrier)
    (hx : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) F x.val ≠ 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y : carrierW.Carrier => F y.val) x ≠ 0 := by
  have hval := (productAtlas.{0} 2).mfderiv_subtypeVal_bijective x
  have hchain := mfderiv_comp x (hF.mdifferentiableAt (by simp))
    (DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortBand.contMDiff_carrierVal.mdifferentiableAt (by simp))
  intro hzero
  have hz : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (F ∘ (Subtype.val : carrierW.Carrier → PlaneLift.{0} × Circle)) x = 0 := hzero
  have hc := hchain.symm.trans hz
  apply hx
  ext v
  obtain ⟨u, hu⟩ := hval.2 v
  have hv := DFunLike.congr_fun hc u
  change mfderiv (𝓘(ℝ, ℂ).prod (𝓡 1)) 𝓘(ℝ, ℝ) F x.val
    ((mfderiv (𝓡∂ 3) (𝓘(ℝ, ℂ).prod (𝓡 1))
      (Subtype.val : carrierW.Carrier → PlaneLift.{0} × Circle) x) u) = 0 at hv
  rw [hu] at hv
  exact hv

def carrierRadialFn (c σ : ℝ) (x : carrierW.Carrier) : ℝ := c + σ * rad x ^ 2

theorem contMDiff_carrierRadialFn (c σ : ℝ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (carrierRadialFn c σ) :=
  (contMDiff_radialFn c σ).comp DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortBand.contMDiff_carrierVal

theorem carrierRadialFn_regular {c σ : ℝ} (hσ : σ ≠ 0) (x : carrierW.Carrier) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (carrierRadialFn c σ) x ≠ 0 :=
  carrier_regular_of_ambient (contMDiff_radialFn c σ) x
    (radialFn_regular hσ x.val (carrier_ne_zero x))

theorem portsE_torusMap_val (b : Fin 2) (t : Torus) :
    (portsE.torusMap b t).val =
      (ULift.up (planarCircleMap 2 b t.1), t.2) := by
  change ((planarCollar.{0} 2 (Or.inl rfl) b (t.1, halfZero)).val, t.2) = _
  rw [Prod.ext_iff]
  refine ⟨?_, rfl⟩
  apply ULift.ext
  exact planarCollar_zero_val.{0} (Or.inl rfl) b t.1

theorem planarCircleMap_eq (b : Fin 2) (t : Circle) :
    planarCircleMap 2 b t = planarRadius b • planarTwist b (t : ℂ) := by
  simp [planarCircleMap, planarCenter, planarTwist, Complex.real_smul]

theorem mem_portsE_target_zero {x : carrierW.Carrier} :
    x ∈ (portsE.collar 0).target ↔ 11 / 4 < rad x := by
  change -1 * (‖x.val.1.down - ((0 : ℝ) : ℂ)‖ - 3) < 1 / 4 ↔ _
  simp only [Complex.ofReal_zero, sub_zero, rad]
  constructor <;> intro h <;> linarith

theorem mem_portsE_target_one {x : carrierW.Carrier} :
    x ∈ (portsE.collar 1).target ↔ rad x < 3 / 4 := by
  change 1 * (‖x.val.1.down - ((0 : ℝ) : ℂ)‖ - 1 / 2) < 1 / 4 ↔ _
  simp only [Complex.ofReal_zero, sub_zero, rad]
  constructor <;> intro h <;> linarith

theorem closure_portsE_target_zero :
    closure (portsE.collar 0).target ⊆ {x | 11 / 4 ≤ rad x} :=
  closure_minimal (fun _ hx => (mem_portsE_target_zero.mp hx).le)
    (isClosed_le continuous_const continuous_rad)

theorem closure_portsE_target_one :
    closure (portsE.collar 1).target ⊆ {x | rad x ≤ 3 / 4} :=
  closure_minimal (fun _ hx => (mem_portsE_target_one.mp hx).le)
    (isClosed_le continuous_rad continuous_const)

def cuspInternalRadius (b : Fin 2) : ℝ := if b.val = 0 then 2 else 1

def cuspRadii (b : Fin 2) : ExternalPortBand.BandRadii where
  r0 := planarRadius b
  r1 := cuspInternalRadius b
  twist := b
  r0_ge := by unfold planarRadius; split_ifs <;> norm_num
  r0_le := by unfold planarRadius; split_ifs <;> norm_num
  r1_ge := by unfold cuspInternalRadius; split_ifs <;> norm_num
  r1_le := by unfold cuspInternalRadius; split_ifs <;> norm_num
  ne := by unfold planarRadius cuspInternalRadius; split_ifs <;> norm_num

def cuspPiece (b : Fin 2) : PieceEmbedding carrierW := ExternalPortBand.bandPiece (cuspRadii b)

theorem range_cuspPiece_zero :
    range (cuspPiece 0).map = {x | 2 ≤ rad x} := by
  rw [cuspPiece, ExternalPortBand.range_bandPiece]
  ext x
  have hb := rad_bounds x
  change (rad x - planarRadius (0 : Fin 2)) * (rad x - cuspInternalRadius 0) ≤ 0 ↔ _
  simp only [planarRadius, cuspInternalRadius, Fin.val_zero, ↓reduceIte]
  constructor
  · intro h
    change 2 ≤ rad x
    by_contra hlt
    rw [not_le] at hlt
    have : 0 < (rad x - 3) * (rad x - 2) :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  · intro h
    have h' : 2 ≤ rad x := h
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hb.2]) (by linarith)

theorem range_cuspPiece_one :
    range (cuspPiece 1).map = {x | rad x ≤ 1} := by
  rw [cuspPiece, ExternalPortBand.range_bandPiece]
  ext x
  have hb := rad_bounds x
  change (rad x - planarRadius (1 : Fin 2)) * (rad x - cuspInternalRadius 1) ≤ 0 ↔ _
  simp only [planarRadius, cuspInternalRadius, Fin.val_one, one_ne_zero, ↓reduceIte]
  constructor
  · intro h
    change rad x ≤ 1
    by_contra hlt
    rw [not_le] at hlt
    have : 0 < (rad x - 1 / 2) * (rad x - 1) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · intro h
    have h' : rad x ≤ 1 := h
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hb.1]) (by linarith)

theorem range_cuspInternal (b : Fin 2) :
    (range fun t => (cuspPiece b).map
        (ExternalPortBand.bandProduct (cuspRadii b) (t, GraphManifold.iccEnd true))) =
      {x | rad x = cuspInternalRadius b} :=
  ExternalPortBand.range_bandEnd_map (cuspRadii b) true

def cuspFn (b : Fin 2) : carrierW.Carrier → ℝ :=
  carrierRadialFn (-(planarSign b * cuspInternalRadius b ^ 2)) (planarSign b)

theorem planarSign_ne_zero (b : Fin 2) : planarSign b ≠ 0 := by
  unfold planarSign
  split_ifs <;> norm_num

def cuspNear (b : Fin 2) : TopologicalSpace.Opens carrierW.Carrier :=
  ⟨{x | |rad x - cuspInternalRadius b| < 1 / 4},
    isOpen_lt (continuous_abs.comp (continuous_rad.sub continuous_const)) continuous_const⟩

theorem mem_cuspNear {b : Fin 2} {x : carrierW.Carrier} :
    x ∈ cuspNear b ↔ |rad x - cuspInternalRadius b| < 1 / 4 :=
  Iff.rfl

theorem cuspNear_interior (b : Fin 2) :
    (cuspNear b : Set carrierW.Carrier) ⊆ carrierW.interior := by
  intro x hx
  have hx' := abs_lt.mp (mem_cuspNear.mp hx)
  have hr : 1 ≤ cuspInternalRadius b ∧ cuspInternalRadius b ≤ 2 := by
    unfold cuspInternalRadius; split_ifs <;> norm_num
  exact mem_carrier_interior (by linarith [hx'.1, hr.1]) (by linarith [hx'.2, hr.2])

theorem cuspFn_eq (b : Fin 2) (x : carrierW.Carrier) :
    cuspFn b x = planarSign b * (rad x ^ 2 - cuspInternalRadius b ^ 2) := by
  rw [cuspFn, carrierRadialFn]
  ring

theorem cusp_internal_eq (b : Fin 2) :
    {x | rad x = cuspInternalRadius b} =
      {x | x ∈ cuspNear b ∧ cuspFn b x = 0} := by
  ext x
  have hσ := planarSign_ne_zero b
  have hr : 0 < cuspInternalRadius b := by
    unfold cuspInternalRadius; split_ifs <;> norm_num
  have hx := rad_pos x
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · change |rad x - cuspInternalRadius b| < 1 / 4
      rw [show rad x = cuspInternalRadius b from h, sub_self, abs_zero]
      norm_num
    · rw [cuspFn_eq, show rad x = cuspInternalRadius b from h, sub_self, mul_zero]
  · rintro ⟨-, h⟩
    rw [cuspFn_eq] at h
    have h2 : rad x ^ 2 - cuspInternalRadius b ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left hσ
    have h3 : (rad x - cuspInternalRadius b) *
        (rad x + cuspInternalRadius b) = 0 := by
      rw [← h2]; ring
    have h4 : rad x + cuspInternalRadius b ≠ 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right h4)

theorem cusp_near_eq (b : Fin 2) :
    range (cuspPiece b).map ∩ cuspNear b =
      {x | x ∈ cuspNear b ∧ cuspFn b x ≤ 0} := by
  ext x
  have hx := rad_pos x
  fin_cases b
  · change x ∈ range (cuspPiece 0).map ∩ cuspNear 0 ↔
      x ∈ cuspNear 0 ∧ cuspFn 0 x ≤ 0
    rw [range_cuspPiece_zero, cuspFn_eq]
    simp only [mem_inter_iff, Set.mem_ofPred_eq, planarSign, cuspInternalRadius, Fin.val_zero,
      ↓reduceIte]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, h1⟩
  · change x ∈ range (cuspPiece 1).map ∩ cuspNear 1 ↔
      x ∈ cuspNear 1 ∧ cuspFn 1 x ≤ 0
    rw [range_cuspPiece_one, cuspFn_eq]
    simp only [mem_inter_iff, Set.mem_ofPred_eq, planarSign, cuspInternalRadius, Fin.val_one,
      one_ne_zero, ↓reduceIte]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, h1⟩

theorem cusp_external_end (b : Fin 2) (t : Torus) :
    (cuspPiece b).map (ExternalPortBand.bandProduct (cuspRadii b) (t, GraphManifold.iccEnd false)) =
      portsE.torusMap b t := by
  apply Subtype.ext
  rw [portsE_torusMap_val, planarCircleMap_eq]
  change ((ULift.up ((ExternalPortBand.bandRadius (cuspRadii b) (GraphManifold.iccEnd false)) •
    planarTwist b (t.1 : ℂ)), t.2) : PlaneLift.{0} × Circle) = _
  rw [ExternalPortBand.bandRadius_iccEnd]
  rfl

theorem cusp_collar_owned (b : Fin 2) :
    (portsE.collar b).target ⊆ range (cuspPiece b).map := by
  intro x hx
  fin_cases b
  · change x ∈ range (cuspPiece 0).map
    rw [range_cuspPiece_zero]
    have h := mem_portsE_target_zero.mp hx
    change 2 ≤ rad x
    linarith
  · change x ∈ range (cuspPiece 1).map
    rw [range_cuspPiece_one]
    have h := mem_portsE_target_one.mp hx
    change rad x ≤ 1
    linarith

theorem cusp_collar_closure_off (b : Fin 2) :
    Disjoint (closure (portsE.collar b).target)
      (range fun t => (cuspPiece b).map
        (ExternalPortBand.bandProduct (cuspRadii b) (t, GraphManifold.iccEnd true))) := by
  rw [range_cuspInternal]
  fin_cases b
  · refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h1 := closure_portsE_target_zero hx
    change 11 / 4 ≤ rad x at h1
    change rad x = cuspInternalRadius 0 at hx'
    simp only [cuspInternalRadius, Fin.val_zero, ↓reduceIte] at hx'
    linarith
  · refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h1 := closure_portsE_target_one hx
    change rad x ≤ 3 / 4 at h1
    change rad x = cuspInternalRadius 1 at hx'
    simp only [cuspInternalRadius, Fin.val_one, one_ne_zero, ↓reduceIte] at hx'
    linarith

theorem cusp_disjoint :
    Pairwise fun b b' : Fin 2 => Disjoint (range (cuspPiece b).map)
      (range (cuspPiece b').map) := by
  have h01 : Disjoint (range (cuspPiece 0).map) (range (cuspPiece 1).map) := by
    rw [range_cuspPiece_zero, range_cuspPiece_one]
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    change 2 ≤ rad x at hx
    change rad x ≤ 1 at hx'
    linarith
  intro b b' hne
  fin_cases b <;> fin_cases b'
  · exact (hne rfl).elim
  · exact h01
  · exact h01.symm
  · exact (hne rfl).elim

def extportCuspCores : CuspCores carrierW portsE where
  ports := productBoundary_eq.{0} 2 (Or.inl rfl)
  piece := cuspPiece
  product b := ExternalPortBand.bandProduct (cuspRadii b)
  external_end := cusp_external_end
  collar_owned := cusp_collar_owned
  collar_closure_off := cusp_collar_closure_off
  disjoint := cusp_disjoint
  cuspFn := cuspFn
  near := cuspNear
  near_interior := cuspNear_interior
  fn_smooth _ := (contMDiff_carrierRadialFn _ _).contMDiffOn
  fn_regular b x _ _ := carrierRadialFn_regular (planarSign_ne_zero b) x
  internal_eq b := (range_cuspInternal b).trans (cusp_internal_eq b)
  near_eq := cusp_near_eq
  internalModelFace b := ExternalPortBand.bandModelFace (cuspRadii b) true
  internalModelFace_eq _ := rfl
  externalModelFace b := ExternalPortBand.bandModelFace (cuspRadii b) false
  externalModelFace_eq _ := rfl
  modelFace_cases b F := (ExternalPortBand.bandModelFace_cases (cuspRadii b) F).elim Or.inr Or.inl

theorem extportCuspCores_piece (b : Fin 2) :
    extportCuspCores.piece b = cuspPiece b :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.ExternalPortCusps

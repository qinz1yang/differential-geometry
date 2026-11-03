module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.CycleBalls
public import DifferentialGeometry.Geometry.Coordinates.SphereHeight
public import DifferentialGeometry.Analysis.Real.StereographicHeight
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Manifold
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance sphereFourDim :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

local instance ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance ballConnected : ConnectedSpace (ClosedCell 3) :=
  closedCell_three_connectedSpace

abbrev sphereW : CompactCarrier.{0} :=
  NoCuts.carrier standardThreeSphereLift.{0}

abbrev spherePole : EuclideanSpace ℝ (Fin 4) :=
  (cycleBallPole : EuclideanSpace ℝ (Fin 4))

def spherePoint (x : sphereW.Carrier) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  x.down

theorem spherePoint_ambient (b : Bool) (y : EuclideanSpace ℝ (Fin 3)) :
    spherePoint (cycleBallAmbient b y) =
      if b then -(stereographic' 3 cycleBallPole).symm y else
        (stereographic' 3 cycleBallPole).symm y :=
  cycleBallAmbient_apply b y

theorem spherePoint_injective : Injective spherePoint := fun _ _ h => ULift.ext h

def sphereHeight (x : sphereW.Carrier) : ℝ :=
  ⟪(spherePoint x : EuclideanSpace ℝ (Fin 4)), spherePole⟫_ℝ

theorem inner_stereographic_symm (y : EuclideanSpace ℝ (Fin 3)) :
    ⟪((stereographic' 3 cycleBallPole).symm y : EuclideanSpace ℝ (Fin 4)), spherePole⟫_ℝ =
      (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) := by
  simpa [spherePole] using
    DifferentialGeometry.Geometry.Sphere.inner_stereographic_symm (n := 3) cycleBallPole y

theorem sphereHeight_ambient_false (y : EuclideanSpace ℝ (Fin 3)) :
    sphereHeight (cycleBallAmbient false y) = (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) := by
  unfold sphereHeight
  rw [spherePoint_ambient]
  exact inner_stereographic_symm y

theorem sphereHeight_ambient_true (y : EuclideanSpace ℝ (Fin 3)) :
    sphereHeight (cycleBallAmbient true y) = -((‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4)) := by
  unfold sphereHeight
  rw [spherePoint_ambient]
  simp only [ite_true, coe_neg_sphere, inner_neg_left]
  rw [inner_stereographic_symm]

theorem exists_ambient_false {x : sphereW.Carrier} (hx : spherePoint x ≠ cycleBallPole) :
    ∃ y, cycleBallAmbient false y = x := by
  refine ⟨stereographic' 3 cycleBallPole (spherePoint x), ?_⟩
  apply spherePoint_injective
  rw [spherePoint_ambient]
  simp only [Bool.false_eq_true, ite_false]
  exact (stereographic' 3 cycleBallPole).left_inv (by simpa using hx)

theorem exists_ambient_true {x : sphereW.Carrier} (hx : spherePoint x ≠ -cycleBallPole) :
    ∃ y, cycleBallAmbient true y = x := by
  have hx' : -spherePoint x ≠ cycleBallPole := by
    intro h
    exact hx (by rw [← h, neg_neg])
  refine ⟨stereographic' 3 cycleBallPole (-spherePoint x), ?_⟩
  apply spherePoint_injective
  rw [spherePoint_ambient]
  simp only [ite_true]
  rw [(stereographic' 3 cycleBallPole).left_inv (by simpa using hx'), neg_neg]

theorem sphereHeight_le_one (x : sphereW.Carrier) : |sphereHeight x| ≤ 1 := by
  simpa [sphereHeight, spherePole] using
    DifferentialGeometry.Geometry.Sphere.abs_height_le_one spherePole
      (by simp [spherePole]) (spherePoint x)

theorem sphereHeight_eq_one_iff {x : sphereW.Carrier} :
    sphereHeight x = 1 ↔ spherePoint x = cycleBallPole := by
  have h := DifferentialGeometry.Geometry.Sphere.height_eq_one_iff spherePole
    (by simp [spherePole]) (spherePoint x)
  simpa [sphereHeight, spherePole, Subtype.ext_iff] using h

theorem sphereHeight_eq_neg_one_iff {x : sphereW.Carrier} :
    sphereHeight x = -1 ↔ spherePoint x = -cycleBallPole := by
  have h := DifferentialGeometry.Geometry.Sphere.height_eq_neg_one_iff spherePole
    (by simp [spherePole]) (spherePoint x)
  simpa [sphereHeight, spherePole, Subtype.ext_iff] using h

abbrev sphereLift : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphereW.Carrier :=
  standardThreeSphereLiftDiffeomorph.{0}

def sphereHeight₀ (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  ⟪(q : EuclideanSpace ℝ (Fin 4)), spherePole⟫_ℝ

theorem sphereHeight_eq_comp : sphereHeight = sphereHeight₀ ∘ sphereLift.symm :=
  rfl

theorem sphereHeight₀_eq : sphereHeight₀ = (innerSL ℝ spherePole) ∘
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := by
  funext q
  exact real_inner_comm _ _

theorem contMDiff_sphereHeight₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ sphereHeight₀ := by
  rw [sphereHeight₀_eq]
  exact (innerSL ℝ spherePole).contDiff.contMDiff.comp contMDiff_coe_sphere

theorem contMDiff_sphereHeight : ContMDiff sphereW.model 𝓘(ℝ, ℝ) ∞ sphereHeight := by
  rw [sphereHeight_eq_comp]
  exact (DifferentialGeometry.Geometry.Sphere.contMDiff_height (n := 3) spherePole).comp
    sphereLift.symm.contMDiff

private theorem mfderiv_ne_zero_iff_mvfderiv_ne_zero {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {f : M → ℝ} {x : M} :
    mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 ↔ mvfderiv I f x ≠ 0 := by
  have hmvf : mvfderiv I f x =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).toContinuousLinearMap.comp
        (mfderiv I 𝓘(ℝ, ℝ) f x) := rfl
  constructor
  · intro hmf hmv
    apply hmf
    ext v
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).injective
    have h := congrArg (fun L => L v) hmv
    rw [hmvf, ContinuousLinearMap.comp_apply, zero_apply] at h
    exact h
  · intro hmv hmf
    apply hmv
    rw [hmvf, hmf]
    exact ContinuousLinearMap.comp_zero _

theorem mfderiv_sphereHeight_ne_zero {x : sphereW.Carrier} (hx : |sphereHeight x| < 1) :
    mfderiv sphereW.model 𝓘(ℝ, ℝ) sphereHeight x ≠ 0 := by
  set q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := sphereLift.symm x with hq
  have hxq : |sphereHeight₀ q| < 1 := by
    have hx' : |(sphereHeight₀ ∘ sphereLift.symm) x| < 1 := by
      simpa [sphereHeight_eq_comp] using hx
    simpa [Function.comp_def, hq] using hx' 
  have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) sphereHeight₀ q ≠ 0 :=
    (DifferentialGeometry.Geometry.Sphere.mfderiv_height_ne_zero (n := 3)
      spherePole (by simp [spherePole]) q).2 hxq
  have hcomp : mvfderiv sphereW.model sphereHeight x =
      (mvfderiv (𝓡 3) sphereHeight₀ q).comp
        (mfderiv sphereW.model (𝓡 3) sphereLift.symm x) := by
    rw [sphereHeight_eq_comp]
    exact mvfderiv_comp x (contMDiff_sphereHeight₀.mdifferentiableAt (by simp))
      (sphereLift.symm.contMDiff.mdifferentiableAt (by simp))
  intro hzero
  have hzero_mv : mvfderiv sphereW.model sphereHeight x = 0 := by
    by_contra hne
    exact ((mfderiv_ne_zero_iff_mvfderiv_ne_zero).2 hne) hzero
  have hqmv : mvfderiv (𝓡 3) sphereHeight₀ q = 0 := by
    ext v
    obtain ⟨w, hw⟩ := (sphereLift.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective v
    change mfderiv sphereW.model (𝓡 3) sphereLift.symm x w = v at hw
    have h := congrArg (fun L => L w) hzero_mv
    rw [hcomp, ContinuousLinearMap.comp_apply, hw] at h
    exact h
  apply hd
  by_contra hne
  exact ((mfderiv_ne_zero_iff_mvfderiv_ne_zero).1 hne) hqmv

theorem ambient_source_ball (r : ℝ) :
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) r ⊆ (cycleBallAmbient false).source := by
  rw [cycleBallAmbient_source]
  exact subset_univ _

def sphereInnerBall : PieceEmbedding sphereW where
  Piece := ClosedCell 3
  map := closedCellChartMap (cycleBallAmbient false) 0 (1 / 2)
  smooth := contMDiff_closedCellChartMap _ 0 (by norm_num) (ambient_source_ball _)
  mfderiv_bijective x := by
    have hi := injective_mfderiv_closedCellChartMap (cycleBallAmbient false) 0
      (r := 1 / 2) (by norm_num) (ambient_source_ball _) x
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩
  injective := by
    intro x y hxy
    have h := (cycleBallAmbient false).injOn (by rw [cycleBallAmbient_source]; exact mem_univ _)
      (by rw [cycleBallAmbient_source]; exact mem_univ _) hxy
    simp only [zero_add] at h
    exact Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)

theorem sphereInnerBall_apply (x : ClosedCell 3) :
    sphereInnerBall.map x = cycleBallAmbient false ((1 / 2 : ℝ) • x.val) := by
  change cycleBallAmbient false (0 + (1 / 2 : ℝ) • x.val) = _
  rw [zero_add]

theorem sphereHeight_innerBall (x : ClosedCell 3) :
    sphereHeight (sphereInnerBall.map x) = (‖x.val‖ ^ 2 / 4 - 4) / (‖x.val‖ ^ 2 / 4 + 4) := by
  rw [sphereInnerBall_apply, sphereHeight_ambient_false, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring_nf

theorem sphereHeight_outerBall (x : ClosedCell 3) :
    sphereHeight ((cycleBallPiece true).map x) = -((‖x.val‖ ^ 2 - 4) / (‖x.val‖ ^ 2 + 4)) :=
  sphereHeight_ambient_true x.val

theorem closedCell_isBoundaryPoint_iff {x : ClosedCell 3} :
    (𝓡∂ 3).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  change x ∈ (𝓡∂ 3).boundary (ClosedCell 3) ↔ _
  rw [closedCell_boundary_eq_sphere]
  rfl

theorem stereoHeight_le_iff {t c : ℝ} (ht : 0 ≤ t) (hc : c < 1) :
    (t - 4) / (t + 4) ≤ c ↔ t ≤ 4 * (1 + c) / (1 - c) :=
  DifferentialGeometry.Analysis.Real.stereoHeight_le_iff (a := 4) (by norm_num) ht hc

theorem stereoHeight_eq_iff {t c : ℝ} (ht : 0 ≤ t) (hc : c < 1) :
    (t - 4) / (t + 4) = c ↔ t = 4 * (1 + c) / (1 - c) :=
  DifferentialGeometry.Analysis.Real.stereoHeight_eq_iff (a := 4) (by norm_num) ht hc

theorem sphereHeight_pole : sphereHeight (ULift.up cycleBallPole) = 1 :=
  sphereHeight_eq_one_iff.2 rfl

theorem sphereHeight_antipole : sphereHeight (ULift.up (-cycleBallPole)) = -1 :=
  sphereHeight_eq_neg_one_iff.2 rfl

theorem pieceBoundary_innerBall :
    pieceBoundary sphereInnerBall = {x | sphereHeight x + 15 / 17 = 0} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : ‖v.val‖ = 1 := closedCell_isBoundaryPoint_iff.1 hv
    change sphereHeight (sphereInnerBall.map v) + 15 / 17 = 0
    rw [show sphereHeight (sphereInnerBall.map v) = _ from sphereHeight_innerBall v, h1]
    norm_num
  · intro hx
    change sphereHeight x + 15 / 17 = 0 at hx
    have hne : spherePoint x ≠ cycleBallPole := by
      intro h
      rw [sphereHeight_eq_one_iff.2 h] at hx
      norm_num at hx
    obtain ⟨y, rfl⟩ := exists_ambient_false hne
    rw [sphereHeight_ambient_false] at hx
    have hy := (stereoHeight_eq_iff (sq_nonneg ‖y‖) (by norm_num : (-15 / 17 : ℝ) < 1)).1
      (by linarith)
    have hy' : ‖y‖ = 1 / 2 := by
      have h4 : ‖y‖ ^ 2 = (1 / 2) ^ 2 := by rw [hy]; norm_num
      exact (pow_left_inj₀ (norm_nonneg y) (by norm_num) two_ne_zero).1 h4
    have hv : ‖(2 : ℝ) • y‖ ≤ 1 := by
      rw [norm_smul, hy']
      norm_num
    refine ⟨⟨(2 : ℝ) • y, hv⟩, closedCell_isBoundaryPoint_iff.2 ?_, ?_⟩
    · change ‖(2 : ℝ) • y‖ = 1
      rw [norm_smul, hy']
      norm_num
    · rw [sphereInnerBall_apply]
      change cycleBallAmbient false ((1 / 2 : ℝ) • (2 : ℝ) • y) = _
      rw [smul_smul]
      norm_num

theorem range_innerBall :
    range sphereInnerBall.map = {x | sphereHeight x + 15 / 17 ≤ 0} := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change sphereHeight (sphereInnerBall.map v) + 15 / 17 ≤ 0
    rw [show sphereHeight (sphereInnerBall.map v) = _ from sphereHeight_innerBall v]
    have hv : ‖v.val‖ ^ 2 / 4 ≤ 1 / 4 := by
      have := v.property
      have h0 := norm_nonneg v.val
      nlinarith
    have := (stereoHeight_le_iff (by positivity : (0 : ℝ) ≤ ‖v.val‖ ^ 2 / 4)
      (by norm_num : (-15 / 17 : ℝ) < 1)).2 (by norm_num; linarith)
    linarith
  · intro hx
    change sphereHeight x + 15 / 17 ≤ 0 at hx
    have hne : spherePoint x ≠ cycleBallPole := by
      intro h
      rw [sphereHeight_eq_one_iff.2 h] at hx
      norm_num at hx
    obtain ⟨y, rfl⟩ := exists_ambient_false hne
    rw [sphereHeight_ambient_false] at hx
    have hy := (stereoHeight_le_iff (sq_nonneg ‖y‖) (by norm_num : (-15 / 17 : ℝ) < 1)).1
      (by linarith)
    have hy' : ‖y‖ ≤ 1 / 2 := by
      have h4 : ‖y‖ ^ 2 ≤ (1 / 2) ^ 2 := by rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg y) (by norm_num) two_ne_zero).1 h4
    have hv : ‖(2 : ℝ) • y‖ ≤ 1 := by
      rw [norm_smul]
      norm_num
      linarith
    refine ⟨⟨(2 : ℝ) • y, hv⟩, ?_⟩
    rw [sphereInnerBall_apply]
    change cycleBallAmbient false ((1 / 2 : ℝ) • (2 : ℝ) • y) = _
    rw [smul_smul]
    norm_num

theorem pieceBoundary_outerBall :
    pieceBoundary (cycleBallPiece true) = {x | 3 / 5 - sphereHeight x = 0} := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h1 : ‖v.val‖ = 1 := closedCell_isBoundaryPoint_iff.1 hv
    change 3 / 5 - sphereHeight ((cycleBallPiece true).map v) = 0
    rw [show sphereHeight ((cycleBallPiece true).map v) = _ from sphereHeight_outerBall v, h1]
    norm_num
  · intro hx
    change 3 / 5 - sphereHeight x = 0 at hx
    have hne : spherePoint x ≠ -cycleBallPole := by
      intro h
      rw [sphereHeight_eq_neg_one_iff.2 h] at hx
      norm_num at hx
    obtain ⟨y, rfl⟩ := exists_ambient_true hne
    rw [sphereHeight_ambient_true] at hx
    have hy := (stereoHeight_eq_iff (sq_nonneg ‖y‖) (by norm_num : (-3 / 5 : ℝ) < 1)).1
      (by linarith)
    have hy' : ‖y‖ = 1 := by
      have h4 : ‖y‖ ^ 2 = 1 ^ 2 := by rw [hy]; norm_num
      exact (pow_left_inj₀ (norm_nonneg y) (by norm_num) two_ne_zero).1 h4
    exact ⟨⟨y, hy'.le⟩, closedCell_isBoundaryPoint_iff.2 hy', rfl⟩

theorem range_outerBall :
    range (cycleBallPiece true).map = {x | 3 / 5 - sphereHeight x ≤ 0} := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    change 3 / 5 - sphereHeight ((cycleBallPiece true).map v) ≤ 0
    rw [show sphereHeight ((cycleBallPiece true).map v) = _ from sphereHeight_outerBall v]
    have hv : ‖v.val‖ ^ 2 ≤ 1 := by
      have := v.property
      have h0 := norm_nonneg v.val
      nlinarith
    have := (stereoHeight_le_iff (sq_nonneg ‖v.val‖) (by norm_num : (-3 / 5 : ℝ) < 1)).2
      (by rw [show (4 * (1 + -3 / 5) / (1 - -3 / 5) : ℝ) = 1 by norm_num]; exact hv)
    linarith
  · intro hx
    change 3 / 5 - sphereHeight x ≤ 0 at hx
    have hne : spherePoint x ≠ -cycleBallPole := by
      intro h
      rw [sphereHeight_eq_neg_one_iff.2 h] at hx
      norm_num at hx
    obtain ⟨y, rfl⟩ := exists_ambient_true hne
    rw [sphereHeight_ambient_true] at hx
    have hy := (stereoHeight_le_iff (sq_nonneg ‖y‖) (by norm_num : (-3 / 5 : ℝ) < 1)).1
      (by linarith)
    have hy' : ‖y‖ ≤ 1 := by
      have h4 : ‖y‖ ^ 2 ≤ 1 ^ 2 := by norm_num at hy ⊢; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg y) (by norm_num) two_ne_zero).1 h4
    exact ⟨⟨y, hy'⟩, rfl⟩

def sphereZeroPiece : Fin 2 → PieceEmbedding sphereW
  | 0 => sphereInnerBall
  | 1 => cycleBallPiece true

def sphereZeroRatio : Fin 2 → sphereW.Carrier → ℝ
  | 0 => fun x => sphereHeight x + 15 / 17
  | 1 => fun x => 3 / 5 - sphereHeight x

def sphereZeroModel : (i : Fin 2) →
    ZeroModel (sphereZeroPiece i) ⊕ {C : ClosedZeroPiece sphereW // C.piece = sphereZeroPiece i}
  | 0 => .inl (.ball (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞))
  | 1 => .inl (.ball (cycleBallModel true))

theorem sphereZeroRatio_smooth (i : Fin 2) :
    ContMDiff sphereW.model 𝓘(ℝ, ℝ) ∞ (sphereZeroRatio i) := by
  fin_cases i
  · exact contMDiff_sphereHeight.add contMDiff_const
  · exact contMDiff_const.sub contMDiff_sphereHeight

theorem sphereZeroRatio_mfderiv (i : Fin 2) (x : sphereW.Carrier) (hx : |sphereHeight x| < 1) :
    mfderiv sphereW.model 𝓘(ℝ, ℝ) (sphereZeroRatio i) x ≠ 0 := by
  have hS := (contMDiff_sphereHeight x).mdifferentiableAt (by simp) |>.hasMFDerivAt
  have hne := mfderiv_sphereHeight_ne_zero hx
  fin_cases i
  · have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + 15 / 17) (sphereHeight x)
        (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (sphereHeight x)).add_const (15 / 17 : ℝ)).hasMFDerivAt
    have hd := (hg.comp x hS).mfderiv
    change mfderiv sphereW.model 𝓘(ℝ, ℝ) ((fun t : ℝ => t + 15 / 17) ∘ sphereHeight) x ≠ 0
    rw [hd]
    exact hne
  · have hg : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => 3 / 5 - t) (sphereHeight x)
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (sphereHeight x)).const_sub (3 / 5 : ℝ)).hasMFDerivAt
    have hd := (hg.comp x hS).mfderiv
    change mfderiv sphereW.model 𝓘(ℝ, ℝ) ((fun t : ℝ => 3 / 5 - t) ∘ sphereHeight) x ≠ 0
    rw [hd]
    intro h0
    apply hne
    ext v
    have h2 : -(mfderiv sphereW.model 𝓘(ℝ, ℝ) sphereHeight x v) = 0 :=
      congrArg (fun L : TangentSpace sphereW.model x →L[ℝ] ℝ => L v) h0
    exact neg_eq_zero.1 h2

theorem sphereZeroRatio_zero (i : Fin 2) (x : sphereW.Carrier) (hx : sphereZeroRatio i x = 0) :
    |sphereHeight x| < 1 := by
  fin_cases i
  · change sphereHeight x + 15 / 17 = 0 at hx
    rw [abs_lt]
    constructor <;> linarith
  · change 3 / 5 - sphereHeight x = 0 at hx
    rw [abs_lt]
    constructor <;> linarith

theorem sphereZeroPiece_boundary (i : Fin 2) :
    pieceBoundary (sphereZeroPiece i) = {x | sphereZeroRatio i x = 0} := by
  fin_cases i
  · exact pieceBoundary_innerBall
  · exact pieceBoundary_outerBall

theorem sphereZeroPiece_range (i : Fin 2) :
    range (sphereZeroPiece i).map = {x | sphereZeroRatio i x ≤ 0} := by
  fin_cases i
  · exact range_innerBall
  · exact range_outerBall

def sphereZeroDomains : ZeroDomains sphereW where
  count := 2
  piece := sphereZeroPiece
  disjoint := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    rw [sphereZeroPiece_range] at hi hj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · change sphereHeight x + 15 / 17 ≤ 0 at hi
      change 3 / 5 - sphereHeight x ≤ 0 at hj
      linarith
    · change 3 / 5 - sphereHeight x ≤ 0 at hi
      change sphereHeight x + 15 / 17 ≤ 0 at hj
      linarith
    · exact hij rfl
  ratio := sphereZeroRatio
  near _ := ⊤
  near_interior _ _ _ := BoundarylessManifold.isInteriorPoint
  ratio_smooth := sphereZeroRatio_smooth
  ratio_regular i x hx := sphereZeroRatio_mfderiv i x (sphereZeroRatio_zero i x hx)
  zero_subset_near _ _ _ := trivial
  boundary_eq := sphereZeroPiece_boundary
  range_eq := sphereZeroPiece_range
  model := sphereZeroModel

theorem sphereZeroDomains_count : sphereZeroDomains.count = 2 :=
  rfl

def sphereCuspCores : CuspCores sphereW (BoundaryTori.empty sphereW) where
  ports := by
    rw [BoundaryTori.empty_image]
    exact closedCarrier_boundary_eq_empty _
  piece b := b.elim0
  product b := b.elim0
  external_end b := b.elim0
  collar_owned b := b.elim0
  collar_closure_off b := b.elim0
  disjoint b := b.elim0
  cuspFn b := b.elim0
  near b := b.elim0
  near_interior b := b.elim0
  fn_smooth b := b.elim0
  fn_regular b := b.elim0
  internal_eq b := b.elim0
  near_eq b := b.elim0
  internalModelFace b := b.elim0
  internalModelFace_eq b := b.elim0
  externalModelFace b := b.elim0
  externalModelFace_eq b := b.elim0
  modelFace_cases b := b.elim0

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

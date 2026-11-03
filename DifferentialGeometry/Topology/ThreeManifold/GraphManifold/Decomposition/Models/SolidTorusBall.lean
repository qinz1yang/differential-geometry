module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapped
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Base
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialTorusCusp
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusBallChart
public import DifferentialGeometry.Topology.Manifold.ClosedCellChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall

abbrev Wc : CompactCarrier.{0} := RadialBand.carrier

local instance carrierCharts : ChartedSpace (EuclideanHalfSpace 3) Wc.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

local instance carrier_isManifold : IsManifold (𝓡∂ 3) ∞ Wc.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

local instance ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance ballConnected : ConnectedSpace (ClosedCell 3) :=
  closedCell_three_connectedSpace

def capLevel : ℝ := 4 / 5

def capRadius : ℝ := 3 / 5

def capS (x : ClosedCell 3) : SphereCarrier.{0} :=
  DifferentialGeometry.Topology.Manifold.closedCellChartMap graphChart 0 capRadius x

theorem capS_apply (x : ClosedCell 3) :
    capS x = graphMap (capRadius • x.val) := by
  change graphChart (0 + capRadius • x.val) = _
  rw [zero_add]
  rfl

theorem norm_cap_arg (x : ClosedCell 3) : ‖capRadius • x.val‖ ≤ 3 / 5 := by
  rw [norm_smul, capRadius, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have := x.property
  nlinarith

theorem cap_closedBall : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) capRadius ⊆
    graphChart.source := by
  intro v hv
  change v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1
  rw [mem_ball_zero_iff]
  rw [mem_closedBall_zero_iff] at hv
  have : capRadius = 3 / 5 := rfl
  linarith

theorem contMDiff_capS : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ capS :=
  DifferentialGeometry.Topology.Manifold.contMDiff_closedCellChartMap graphChart 0
    (by norm_num [capRadius]) cap_closedBall

theorem injective_mfderiv_capS (x : ClosedCell 3) :
    Injective (mfderiv (𝓡∂ 3) (𝓡 3) capS x) :=
  DifferentialGeometry.Topology.Manifold.injective_mfderiv_closedCellChartMap graphChart 0
    (by norm_num [capRadius]) cap_closedBall x

theorem sphereSecond_capS (x : ClosedCell 3) :
    sphereSecond (capS x) = graphSecond (capRadius • x.val) := by
  rw [capS_apply]
  have h := norm_cap_arg x
  exact sphereSecond_graphMap (by nlinarith [norm_nonneg (capRadius • x.val)])

theorem sphereFirst_capS (x : ClosedCell 3) :
    sphereFirst (capS x) = graphFirst (capRadius • x.val) := by
  rw [capS_apply]
  have h := norm_cap_arg x
  exact sphereFirst_graphMap (by nlinarith [norm_nonneg (capRadius • x.val)])

theorem re_second_capS (x : ClosedCell 3) :
    (sphereSecond (capS x)).re = √(1 - (9 / 25) * ‖x.val‖ ^ 2) := by
  rw [sphereSecond_capS, graphSecond_re, norm_smul, capRadius, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]
  congr 1
  ring

theorem cliffordHeight_capS_lt (x : ClosedCell 3) : cliffordHeight (capS x) < 0 := by
  have h1 := norm_sphereFirst_sq_eq (capS x)
  have h2 : ‖sphereFirst (capS x)‖ ^ 2 ≤ 9 / 25 := by
    rw [sphereFirst_capS, Complex.sq_norm, Complex.normSq_apply]
    simp only [graphFirst]
    have hn := DifferentialGeometry.Topology.Surface.norm_sq_three (capRadius • x.val)
    have hb := norm_cap_arg x
    have hs : (capRadius • x.val) 2 ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [norm_nonneg (capRadius • x.val)]
  nlinarith

def capW (x : ClosedCell 3) : Wc.Carrier :=
  ⟨capS x, (cliffordHeight_capS_lt x).le⟩

theorem capW_val (x : ClosedCell 3) : (capW x).val = capS x := rfl

theorem contMDiff_capW : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ capW :=
  (solidTorusAtlas.contMDiff_iff_subtype_val capW).mpr contMDiff_capS

theorem injective_capS : Injective capS := by
  intro x y hxy
  have hx : capRadius • x.val ∈ graphChart.source := cap_closedBall (by
    rw [mem_closedBall_zero_iff]; exact norm_cap_arg x |>.trans (by norm_num [capRadius]))
  have hy : capRadius • y.val ∈ graphChart.source := cap_closedBall (by
    rw [mem_closedBall_zero_iff]; exact norm_cap_arg y |>.trans (by norm_num [capRadius]))
  rw [capS_apply, capS_apply] at hxy
  have h := graphChart.injOn hx hy hxy
  apply Subtype.ext
  have := smul_right_injective (EuclideanSpace ℝ (Fin 3)) (show capRadius ≠ 0 by
    norm_num [capRadius]) h
  exact this

theorem injective_capW : Injective capW := fun _ _ h =>
  injective_capS (congrArg Subtype.val h)

theorem mfderiv_capW_bijective (x : ClosedCell 3) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) capW x) := by
  have hchain := mfderiv_comp x
    (contMDiff_solidTorus_val.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡∂ 3) (𝓡 3) (Subtype.val : Wc.Carrier → SphereCarrier.{0})
        (capW x))
    (contMDiff_capW.mdifferentiableAt (by simp))
  have hinj : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) capW x) := by
    have h1 : Injective (mfderiv (𝓡∂ 3) (𝓡 3)
        ((Subtype.val : Wc.Carrier → SphereCarrier.{0}) ∘ capW) x) :=
      injective_mfderiv_capS x
    have h2 := hchain ▸ h1
    exact Function.Injective.of_comp h2
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

def capPiece : PieceEmbedding Wc where
  Piece := ClosedCell 3
  map := capW
  smooth := contMDiff_capW
  mfderiv_bijective := mfderiv_capW_bijective
  injective := injective_capW

def ratioS (q : SphereCarrier.{0}) : ℝ := capLevel - (sphereSecond q).re

def ratioBall (p : Wc.Carrier) : ℝ := ratioS p.val

theorem contMDiff_ratioS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ratioS :=
  contMDiff_const.sub (Complex.reCLM.contDiff.contMDiff.comp contMDiff_sphereSecond)

theorem contMDiff_ratioBall : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ ratioBall :=
  contMDiff_ratioS.comp contMDiff_solidTorus_val

theorem mfderiv_ratioS_ne_zero_chart (v₀ : EuclideanSpace ℝ (Fin 3))
    (hv₀src : v₀ ∈ graphChart.source) (hv₀ne : v₀ ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ratioS (graphChart v₀) ≠ 0 := by
  have hlt1 : ‖v₀‖ < 1 := by
    have h := hv₀src
    change v₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 at h
    simpa using h
  have hpos : 0 < 1 - ‖v₀‖ ^ 2 := by nlinarith [norm_nonneg v₀]
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => capLevel - √(1 - ‖v‖ ^ 2)
  have hcoord : ratioS ∘ graphChart =ᶠ[nhds v₀] g := by
    filter_upwards [graphChart.open_source.mem_nhds hv₀src] with v hv
    have hv1 : ‖v‖ < 1 := by
      have h := hv
      change v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 at h
      simpa using h
    change capLevel - (sphereSecond (graphMap v)).re = capLevel - √(1 - ‖v‖ ^ 2)
    rw [sphereSecond_graphMap (by nlinarith [norm_nonneg v]), graphSecond_re]
  have hd : HasFDerivAt g (-((1 / (2 * √(1 - ‖v₀‖ ^ 2))) • (-((2 : ℕ) • innerSL ℝ v₀)))) v₀ :=
    (((hasStrictFDerivAt_norm_sq v₀).hasFDerivAt.const_sub (1 : ℝ)).sqrt hpos.ne').const_sub
      capLevel
  intro hzero
  have hchain := mfderiv_comp v₀
    ((contMDiff_ratioS (graphChart v₀)).mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ratioS (graphChart v₀))
    (graphChart.mdifferentiableAt (by simp) hv₀src)
  rw [hzero, ContinuousLinearMap.zero_comp, mfderiv_eq_fderiv, hcoord.fderiv_eq,
    hd.fderiv] at hchain
  have happ : (-((1 / (2 * √(1 - ‖v₀‖ ^ 2))) • (-((2 : ℕ) • innerSL ℝ v₀))) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) v₀ = 0 := DFunLike.congr_fun hchain v₀
  simp only [neg_apply, smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at happ
  have hs : 0 < √(1 - ‖v₀‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have hn : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀ne
  have h1 : 0 < (1 / (2 * √(1 - ‖v₀‖ ^ 2))) * (2 * ‖v₀‖ ^ 2) := by positivity
  linarith

theorem mfderiv_ratioS_ne_zero (p : SphereCarrier.{0}) (hp : 0 < (sphereSecond p).re)
    (hp1 : (sphereSecond p).re < 1) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ratioS p ≠ 0 := by
  have hptarget : p ∈ graphChart.target := hp
  have hv₀src : graphInv p ∈ graphChart.source := graphChart.map_target hptarget
  have hpv : graphChart (graphInv p) = p := graphChart.right_inv hptarget
  have hnorm : ‖graphInv p‖ ^ 2 = 1 - (sphereSecond p).re ^ 2 := norm_sq_graphInv p
  have hv₀ne : graphInv p ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    nlinarith
  have := mfderiv_ratioS_ne_zero_chart (graphInv p) hv₀src hv₀ne
  rwa [hpv] at this

theorem ratioBall_eq_zero_iff {p : Wc.Carrier} :
    ratioBall p = 0 ↔ (sphereSecond p.val).re = 4 / 5 := by
  rw [ratioBall, ratioS, capLevel, sub_eq_zero]
  exact eq_comm

theorem ratioBall_le_zero_iff {p : Wc.Carrier} :
    ratioBall p ≤ 0 ↔ 4 / 5 ≤ (sphereSecond p.val).re := by
  rw [ratioBall, ratioS, capLevel, sub_nonpos]

theorem cliffordHeight_lt_of_ratio {p : Wc.Carrier} (h : 4 / 5 ≤ (sphereSecond p.val).re) :
    cliffordHeight p.val < 0 := by
  have h1 := norm_sphereSecond_sq_eq p.val
  have h2 : (4 / 5 : ℝ) ^ 2 ≤ ‖sphereSecond p.val‖ ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num)
    exact h.trans (Complex.re_le_norm _)
  nlinarith

theorem ratioBall_regular (p : Wc.Carrier) (hp : ratioBall p = 0) :
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) ratioBall p ≠ 0 := by
  have hre := ratioBall_eq_zero_iff.1 hp
  have hval := solidTorusAtlas.mfderiv_subtypeVal_bijective p
  have hf := mfderiv_ratioS_ne_zero p.val (by rw [hre]; norm_num) (by rw [hre]; norm_num)
  have hchain := mfderiv_comp p
    ((contMDiff_ratioS p.val).mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) ratioS p.val)
    (contMDiff_solidTorus_val.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓡∂ 3) (𝓡 3) (Subtype.val : Wc.Carrier → SphereCarrier.{0}) p)
  intro hzero
  apply hf
  have hz : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (ratioS ∘ (Subtype.val : Wc.Carrier → SphereCarrier.{0})) p = 0 := hzero
  have hc := hchain.symm.trans hz
  ext v
  obtain ⟨u, hu⟩ := hval.2 v
  have h1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ratioS p.val)
      ((mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : Wc.Carrier → SphereCarrier.{0}) p) u) = 0 :=
    DFunLike.congr_fun hc u
  rw [hu] at h1
  exact h1

private lemma cap_inverse_scale_bound_STI {a b : ℝ}
    (hb : 4 / 5 ≤ b) (hab : a ^ 2 = 1 - b ^ 2) :
    (5 / 3 : ℝ) * a ≤ 1 := by
  have hb_sq : (4 / 5 : ℝ) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hb 2
  have ha_sq : a ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := by
    nlinarith only [hab, hb_sq]
  nlinarith only [ha_sq]

theorem exists_cap_preimage {p : Wc.Carrier} (h : 4 / 5 ≤ (sphereSecond p.val).re) :
    ∃ x : ClosedCell 3, capW x = p ∧
      ‖x.val‖ ^ 2 = (25 / 9) * (1 - (sphereSecond p.val).re ^ 2) := by
  have hpos : 0 < (sphereSecond p.val).re :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4 / 5) h
  have htarget : p.val ∈ graphChart.target := hpos
  have hnorm := norm_sq_graphInv p.val
  have hle : ‖(5 / 3 : ℝ) • graphInv p.val‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)]
    exact cap_inverse_scale_bound_STI h hnorm
  refine ⟨⟨(5 / 3 : ℝ) • graphInv p.val, hle⟩, ?_, ?_⟩
  · apply Subtype.ext
    change capS ⟨(5 / 3 : ℝ) • graphInv p.val, hle⟩ = p.val
    rw [capS_apply]
    change graphChart (capRadius • (5 / 3 : ℝ) • graphInv p.val) = p.val
    rw [smul_smul, show capRadius * (5 / 3 : ℝ) = 1 by norm_num [capRadius], one_smul]
    exact graphChart.right_inv htarget
  · change ‖(5 / 3 : ℝ) • graphInv p.val‖ ^ 2 = _
    rw [norm_smul, mul_pow, hnorm, Real.norm_eq_abs, sq_abs]
    ring

theorem range_capPiece : range capPiece.map = {p | ratioBall p ≤ 0} := by
  ext p
  constructor
  · rintro ⟨x₀, rfl⟩
    let x : ClosedCell 3 := x₀
    change ratioBall (capW x) ≤ 0
    rw [ratioBall_le_zero_iff]
    change 4 / 5 ≤ (sphereSecond (capS x)).re
    rw [re_second_capS]
    apply Real.le_sqrt_of_sq_le
    have := x.property
    nlinarith [norm_nonneg x.val]
  · intro hp
    obtain ⟨x, hx, -⟩ := exists_cap_preimage (ratioBall_le_zero_iff.1 hp)
    exact ⟨x, hx⟩

theorem closedCell_isBoundaryPoint {x : ClosedCell 3} :
    (𝓡∂ 3).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  change x ∈ (𝓡∂ 3).boundary (ClosedCell 3) ↔ _
  rw [DifferentialGeometry.Topology.Manifold.closedCell_boundary_eq_sphere 2]
  rfl

theorem pieceBoundary_capPiece :
    pieceBoundary capPiece = {p | ratioBall p = 0} := by
  ext p
  constructor
  · rintro ⟨x₀, hx, rfl⟩
    let x : ClosedCell 3 := x₀
    have h1 : ‖x.val‖ = 1 := closedCell_isBoundaryPoint.1 hx
    change ratioBall (capW x) = 0
    rw [ratioBall_eq_zero_iff]
    change (sphereSecond (capS x)).re = 4 / 5
    rw [re_second_capS, h1]
    rw [show (1 : ℝ) - 9 / 25 * 1 ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · intro hp
    have hre := ratioBall_eq_zero_iff.1 hp
    obtain ⟨x, hx, hn⟩ := exists_cap_preimage (by rw [hre])
    refine ⟨x, closedCell_isBoundaryPoint.2 ?_, hx⟩
    rw [hre] at hn
    have : ‖x.val‖ ^ 2 = 1 := by rw [hn]; norm_num
    have h0 : 0 ≤ ‖x.val‖ := norm_nonneg _
    nlinarith

def ballNear : TopologicalSpace.Opens Wc.Carrier :=
  ⟨{p | RadialBand.height p < 0}, isOpen_lt RadialBand.height_continuous continuous_const⟩

theorem ballNear_interior : (ballNear : Set Wc.Carrier) ⊆ Wc.interior := by
  intro p hp
  exact (solidTorus_isInteriorPoint_iff p).mpr hp

def ballZeroDomains : ZeroDomains Wc where
  count := 1
  piece _ := capPiece
  disjoint i j h := absurd (Subsingleton.elim i j) h
  ratio _ := ratioBall
  near _ := ballNear
  near_interior _ := ballNear_interior
  ratio_smooth _ := contMDiff_ratioBall
  ratio_regular _ p hp := ratioBall_regular p hp
  zero_subset_near _ _ hp :=
    cliffordHeight_lt_of_ratio ((ratioBall_eq_zero_iff.1 hp).ge)
  boundary_eq _ := pieceBoundary_capPiece
  range_eq _ := range_capPiece
  model _ := Sum.inl (.ball (Diffeomorph.refl (𝓡∂ 3) (ClosedCell 3) ∞))

theorem height_lt_of_ratio {p : Wc.Carrier} (h : 4 / 5 ≤ (sphereSecond p.val).re) :
    RadialBand.height p < -(1 / 4 : ℝ) := by
  have h1 := norm_sphereSecond_sq_eq p.val
  have h2 : (4 / 5 : ℝ) ^ 2 ≤ ‖sphereSecond p.val‖ ^ 2 := by
    apply pow_le_pow_left₀ (by norm_num)
    exact h.trans (Complex.re_le_norm _)
  change cliffordHeight p.val < -(1 / 4 : ℝ)
  nlinarith

theorem ball_cusp_disjoint :
    Disjoint (range capPiece.map) (range RadialBand.cuspPiece.map) := by
  rw [Set.disjoint_left]
  rintro p hp hc
  change p ∈ range RadialBand.cuspToCarrier at hc
  rw [RadialBand.cuspToCarrier_range] at hc
  have hr : p ∈ range capPiece.map := hp
  rw [range_capPiece] at hr
  have := height_lt_of_ratio (ratioBall_le_zero_iff.1 hr)
  have hc' : -(1 / 4 : ℝ) ≤ RadialBand.height p := hc
  linarith

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall

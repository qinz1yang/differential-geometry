module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldHypDisc
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Cayley
public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.PoincareDisk
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldDescentPhase
public import DifferentialGeometry.Geometry.Thurston.ScrewLift
import all DifferentialGeometry.Geometry.Thurston.Models.ConeModel
import all DifferentialGeometry.Geometry.Thurston.Models.CoordinateHomogeneity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex
open scoped ComplexConjugate ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace ClosedTriangle

namespace Hyp

open DifferentialGeometry.Geometry

def hb (x : ModelCoordinates) : ℂ := Complex.poincareDisk (planeOf x)

theorem normSq_planeOf (x : ModelCoordinates) : normSq (planeOf x) = x 0 ^ 2 + x 1 ^ 2 := by
  rw [normSq_apply, planeOf_re, planeOf_im]
  ring

theorem cay_alg (X E E' : ℝ) (hEE : E * E' = 1) :
    ((X * E' : ℝ) + ((X ^ 2 * E' / 2 + (E - E') / 2 : ℝ) : ℂ) * I) * ((X : ℂ) + I * E + I) =
      (I * ((X : ℂ) + I * E) + 1) * ((1 + (X ^ 2 * E' / 2 + (E + E') / 2) : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, one_re,
      one_im] <;> ring_nf
  · linear_combination hEE
  · linear_combination X * hEE

theorem hb_hyperboloidMap (l : ℝ) (g : ModelCoordinates) :
    hb (hyperboloidMap l g) = cay ((g 0 : ℂ) + I * (Real.exp (g 1) : ℂ)) := by
  have hH := hyperboloidHeight_hyperboloidMap l g
  have hsq : Real.sqrt (1 + normSq (planeOf (hyperboloidMap l g))) =
      g 0 ^ 2 * Real.exp (-g 1) / 2 + (Real.exp (g 1) + Real.exp (-g 1)) / 2 := by
    rw [← hH, hyperboloidHeight, normSq_planeOf]
    congr 1
    ring
  have h0 : hyperboloidMap l g 0 = g 0 * Real.exp (-g 1) := by simp [hyperboloidMap]
  have h1 : hyperboloidMap l g 1 =
      g 0 ^ 2 * Real.exp (-g 1) / 2 + (Real.exp (g 1) - Real.exp (-g 1)) / 2 := by
    simp [hyperboloidMap]
  have hEE : Real.exp (g 1) * Real.exp (-g 1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE := Real.exp_pos (g 1)
  have hE' := Real.exp_pos (-g 1)
  unfold hb Complex.poincareDisk cay
  rw [hsq]
  have hden : (g 0 : ℂ) + I * (Real.exp (g 1) : ℂ) + I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp only [add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add,
      zero_im] at this
    linarith
  have hD : (((1 + (g 0 ^ 2 * Real.exp (-g 1) / 2 + (Real.exp (g 1) + Real.exp (-g 1)) / 2)) :
      ℝ) : ℂ) ≠ 0 := by
    have : 0 < 1 + (g 0 ^ 2 * Real.exp (-g 1) / 2 + (Real.exp (g 1) + Real.exp (-g 1)) / 2) := by
      positivity
    exact ofReal_ne_zero.mpr this.ne'
  rw [div_eq_div_iff hD hden]
  have hp : planeOf (hyperboloidMap l g) = ((g 0 * Real.exp (-g 1) : ℝ) : ℂ) +
      ((g 0 ^ 2 * Real.exp (-g 1) / 2 + (Real.exp (g 1) - Real.exp (-g 1)) / 2 : ℝ) : ℂ) *
        I := by
    rw [planeOf, h0, h1]
  rw [hp]
  exact cay_alg (g 0) (Real.exp (g 1)) (Real.exp (-g 1)) hEE

theorem norm_mobUnit {V : ℂ} (hV : V + I ≠ 0) : ‖mobUnit V‖ = 1 := by
  unfold mobUnit
  have h : conj V - I = conj (V + I) := by simp only [map_add, conj_I]; ring
  rw [norm_div, norm_neg, h, norm_conj, div_self (norm_ne_zero_iff.mpr hV)]

theorem hyperboloidInv_zero (l : ℝ) : hyperboloidInv l 0 = 0 := by
  ext i
  fin_cases i <;> simp [hyperboloidInv, hyperboloidHeight]

def uhp (x : ModelCoordinates) : ℂ :=
  (hyperboloidInv 0 x 0 : ℂ) + I * (Real.exp (hyperboloidInv 0 x 1) : ℂ)

theorem hyperboloidInv_base (l : ℝ) (x : ModelCoordinates) :
    hyperboloidInv l x 0 = hyperboloidInv 0 x 0 ∧
      hyperboloidInv l x 1 = hyperboloidInv 0 x 1 := by
  constructor <;> simp [hyperboloidInv]

theorem hb_eq_cay_uhp (l : ℝ) (x : ModelCoordinates) : hb x = cay (uhp x) := by
  conv_lhs => rw [← hyperboloidMap_hyperboloidInv l x]
  rw [hb_hyperboloidMap, uhp, (hyperboloidInv_base l x).1, (hyperboloidInv_base l x).2]

theorem uhp_im_pos (x : ModelCoordinates) : 0 < (uhp x).im := by
  simp only [uhp, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, zero_mul, one_mul, zero_add]
  exact Real.exp_pos _

def hypShiftA (v : ModelCoordinates) : ℝ := Real.exp (hyperboloidInv 0 v 1)

def hypShiftB (v : ModelCoordinates) : ℝ := hyperboloidInv 0 v 0

theorem uhp_eq_shift (v : ModelCoordinates) : uhp v = hypShiftB v + hypShiftA v * I := by
  rw [uhp, hypShiftA, hypShiftB]
  push_cast
  ring

theorem hb_hyperboloidMap_shift (k : CoordinateModel)
    (hk : k = .hyperbolicProduct ∨ k = .universalSL2) (l : ℝ) (v x : ModelCoordinates) :
    hb (hyperboloidMap l (coordinateShift k (hyperboloidInv l 0) (hyperboloidInv l v)
      (hyperboloidInv l x))) = cay (hypShiftA v * uhp x + hypShiftB v) := by
  rw [hb_hyperboloidMap, hyperboloidInv_zero]
  congr 1
  have h0 := hyperboloidInv_base l v
  have h1 := hyperboloidInv_base l x
  rcases hk with rfl | rfl <;>
  · simp only [coordinateShift, coordinateShiftLinear, PiLp.add_apply, sub_zero]
    simp [h0.1, h0.2, h1.1, h1.2, uhp, hypShiftA, hypShiftB, Real.exp_add]
    ring

theorem recentre_hyperbolicProduct_apply
    (hm : ConnectionModel.hyperbolicProduct.baseCurvature ≤ 0) (v x : ModelCoordinates) :
    recentre .hyperbolicProduct hm v x = hyperboloidMap 0 (coordinateShift .hyperbolicProduct
      (hyperboloidInv 0 0) (hyperboloidInv 0 v) (hyperboloidInv 0 x)) := rfl

theorem recentre_universalSL2_apply (hm : ConnectionModel.universalSL2.baseCurvature ≤ 0)
    (v x : ModelCoordinates) :
    recentre .universalSL2 hm v x = hyperboloidMap 1 (coordinateShift .universalSL2
      (hyperboloidInv 1 0) (hyperboloidInv 1 v) (hyperboloidInv 1 x)) := rfl

theorem recentre_symm_hyperbolicProduct_apply
    (hm : ConnectionModel.hyperbolicProduct.baseCurvature ≤ 0) (v x : ModelCoordinates) :
    (recentre .hyperbolicProduct hm v).symm x = hyperboloidMap 0 (coordinateShift
      .hyperbolicProduct (hyperboloidInv 0 v) (hyperboloidInv 0 0) (hyperboloidInv 0 x)) := rfl

theorem hb_recentre (m : ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hmm : m = .hyperbolicProduct ∨ m = .universalSL2) (v x : ModelCoordinates) :
    hb (recentre m hm v x) = cay (hypShiftA v * uhp x + hypShiftB v) := by
  rcases hmm with rfl | rfl
  · rw [recentre_hyperbolicProduct_apply]
    exact hb_hyperboloidMap_shift _ (Or.inl rfl) 0 v x
  · rw [recentre_universalSL2_apply]
    exact hb_hyperboloidMap_shift _ (Or.inr rfl) 1 v x

theorem mob_hb_recentre (m : ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hmm : m = .hyperbolicProduct ∨ m = .universalSL2) (v x : ModelCoordinates) :
    Complex.diskMoebius (hb v) (hb (recentre m hm v x)) = mobUnit (uhp v) * hb x := by
  rw [hb_recentre m hm hmm, hb_eq_cay_uhp 0 v, hb_eq_cay_uhp 0 x, uhp_eq_shift v]
  exact mob_cay_affine _ (Real.exp_pos _) (uhp_im_pos x)

theorem hypDisc_mul_circle (θ : ℝ) (p : ℂ) :
    Complex.poincareDisk ((Circle.exp θ : ℂ) * p) =
      (Circle.exp θ : ℂ) * Complex.poincareDisk p := by
  exact Complex.poincareDisk_mul_circle θ p

theorem hb_screwDiffeomorph (θ s : ℝ) (y : ModelCoordinates) :
    hb (screwDiffeomorph θ s y) = (Circle.exp θ : ℂ) * hb y := by
  rw [hb, screwDiffeomorph_apply, planeOf_add_fibreShift, planeOf_planeRotation,
    hypDisc_mul_circle]
  rfl

theorem mob_hb_screwAt (m : ConnectionModel) (hm : m.baseCurvature ≤ 0)
    (hmm : m = .hyperbolicProduct ∨ m = .universalSL2) (v : ModelCoordinates) (p : ℕ+) (q : ℤ)
    (ℓ : ℝ) (x : ModelCoordinates) :
    Complex.diskMoebius (hb v) (hb (screwAt m hm v p q ℓ x)) =
      (Circle.exp (-2 * Real.pi / p) : ℂ) * Complex.diskMoebius (hb v) (hb x) := by
  change Complex.diskMoebius (hb v) (hb (recentre m hm v (screwDiffeomorph (-2 * Real.pi / p)
    (-ℓ * q / p) ((recentre m hm v).symm x)))) = _
  rw [mob_hb_recentre m hm hmm, hb_screwDiffeomorph]
  conv_rhs => rw [← (recentre m hm v).apply_symm_apply x]
  rw [mob_hb_recentre m hm hmm]
  ring

theorem screwAt_hyperbolicProduct_two (hm : ConnectionModel.hyperbolicProduct.baseCurvature ≤ 0)
    (v : ModelCoordinates) (p : ℕ+) (q : ℤ) (ℓ : ℝ) (x : ModelCoordinates) :
    screwAt .hyperbolicProduct hm v p q ℓ x 2 = x 2 - ℓ * q / p := by
  change recentre .hyperbolicProduct hm v (screwDiffeomorph (-2 * Real.pi / p)
    (-ℓ * q / p) ((recentre .hyperbolicProduct hm v).symm x)) 2 = _
  rw [recentre_hyperbolicProduct_apply, screwDiffeomorph_apply,
    recentre_symm_hyperbolicProduct_apply]
  simp [hyperboloidMap, hyperboloidInv, coordinateShift, coordinateShiftLinear, fibreShift]
  ring

def hypDiscInv (w : ℂ) : ℂ := 2 * w / ((1 - normSq w : ℝ) : ℂ)

theorem hypDisc_hypDiscInv {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.poincareDisk (hypDiscInv w) = w := by
  simpa [hypDiscInv, Complex.poincareDiskInv] using Complex.poincareDisk_poincareDiskInv hw

def hypVertex (w : ℂ) : ModelCoordinates := ofPlane (hypDiscInv w) 0

theorem hb_hypVertex {w : ℂ} (hw : ‖w‖ < 1) : hb (hypVertex w) = w := by
  rw [hb, hypVertex, planeOf_ofPlane, hypDisc_hypDiscInv hw]

theorem one_add_sqrt_pos (p : ℂ) : 0 < 1 + Real.sqrt (1 + normSq p) := by positivity

theorem hypDisc_eq_smul (p : ℂ) :
    Complex.poincareDisk p = (1 + Real.sqrt (1 + normSq p))⁻¹ • p := by
  exact Complex.poincareDisk_eq_smul p

theorem norm_hypDisc_lt_one (p : ℂ) : ‖Complex.poincareDisk p‖ < 1 := by
  exact Complex.norm_poincareDisk_lt_one p

theorem hypDisc_conj (p : ℂ) :
    Complex.poincareDisk (conj p) = conj (Complex.poincareDisk p) := by
  exact Complex.poincareDisk_conj p

theorem normSq_hypDisc (p : ℂ) :
    normSq (Complex.poincareDisk p) =
      normSq p / (1 + Real.sqrt (1 + normSq p)) ^ 2 := by
  exact Complex.normSq_poincareDisk p

theorem hypDiscInv_hypDisc (p : ℂ) : hypDiscInv (Complex.poincareDisk p) = p := by
  simpa [hypDiscInv, Complex.poincareDiskInv] using Complex.poincareDiskInv_poincareDisk p

theorem contDiff_normSq : ContDiff ℝ ∞ (fun u : ℂ => normSq u) := by
  have : (fun u : ℂ => normSq u) = fun u => u.re * u.re + u.im * u.im := by
    funext u; rw [normSq_apply]
  rw [this]
  exact (reCLM.contDiff.mul reCLM.contDiff).add (imCLM.contDiff.mul imCLM.contDiff)

theorem contDiff_hypDisc : ContDiff ℝ ∞ Complex.poincareDisk := by
  exact Complex.contDiff_poincareDisk

theorem hypDiscInv_eq_smul (w : ℂ) :
    hypDiscInv w = (2 / (1 - normSq w)) • w := by
  simpa [hypDiscInv, Complex.poincareDiskInv] using Complex.poincareDiskInv_eq_smul w

theorem contDiffAt_hypDiscInv {w : ℂ} (hw : normSq w ≠ 1) :
    ContDiffAt ℝ ∞ hypDiscInv w := by
  have : hypDiscInv = fun w => (2 / (1 - normSq w)) • w := funext hypDiscInv_eq_smul
  rw [this]
  exact (contDiffAt_const.div (contDiffAt_const.sub contDiff_normSq.contDiffAt)
    (sub_ne_zero.mpr (Ne.symm hw))).smul contDiffAt_id

theorem normSq_hypDisc_lt_one (p : ℂ) : normSq (Complex.poincareDisk p) < 1 := by
  exact Complex.normSq_poincareDisk_lt_one p

theorem fderiv_hypDisc_injective (p : ℂ) :
    Function.Injective (fderiv ℝ Complex.poincareDisk p) := by
  exact Complex.fderiv_poincareDisk_injective p

theorem det_fderiv_hypDisc_ne_zero (p : ℂ) :
    (fderiv ℝ Complex.poincareDisk p).det ≠ 0 := by
  exact Complex.det_fderiv_poincareDisk_ne_zero p
end Hyp

end ClosedTriangle

end DifferentialGeometry.Topology.ThreeManifold.Seifert

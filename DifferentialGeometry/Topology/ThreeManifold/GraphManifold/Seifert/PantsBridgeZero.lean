module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBridges
public import DifferentialGeometry.Analysis.Complex.Polar
public import DifferentialGeometry.Analysis.Complex.ArctanDerivative

public section

set_option autoImplicit false

open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBridgeZero

private theorem hasDerivAt_bridgeSigma (s : ℝ) :
    HasDerivAt PantsBridges.bridgeSigma (-(16 * s) / (1 + 4 * s ^ 2) ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + 4 * s ^ 2) (8 * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul 4).const_add 1 using 1
    push_cast
    ring
  have hne : (1 + 4 * s ^ 2) ≠ 0 := by positivity
  have h2 := ((hasDerivAt_const s (2 : ℝ)).div h1 hne).const_add (1 / 2)
  change HasDerivAt (fun t => 1 / 2 + 2 / (1 + 4 * t ^ 2)) _ s
  convert h2 using 1
  field_simp
  ring

theorem hasDerivAt_bridgeRho (s : ℝ) :
    HasDerivAt PantsBridges.bridgeRho (16 * s / (1 + 4 * s ^ 2) ^ 2) s := by
  have h1 : HasDerivAt (fun s : ℝ => 1 + 4 * s ^ 2) (8 * s) s := by
    convert ((hasDerivAt_pow 2 s).const_mul 4).const_add 1 using 1
    push_cast
    ring
  have hne : (1 + 4 * s ^ 2) ≠ 0 := by positivity
  have h2 := ((hasDerivAt_const s (2 : ℝ)).div h1 hne).const_sub 4
  change HasDerivAt (fun t => 4 - 2 / (1 + 4 * t ^ 2)) _ s
  convert h2 using 1
  field_simp
  ring

private theorem hasDerivAt_heightOne {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t => PantsBridges.heightOne t y) (-(x * y) / (2 * (x ^ 2 + y ^ 2) ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 + y ^ 2)) (8 * x) x := by
    convert ((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul 4 using 1
    push_cast
    ring
  have hne : 4 * (x ^ 2 + y ^ 2) ≠ 0 := by positivity
  have h2 := (hasDerivAt_const x y).div h1 hne
  change HasDerivAt (fun t => y / (4 * (t ^ 2 + y ^ 2))) _ x
  convert h2 using 1
  field_simp
  ring

private theorem hasDerivAt_holeInvRe {X Y : ℝ} (hY : 0 < Y) :
    HasDerivAt (fun t => PantsBridges.holeInvRe t Y) ((X ^ 2 - Y ^ 2) / (4 * (X ^ 2 + Y ^ 2) ^ 2)) X := by
  have h1 : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 + Y ^ 2)) (8 * X) X := by
    convert ((hasDerivAt_pow 2 X).add_const (Y ^ 2)).const_mul 4 using 1
    push_cast
    ring
  have hne : 4 * (X ^ 2 + Y ^ 2) ≠ 0 := by positivity
  have h2 := (hasDerivAt_neg' X).div h1 hne
  change HasDerivAt (fun t => -t / (4 * (t ^ 2 + Y ^ 2))) _ X
  convert h2 using 1
  field_simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffAt_bridgeSigma_comp {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w => PantsBridges.bridgeSigma (f w)) z := by
  unfold PantsBridges.bridgeSigma
  fun_prop (disch := positivity)

private theorem contDiffAt_bridgeRho_comp {f : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w => PantsBridges.bridgeRho (f w)) z := by
  unfold PantsBridges.bridgeRho
  fun_prop (disch := positivity)

private theorem contDiffAt_heightOne_comp {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : 0 < g z) :
    ContDiffAt ℝ ∞ (fun w => PantsBridges.heightOne (f w) (g w)) z := by
  unfold PantsBridges.heightOne
  fun_prop (disch := positivity)

private theorem contDiffAt_bridgeQ0_comp {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : 0 < g z) :
    ContDiffAt ℝ ∞ (fun w => PantsBridges.bridgeZeroImagSq (f w) (g w)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w => PantsBridges.bridgeZeroRadialFactor (f w) (g w)) z := by
    unfold PantsBridges.bridgeZeroRadialFactor
    fun_prop (disch := positivity)
  have h2 := contDiffAt_bridgeRho_comp hg
  have h3 := contDiffAt_bridgeSigma_comp (contDiffAt_heightOne_comp hf hg hz)
  unfold PantsBridges.bridgeZeroImagSq
  fun_prop

private theorem contDiffAt_sqrtQ0_comp {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : 0 < g z) :
    ContDiffAt ℝ ∞ (fun w => Real.sqrt (PantsBridges.bridgeZeroImagSq (f w) (g w))) z :=
  (contDiffAt_bridgeQ0_comp hf hg hz).sqrt (PantsBridges.bridgeZeroImagSq_pos hz).ne'

private theorem contDiffAt_bridgeRe0_comp {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : 0 < g z) :
    ContDiffAt ℝ ∞ (fun w => PantsBridges.bridgeRe0 (f w) (g w)) z := by
  have h2 := contDiffAt_bridgeRho_comp hg
  have h3 := contDiffAt_bridgeSigma_comp (contDiffAt_heightOne_comp hf hg hz)
  unfold PantsBridges.bridgeRe0
  fun_prop

private theorem contDiffAt_bridgeIm0_comp {f g : E → ℝ} {z : E} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (hz : 0 < g z) :
    ContDiffAt ℝ ∞ (fun w => PantsBridges.bridgeIm0 (f w) (g w)) z :=
  hf.mul (contDiffAt_sqrtQ0_comp hf hg hz)

theorem contDiffAt_bridgeRe0 {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (fun w : ℂ => PantsBridges.bridgeRe0 w.re w.im) z :=
  contDiffAt_bridgeRe0_comp (Complex.reCLM.contDiff.contDiffAt) (Complex.imCLM.contDiff.contDiffAt) hz

theorem contDiffAt_bridgeIm0 {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (fun w : ℂ => PantsBridges.bridgeIm0 w.re w.im) z :=
  contDiffAt_bridgeIm0_comp (Complex.reCLM.contDiff.contDiffAt) (Complex.imCLM.contDiff.contDiffAt) hz

theorem contDiffAt_bridgeZero {z : ℂ} (hz : 0 < z.im) : ContDiffAt ℝ ∞ PantsBridges.bridgeZero z :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    ((contDiffAt_bridgeRe0 hz).prodMk (contDiffAt_bridgeIm0 hz))

private theorem heightOne_neg (x y : ℝ) : PantsBridges.heightOne (-x) y = PantsBridges.heightOne x y := by
  simp only [PantsBridges.heightOne, neg_sq]

private theorem bridgeRe0_neg (x y : ℝ) : PantsBridges.bridgeRe0 (-x) y = PantsBridges.bridgeRe0 x y := by
  simp only [PantsBridges.bridgeRe0, heightOne_neg]

private theorem bridgeQ0_neg (x y : ℝ) : PantsBridges.bridgeZeroImagSq (-x) y = PantsBridges.bridgeZeroImagSq x y := by
  simp only [PantsBridges.bridgeZeroImagSq, PantsBridges.bridgeZeroRadialFactor, heightOne_neg, neg_sq]

private theorem bridgeIm0_neg (x y : ℝ) : PantsBridges.bridgeIm0 (-x) y = -PantsBridges.bridgeIm0 x y := by
  rw [PantsBridges.bridgeIm0, PantsBridges.bridgeIm0, bridgeQ0_neg, neg_mul]

theorem bridgeZero_neg_conj (z : ℂ) :
    PantsBridges.bridgeZero (-(starRingEnd ℂ) z) = (starRingEnd ℂ) (PantsBridges.bridgeZero z) := by
  apply Complex.ext
  · simp only [PantsBridges.bridgeZero_re, Complex.conj_re, Complex.neg_re, Complex.neg_im, Complex.conj_im,
      neg_neg]
    exact bridgeRe0_neg z.re z.im
  · simp only [PantsBridges.bridgeZero_im, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      neg_neg]
    exact bridgeIm0_neg z.re z.im

theorem angleZero_neg (x y : ℝ) : PantsBridges.angleZero (-x) y = -PantsBridges.angleZero x y := by
  rw [PantsBridges.angleZero, PantsBridges.angleZero, bridgeRe0_neg, bridgeIm0_neg, neg_div, Real.arctan_neg]

theorem angleZeroHole_neg (x y : ℝ) : PantsBridges.angleZeroHole (-x) y = -PantsBridges.angleZeroHole x y := by
  rw [PantsBridges.angleZeroHole, PantsBridges.angleZeroHole, bridgeRe0_neg, bridgeIm0_neg, neg_div, Real.arctan_neg]

theorem contDiffAt_angleZero {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ ∞ (fun w : ℂ => PantsBridges.angleZero w.re w.im) z :=
  Real.contDiff_arctan.contDiffAt.comp z
    ((contDiffAt_bridgeIm0 hz).div (contDiffAt_bridgeRe0 hz) (PantsBridges.bridgeRe0_pos hz).ne')

theorem exists_hasDerivAt_angleZero {x y : ℝ} (hy : 0 < y) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt (fun t => PantsBridges.angleZero t y) D x := by
  have hY1pos : 0 < PantsBridges.heightOne x y := PantsBridges.heightOne_pos hy
  have hσpos : 0 < PantsBridges.bridgeSigma (PantsBridges.heightOne x y) := by
    linarith [PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne x y)]
  have hS := (hasDerivAt_bridgeSigma (PantsBridges.heightOne x y)).comp x (hasDerivAt_heightOne (x := x) hy)
  have hR : HasDerivAt (fun t => PantsBridges.bridgeRe0 t y)
      (-(x * ((2 / 3) * PantsBridges.bridgeSigma (PantsBridges.heightOne x y) *
        (16 * PantsBridges.heightOne x y / (1 + 4 * PantsBridges.heightOne x y ^ 2) ^ 2) *
        (y / (2 * (x ^ 2 + y ^ 2) ^ 2))))) x := by
    have h := (((hasDerivAt_const x (PantsBridges.bridgeRho y ^ 2)).sub (hS.pow 2)).add_const
      (9 / 4)).div_const 3
    convert h using 1
    · funext t
      simp only [PantsBridges.bridgeRe0, Pi.sub_apply, Pi.pow_apply, Function.comp_apply]
    · simp only [Function.comp_apply]
      norm_num
      ring
  have hgd : DifferentiableAt ℝ (fun t => Real.sqrt (PantsBridges.bridgeZeroImagSq t y)) x :=
    (contDiffAt_sqrtQ0_comp (f := fun t => t) (g := Function.const ℝ y) contDiffAt_id
      contDiffAt_const hy).differentiableAt (by simp)
  have hI : HasDerivAt (fun t => PantsBridges.bridgeIm0 t y)
      (1 * Real.sqrt (PantsBridges.bridgeZeroImagSq x y) + x * deriv (fun t => Real.sqrt (PantsBridges.bridgeZeroImagSq t y)) x) x :=
    (hasDerivAt_id' x).mul hgd.hasDerivAt
  have hR0 : PantsBridges.bridgeRe0 x y ≠ 0 := (PantsBridges.bridgeRe0_pos hy).ne'
  refine ⟨_, ?_, DifferentialGeometry.Analysis.hasDerivAt_arctan_div hR hI hR0⟩
  have hsq : 0 < Real.sqrt (PantsBridges.bridgeZeroImagSq x y) := Real.sqrt_pos.2 (PantsBridges.bridgeZeroImagSq_pos hy)
  rcases eq_or_ne x 0 with hx | hx
  · subst hx
    have hI0 : PantsBridges.bridgeIm0 0 y = 0 := by simp [PantsBridges.bridgeIm0]
    have hRpos := PantsBridges.bridgeRe0_pos (x := 0) hy
    simp only [hI0, zero_mul, add_zero, one_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · have hK : ∀ s, (fun t => PantsBridges.bridgeRe0 t y) s ^ 2 + (fun t => PantsBridges.bridgeIm0 t y) s ^ 2 =
        PantsBridges.bridgeRho y ^ 2 := fun s => PantsBridges.bridgeRe0_sq_add_bridgeIm0_sq hy
    have hI0 : (fun t => PantsBridges.bridgeIm0 t y) x ≠ 0 := mul_ne_zero hx hsq.ne'
    rw [DifferentialGeometry.Analysis.arctan_div_deriv_eq hR hI hK hI0]
    simp only [PantsBridges.bridgeIm0, neg_neg]
    rw [mul_div_mul_left _ _ hx]
    positivity

theorem bridgeZero_eq_polar {z : ℂ} (hz : 0 < z.im) :
    PantsBridges.bridgeZero z = (PantsBridges.bridgeRho z.im : ℂ) * Complex.exp (Complex.I * (PantsBridges.angleZero z.re z.im : ℂ)) :=
  DifferentialGeometry.Analysis.eq_polar_of_re_pos (by linarith [PantsBridges.two_le_bridgeRho z.im]) (PantsBridges.bridgeRe0_pos hz)
    (PantsBridges.bridgeRe0_sq_add_bridgeIm0_sq hz)

theorem contDiffAt_angleZeroHole {z : ℂ} (hz : 0 < z.im) (h : 3 / 2 < PantsBridges.bridgeRe0 z.re z.im) :
    ContDiffAt ℝ ∞ (fun w : ℂ => PantsBridges.angleZeroHole w.re w.im) z :=
  Real.contDiff_arctan.contDiffAt.comp z
    ((contDiffAt_bridgeIm0 hz).div ((contDiffAt_bridgeRe0 hz).sub contDiffAt_const)
      (sub_pos.2 h).ne')

private theorem div_neg_aux {X P s c : ℝ} (hX : X ≠ 0) (hP : 0 < P) (hs : 0 < s) (hc : 0 < c) :
    X * P / (-X / c * s) < 0 := by
  have hs' := hs.ne'
  have hc' := hc.ne'
  rw [show X * P / (-X / c * s) = -(c * P / s) by field_simp]
  exact neg_neg_of_pos (by positivity)

theorem exists_hasDerivAt_angleZeroHole {X Y : ℝ} (hY : 0 < Y)
    (h : 3 / 2 < PantsBridges.bridgeRe0 (PantsBridges.holeInvRe X Y) (PantsBridges.holeInvIm X Y)) :
    ∃ D : ℝ, D < 0 ∧ HasDerivAt (fun t => PantsBridges.angleZeroHole (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y)) D X := by
  have ha : 0 < PantsBridges.holeInvIm X Y := PantsBridges.holeInvIm_pos hY
  have hρ : 0 < PantsBridges.bridgeRho (PantsBridges.holeInvIm X Y) := by linarith [PantsBridges.two_le_bridgeRho (PantsBridges.holeInvIm X Y)]
  have hR : ∃ P : ℝ, 0 < P ∧ HasDerivAt
      (fun t => PantsBridges.bridgeRe0 (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y) - 3 / 2) (-(X * P)) X := by
    have hfun : (fun t => PantsBridges.bridgeRe0 (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y) - 3 / 2) =
        fun t => (PantsBridges.bridgeRho (PantsBridges.holeInvIm t Y) ^ 2 - PantsBridges.bridgeSigma Y ^ 2 + 9 / 4) / 3 - 3 / 2 := by
      funext t
      rw [PantsBridges.bridgeRe0, PantsBridges.heightOne_holeInv hY]
    have hA : HasDerivAt (fun t => PantsBridges.holeInvIm t Y) (-(X * Y) / (2 * (X ^ 2 + Y ^ 2) ^ 2)) X :=
      hasDerivAt_heightOne hY
    have hS := (hasDerivAt_bridgeRho (PantsBridges.holeInvIm X Y)).comp X hA
    refine ⟨(2 / 3) * PantsBridges.bridgeRho (PantsBridges.holeInvIm X Y) *
        (16 * PantsBridges.holeInvIm X Y / (1 + 4 * PantsBridges.holeInvIm X Y ^ 2) ^ 2) *
        (Y / (2 * (X ^ 2 + Y ^ 2) ^ 2)), by positivity, ?_⟩
    rw [hfun]
    have h2 := ((((hS.pow 2).sub (hasDerivAt_const X (PantsBridges.bridgeSigma Y ^ 2))).add_const
      (9 / 4)).div_const 3).sub_const (3 / 2)
    convert h2 using 1
    · funext t
      simp only [Pi.sub_apply, Pi.pow_apply, Function.comp_apply]
    · simp only [Function.comp_apply]
      norm_num
      ring
  obtain ⟨P, hP, hR⟩ := hR
  have hsq : 0 < Real.sqrt (PantsBridges.bridgeZeroImagSq (PantsBridges.holeInvRe X Y) (PantsBridges.holeInvIm X Y)) :=
    Real.sqrt_pos.2 (PantsBridges.bridgeZeroImagSq_pos ha)
  have hf : ContDiffAt ℝ ∞ (fun t => PantsBridges.holeInvRe t Y) X := by
    unfold PantsBridges.holeInvRe
    fun_prop (disch := positivity)
  have hg : ContDiffAt ℝ ∞ (fun t => PantsBridges.holeInvIm t Y) X := by
    unfold PantsBridges.holeInvIm
    fun_prop (disch := positivity)
  have hgd : DifferentiableAt ℝ
      (fun t => Real.sqrt (PantsBridges.bridgeZeroImagSq (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y))) X :=
    (contDiffAt_sqrtQ0_comp hf hg ha).differentiableAt (by simp)
  have hI : HasDerivAt (fun t => PantsBridges.bridgeIm0 (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y))
      ((X ^ 2 - Y ^ 2) / (4 * (X ^ 2 + Y ^ 2) ^ 2) *
          Real.sqrt (PantsBridges.bridgeZeroImagSq (PantsBridges.holeInvRe X Y) (PantsBridges.holeInvIm X Y)) +
        PantsBridges.holeInvRe X Y * deriv (fun t => Real.sqrt (PantsBridges.bridgeZeroImagSq (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y))) X)
      X :=
    (hasDerivAt_holeInvRe hY).mul hgd.hasDerivAt
  have hR0 : PantsBridges.bridgeRe0 (PantsBridges.holeInvRe X Y) (PantsBridges.holeInvIm X Y) - 3 / 2 ≠ 0 := (sub_pos.2 h).ne'
  refine ⟨_, ?_, DifferentialGeometry.Analysis.hasDerivAt_arctan_div hR hI hR0⟩
  rcases eq_or_ne X 0 with hX | hX
  · subst hX
    have h0 : PantsBridges.holeInvRe 0 Y = 0 := by simp [PantsBridges.holeInvRe]
    have hd : ∀ d : ℝ, PantsBridges.holeInvRe 0 Y * d = 0 := fun d => by rw [h0, zero_mul]
    have hI0 : PantsBridges.bridgeIm0 (PantsBridges.holeInvRe 0 Y) (PantsBridges.holeInvIm 0 Y) = 0 := hd _
    have hRpos : 0 < PantsBridges.bridgeRe0 (PantsBridges.holeInvRe 0 Y) (PantsBridges.holeInvIm 0 Y) - 3 / 2 := sub_pos.2 h
    have hc : ((0 : ℝ) ^ 2 - Y ^ 2) / (4 * (0 ^ 2 + Y ^ 2) ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    apply div_neg_of_neg_of_pos
    · simp only [hI0, hd, zero_mul, add_zero, sub_zero]
      exact mul_neg_of_pos_of_neg hRpos (mul_neg_of_neg_of_pos hc hsq)
    · simp only [hI0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      positivity
  · have hK : ∀ s, (fun t => PantsBridges.bridgeRe0 (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y) - 3 / 2) s ^ 2 +
        (fun t => PantsBridges.bridgeIm0 (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y)) s ^ 2 = PantsBridges.bridgeSigma Y ^ 2 := by
      intro s
      have := PantsBridges.bridgeRe0_sub_sq_add_bridgeIm0_sq (x := PantsBridges.holeInvRe s Y) (PantsBridges.holeInvIm_pos (X := s) hY)
      rwa [PantsBridges.heightOne_holeInv hY] at this
    have hI0 : (fun t => PantsBridges.bridgeIm0 (PantsBridges.holeInvRe t Y) (PantsBridges.holeInvIm t Y)) X ≠ 0 := by
      refine mul_ne_zero ?_ hsq.ne'
      have : 0 < 4 * (X ^ 2 + Y ^ 2) := by positivity
      exact div_ne_zero (neg_ne_zero.2 hX) this.ne'
    rw [DifferentialGeometry.Analysis.arctan_div_deriv_eq hR hI hK hI0]
    simp only [PantsBridges.bridgeIm0, neg_neg]
    exact div_neg_aux (c := 4 * (X ^ 2 + Y ^ 2)) hX hP hsq (by positivity)

theorem bridgeZero_sub_eq_polar {z : ℂ} (hz : 0 < z.im) (h : 3 / 2 < PantsBridges.bridgeRe0 z.re z.im) :
    PantsBridges.bridgeZero z - 3 / 2 = (PantsBridges.bridgeSigma (PantsBridges.heightOne z.re z.im) : ℂ) *
      Complex.exp (Complex.I * (PantsBridges.angleZeroHole z.re z.im : ℂ)) := by
  have he : PantsBridges.bridgeZero z - 3 / 2 = ⟨PantsBridges.bridgeRe0 z.re z.im - 3 / 2, PantsBridges.bridgeIm0 z.re z.im⟩ := by
    apply Complex.ext <;> simp [PantsBridges.bridgeZero_re, PantsBridges.bridgeZero_im]
  rw [he]
  exact DifferentialGeometry.Analysis.eq_polar_of_re_pos (by linarith [PantsBridges.half_lt_bridgeSigma (PantsBridges.heightOne z.re z.im)])
    (by linarith) (PantsBridges.bridgeRe0_sub_sq_add_bridgeIm0_sq hz)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.PantsBridgeZero

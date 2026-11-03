module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology

namespace GradientLikeStrip
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]
variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem isWhitneyCollar_of_local (D : GradientLikeStrip I f a b crit) {p q : M} (hp : p ∈ crit)
    (hq : q ∈ crit) {ε c : ℝ} {x₁ x₂ : M} {N : Set (Fin 2 → ℝ)} {ψ : (Fin 2 → ℝ) → M}
    (hN : IsOpen N) (hinj : InjOn ψ N) (hx₁ : ψ ![-1, 0] = x₁) (hx₂ : ψ ![1, 0] = x₂)
    (hloc : ∀ y ∈ N, ∃ N' : Set (Fin 2 → ℝ), N' ⊆ N ∧ IsOpen N' ∧ y ∈ N' ∧
      D.IsWhitneyCollar c hp hq ε x₁ x₂ N' ψ) :
    D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ := by
  choose! N' hN'N hN'o hyN' hcol using hloc
  exact
    { isOpen_N := hN
      smooth := contMDiffOn_of_locally_contMDiffOn fun y hy =>
        ⟨N' y, hN'o y hy, hyN' y hy,
          (hcol y hy).smooth.mono (inter_subset_right)⟩
      immersion := fun y hy => (hcol y hy).immersion y (hyN' y hy)
      inj := hinj
      level := fun y hy => (hcol y hy).level y (hyN' y hy)
      memA := fun y hy => (hcol y hy).memA y (hyN' y hy)
      memB := fun y hy => (hcol y hy).memB y (hyN' y hy)
      transA := fun y hy h1 => (hcol y hy).transA y (hyN' y hy) h1
      transB := fun y hy h1 => (hcol y hy).transB y (hyN' y hy) h1
      corner₁ := hx₁
      corner₂ := hx₂ }

theorem isWhitneyCollar_of_cornerFormula (D : GradientLikeStrip I f a b crit) {p q : M}
    (hp : p ∈ crit) (hq : q ∈ crit) {ℓ : ℕ} (hkp : (D.chart p hp).k = ℓ)
    (hkq : (D.chart q hq).k = ℓ + 1) {ε c : ℝ} {x x₁ x₂ : M} {U : Set (Fin (n - 1) → ℝ)}
    {φ : (Fin (n - 1) → ℝ) → M} (hφ : D.IsCornerChart c hp hq ε ℓ x U φ)
    {a' b' : Fin (n - 1) → ℝ} (ha : a' ≠ 0) (haL : ∀ j, ℓ ≤ j → coordN a' j = 0) (hb : b' ≠ 0)
    (hbR : ∀ j, j < ℓ → coordN b' j = 0) {N : Set (Fin 2 → ℝ)} (hN : IsOpen N)
    (hN0 : ∀ y ∈ N, y ≠ 0) {α : (Fin 2 → ℝ) → ℝ} (hα : ContDiffOn ℝ ∞ α N)
    (hα0 : ∀ y ∈ N, α y = 0 ↔ y 1 = 0)
    (hαd : ∀ y ∈ N, y 1 = 0 → fderiv ℝ α y (Pi.single 1 1) ≠ 0)
    (hinj : InjOn (fun y : Fin 2 → ℝ => ![α y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)]) N)
    (himm : ∀ y ∈ N, Function.Injective (fderiv ℝ (fun y' : Fin 2 → ℝ =>
      ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y))
    (hU : ∀ y ∈ N, (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b' ∈ U)
    {ψ : (Fin 2 → ℝ) → M}
    (hψ : ∀ y ∈ N, ψ y = φ ((1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b'))
    (hx₁ : ψ ![-1, 0] = x₁) (hx₂ : ψ ![1, 0] = x₂) :
    D.IsWhitneyCollar c hp hq ε x₁ x₂ N ψ := by
  classical
  have hcoord : ∀ (s t : ℝ) (j : ℕ),
      coordN (s • a' + t • b') j = s * coordN a' j + t * coordN b' j := by
    intro s t j
    unfold coordN
    split_ifs <;> simp
  have hcoordFin : ∀ (v : Fin (n - 1) → ℝ) (i : Fin (n - 1)), coordN v i = v i := by
    intro v i
    simp [coordN, i.isLt]
  have hcoord0 : ∀ j : ℕ, coordN (0 : Fin (n - 1) → ℝ) j = 0 := by
    intro j
    simp [coordN]
  obtain ⟨ja, hja, hja0⟩ : ∃ j, j < ℓ ∧ coordN a' j ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    refine ⟨i, ?_, by rw [hcoordFin]; simpa using hi⟩
    by_contra h
    exact hi (by rw [← hcoordFin a' i]; exact haL _ (not_lt.1 h))
  obtain ⟨jb, hjb, hjb0, hjbn⟩ : ∃ j, ℓ ≤ j ∧ coordN b' j ≠ 0 ∧ j < n - 1 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    refine ⟨i, ?_, by rw [hcoordFin]; simpa using hi, i.isLt⟩
    by_contra h
    exact hi (by rw [← hcoordFin b' i]; exact hbR _ (not_le.1 h))
  have hindep : ∀ s t : ℝ, s • a' + t • b' = 0 → s = 0 ∧ t = 0 := by
    intro s t h
    have h1 := congrArg (fun v => coordN v ja) h
    have h2 := congrArg (fun v => coordN v jb) h
    simp only [hcoord, hcoord0] at h1 h2
    rw [hbR ja hja] at h1
    rw [haL jb hjb] at h2
    constructor
    · have : s * coordN a' ja = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hja0
    · have : t * coordN b' jb = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hjb0
  have hpos : ∀ y ∈ N, 0 < y 0 ^ 2 + y 1 ^ 2 := by
    intro y hy
    rcases (add_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 1))).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hN0 y hy
      have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
      funext i
      fin_cases i <;> simp [h0, h1]
  have hs : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2) := by fun_prop
  have hrs : ContDiffOn ℝ ∞ (fun y : Fin 2 → ℝ => Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) N :=
    fun y hy => (hs.contDiffAt.sqrt (hpos y hy).ne').contDiffWithinAt
  have hιs : ContDiffOn ℝ ∞
      (fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') N :=
    ((contDiffOn_const.sub hrs).smul contDiffOn_const).add (hα.smul contDiffOn_const)
  set L : (Fin 2 → ℝ) →L[ℝ] (Fin (n - 1) → ℝ) :=
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight (-a') +
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).smulRight b' with hL
  have hLinj : Function.Injective L := by
    intro z w hzw
    have h0 : (-(z 1 - w 1)) • a' + (z 0 - w 0) • b' = 0 := by
      have : L z - L w = 0 := sub_eq_zero.2 hzw
      rw [← this, hL]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply]
      module
    obtain ⟨e1, e0⟩ := hindep _ _ h0
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith
    · simp only [Fin.mk_one, Fin.isValue]; linarith
  have hιeq : (fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') =
      fun y => a' + L ![α y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)] := by
    funext y
    rw [hL]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  have hPd : ∀ y ∈ N,
      DifferentiableAt ℝ (fun y' : Fin 2 → ℝ => ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y := by
    intro y hy
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · simpa using (hα.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
    · simpa using (hrs.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hιd : ∀ y ∈ N, fderiv ℝ
      (fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') y =
      L.comp (fderiv ℝ (fun y' : Fin 2 → ℝ => ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]) y) := by
    intro y hy
    rw [hιeq]
    exact ((L.hasFDerivAt.comp y (hPd y hy).hasFDerivAt).const_add a').fderiv
  refine
    { isOpen_N := hN
      smooth := ?_
      immersion := ?_
      inj := ?_
      level := ?_
      memA := ?_
      memB := ?_
      transA := ?_
      transB := ?_
      corner₁ := hx₁
      corner₂ := hx₂ }
  · exact (hφ.smooth.comp hιs.contMDiffOn (fun y hy => hU y hy)).congr (fun y hy => hψ y hy)
  · intro y hy
    have hev : ψ =ᶠ[𝓝 y]
        (φ ∘ fun y : Fin 2 → ℝ => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' + α y • b') :=
      Filter.eventually_of_mem (hN.mem_nhds hy) (fun y' hy' => hψ y' hy')
    have hφd := (hφ.smooth.contMDiffAt (hφ.isOpen_U.mem_nhds (hU y hy))).mdifferentiableAt
      (by simp)
    have hιd' := ((hιs.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)).mdifferentiableAt
    rw [hev.mfderiv_eq, mfderiv_comp y hφd hιd', mfderiv_eq_fderiv, hιd y hy]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact (ContinuousLinearEquiv.injective _).comp ((hφ.immersion _ (hU y hy)).comp
      (hLinj.comp (himm y hy)))
  · intro y hy y' hy' h
    rw [hψ y hy, hψ y' hy'] at h
    have h2 := hφ.inj (hU y hy) (hU y' hy') h
    have h3 : (Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • a' +
        (α y - α y') • b' = 0 := by
      rw [← sub_eq_zero.2 h2]
      module
    obtain ⟨e1, e2⟩ := hindep _ _ h3
    apply hinj hy hy'
    change ![α y, Real.sqrt (y 0 ^ 2 + y 1 ^ 2)] = ![α y', Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2)]
    rw [show α y = α y' by linarith,
      show Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = Real.sqrt (y' 0 ^ 2 + y' 1 ^ 2) by linarith]
  · intro y hy
    rw [hψ y hy]
    exact hφ.level _ (hU y hy)
  · intro y hy
    rw [hψ y hy, hφ.memL _ (hU y hy), ← hα0 y hy]
    constructor
    · intro h
      have := h jb hjb
      rw [hcoord, haL jb hjb, mul_zero, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right hjb0
    · intro h j hj
      rw [hcoord, haL j hj, h]
      ring
  · intro y hy
    rw [hψ y hy, hφ.memR _ (hU y hy), ← Real.sqrt_eq_one]
    constructor
    · intro h
      have := h ja hja
      rw [hcoord, hbR ja hja, mul_zero, add_zero] at this
      have := (mul_eq_zero.1 this).resolve_right hja0
      linarith
    · intro h j hj
      rw [hcoord, hbR j hj, h]
      ring
  · intro y hy hy1
    set B : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)) :=
      WithLp.toLp 2 (fun i : Fin (n - (D.chart q hq).k) => coordN b' (ℓ + i)) with hB
    have hev : (fun y => D.leftCoord q hq ε (ψ y)) =ᶠ[𝓝 y] fun y => α y • B := by
      filter_upwards [hN.mem_nhds hy] with y' hy'
      refine PiLp.ext fun i => ?_
      rw [hψ y' hy', hφ.coordL _ (hU y' hy'), hcoord, haL _ (Nat.le_add_right _ _), hB]
      simp
    have hαdiff : DifferentiableAt ℝ α y :=
      (hα.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
    rw [hev.fderiv_eq, fderiv_smul_const hαdiff, ContinuousLinearMap.smulRight_apply]
    refine smul_ne_zero (hαd y hy hy1) ?_
    intro hB0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin (n - (D.chart q hq).k)) =>
      v.ofLp ⟨jb - ℓ, by rw [hkq]; omega⟩) hB0
    simp only [hB, PiLp.toLp_apply, PiLp.zero_apply] at this
    rw [Nat.add_sub_cancel' hjb] at this
    exact hjb0 this
  · intro y hy hy1
    set A : EuclideanSpace ℝ (Fin (D.chart p hp).k) :=
      WithLp.toLp 2 (fun i : Fin (D.chart p hp).k => coordN a' i) with hA
    have hev : (fun y => D.rightCoord p hp ε (ψ y)) =ᶠ[𝓝 y]
        fun y => (1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) • A := by
      filter_upwards [hN.mem_nhds hy] with y' hy'
      refine PiLp.ext fun i => ?_
      rw [hψ y' hy', hφ.coordR _ (hU y' hy'), hcoord, hbR _ (hkp ▸ i.isLt), hA]
      simp
    have hsD : HasFDerivAt (fun y : Fin 2 → ℝ => y 0 ^ 2 + y 1 ^ 2)
        ((2 * y 0) • ContinuousLinearMap.proj 0 + (2 * y 1) • ContinuousLinearMap.proj 1 :
          (Fin 2 → ℝ) →L[ℝ] ℝ) y := by
      have := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) y).pow 2).add
        ((hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) y).pow 2)
      convert this using 1
      ext v
      simp
    have h1D := (hsD.sqrt (by rw [hy1]; norm_num)).const_sub 1
    have h1d : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => 1 - Real.sqrt (y 0 ^ 2 + y 1 ^ 2)) y :=
      h1D.differentiableAt
    rw [hev.fderiv_eq, fderiv_smul_const h1d, ContinuousLinearMap.smulRight_apply, h1D.fderiv]
    refine smul_ne_zero ?_ ?_
    · simp only [neg_apply, smul_apply,
        add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hy1,
        Real.sqrt_one]
      nlinarith [hy1]
    · intro hA0
      have := congrArg (fun v : EuclideanSpace ℝ (Fin (D.chart p hp).k) =>
        v.ofLp ⟨ja, by rw [hkp]; exact hja⟩) hA0
      simp only [hA, PiLp.toLp_apply, PiLp.zero_apply] at this
      exact hja0 this

end GradientLikeStrip

end DifferentialGeometry.Topology
end

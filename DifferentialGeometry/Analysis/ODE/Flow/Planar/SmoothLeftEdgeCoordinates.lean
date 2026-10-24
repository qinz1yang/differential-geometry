import DifferentialGeometry.Analysis.ODE.Flow.Planar.LeftEdgeCoordinates
import DifferentialGeometry.Analysis.ODE.Flow.Planar.TransverseHittingTime
import DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantHalfSpaceExit

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_leftEdge_coordinates
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2)) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1) :
    ∃ R : P × ℂ → ℝ × ℝ,
      ContDiffOn ℝ ∞ R (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ∀ p ∈ S, ∀ z : ℂ, z.re ∈ Icc 0 1 → z.im ∈ Icc 0 1 →
        (R (p, z)).1 ∈ Icc 0 1 ∧ 0 ≤ (R (p, z)).2 ∧
        φ p (R (p, z)).2 ((R (p, z)).1 • Complex.I) = z ∧
        ∀ y t, φ p t (y • Complex.I) = z → (y, t) = R (p, z) := by
  let Q : Set (P × ℂ) := S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)
  have hvs (p : P) : ContDiff ℝ ∞ (fun z : ℂ => v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  let v' : (P × ℂ) × ℂ → ℂ := fun q => -v (q.1.1, q.2)
  let γ' : (P × ℂ) × ℝ → ℂ := fun q => φ q.1.1 (1 - q.2) q.1.2
  have hv' : ContDiff ℝ ∞ v' := by
    dsimp only [v']
    exact hv.neg.comp ((contDiff_fst.fst).prodMk contDiff_snd)
  have hγ' : ContDiff ℝ ∞ γ' := by
    have hmap : ContDiff ℝ ∞
        (fun q : (P × ℂ) × ℝ => (q.1.1, 1 - q.2, q.1.2)) :=
      (contDiff_fst.fst).prodMk ((contDiff_const.sub contDiff_snd).prodMk contDiff_fst.snd)
    simpa only [γ', Function.comp_def] using hφ.comp hmap
  have hfixed' : ∀ q ∈ Q, ∀ x : ℂ, 0 ≤ (-Complex.reCLM) x → v' (q, x) = -1 := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩ x hx
    have hx' : 0 ≤ -x.re := by simpa using hx
    have hxre : x.re ≤ 0 := by linarith
    dsimp only [v']
    rw [hfixed p hp x (Or.inl hxre)]
  have hderiv' : ∀ q ∈ Q, ∀ s : ℝ,
      HasDerivAt (fun s => γ' (q, s)) (v' (q, γ' (q, s))) s := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩ s
    have htime : HasDerivAt (fun s : ℝ => 1 - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hcomp := (hderiv p hp z (1 - s)).scomp s htime
    simpa only [γ', v', Function.comp_def, neg_one_smul] using hcomp
  have hzero' : ∀ q ∈ Q, (-Complex.reCLM) (γ' (q, 0)) < 0 := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    have hzre : 0 ≤ z.re := hz.1.1
    have hfixed_inc : ∀ x : ℂ, x.re ≤ 0 → v (p, x) = 1 :=
      fun x hx => hfixed p hp x (Or.inl hx)
    have hge : 0 ≤ (φ p 1 z).re := by
      have h := le_of_integralCurve_constant_incoming_halfSpace (hvs p) Complex.reCLM (1 : ℂ)
        (b := 0) (by simp) hfixed_inc (hderiv p hp z) (by simpa using hzre)
        (t := 1) zero_le_one
      simpa only [Complex.reCLM_apply, Complex.one_re] using h
    have hpos : 0 < (φ p 1 z).re := by
      by_contra hnot
      have hle : (φ p 1 z).re ≤ 0 := le_of_not_gt hnot
      have hxre : (φ p 1 z).re = 0 := le_antisymm hle hge
      let x : ℂ := φ p 1 z
      have hbackderiv : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => φ p (-s) x) (-(v (p, φ p (-t) x))) t := by
        intro t
        have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := by
          simpa using hasDerivAt_neg t
        have hcomp := (hderiv p hp x (-t)).scomp t hneg
        simpa only [Function.comp_def, neg_one_smul] using hcomp
      have hfixed_rev : ∀ y : ℂ, 0 ≤ (-Complex.reCLM) y → (-v (p, y)) = -1 := by
        intro y hy
        have hy' : 0 ≤ -y.re := by simpa using hy
        have hyre : y.re ≤ 0 := by linarith
        rw [hfixed p hp y (Or.inl hyre)]
      have htrans := integralCurve_eq_translation_in_constant_halfSpace
        (E := ℂ) ((hvs p).neg) (-Complex.reCLM) (-1 : ℂ) (b := 0)
        (by simp) hfixed_rev hbackderiv (t := 0)
        (by
          have hx0 : φ p (-0) x = x := by simp
          rw [hx0]
          change (0 : ℝ) ≤ -x.re
          rw [hxre]
          norm_num)
        (s := 1) zero_le_one
      have hback : φ p (-1) x = x - 1 := by
        rw [sub_eq_add_neg]
        simpa only [zero_add, neg_zero, one_smul, (φ p).map_zero_apply] using htrans
      have hgroup : φ p (-1) x = z := by
        change φ p (-1) (φ p 1 z) = z
        rw [← (φ p).map_add, neg_add_cancel, (φ p).map_zero_apply]
      have hz_eq : z = x - 1 := by
        rw [hgroup] at hback
        exact hback
      have hzneg : z.re = -1 := by
        rw [hz_eq]
        simp [x, hxre]
      linarith
    dsimp only [γ']
    norm_num
    linarith
  have hcross' : ∀ q ∈ Q, ∃ s : ℝ, (-Complex.reCLM) (γ' (q, s)) = 0 := by
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    obtain ⟨y, hy, t, ht, he, huniq⟩ :=
      exists_leftEdge_flow_coordinates (φ p) (hvs p) (hnz p hp) (hderiv p hp)
        (hfixed p hp) hz.1 hz.2
    refine ⟨1 + t, ?_⟩
    have hback : φ p (-t) z = y • Complex.I := by
      calc
        φ p (-t) z = φ p (-t) (φ p t (y • Complex.I)) := by rw [he]
        _ = y • Complex.I := by
          rw [← (φ p).map_add, neg_add_cancel, (φ p).map_zero_apply]
    dsimp only [γ']
    rw [show 1 - (1 + t) = -t by ring, hback]
    simp [Complex.reCLM_apply, Complex.real_smul]
  obtain ⟨τ, hτ, hτpos, hτroot, hτuniq, hτtrail⟩ :=
    exists_smooth_exitTime_of_constant_halfSpace (P := P × ℂ) (E := ℂ)
      (v := v') (γ := γ') (S := Q) hv' hγ' (-Complex.reCLM) (-1 : ℂ)
      (b := 0) (by simp) hfixed' hderiv' hzero' hcross'
  let R : P × ℂ → ℝ × ℝ := fun q => ((γ' (q, τ q)).im, τ q - 1)
  have hγτ : ContDiffOn ℝ ∞ (fun q : P × ℂ => γ' (q, τ q)) Q := by
    have hpair : ContDiffOn ℝ ∞ (fun q : P × ℂ => (q, τ q)) Q :=
      contDiffOn_id.prodMk hτ
    simpa only [Function.comp_def] using hγ'.comp_contDiffOn hpair
  have hR : ContDiffOn ℝ ∞ R Q := by
    dsimp only [R]
    exact (Complex.imCLM.contDiff.comp_contDiffOn hγτ).prodMk
      (hτ.sub contDiffOn_const)
  refine ⟨R, hR, fun p hp z hzre hzim => ?_⟩
  have hq : (p, z) ∈ Q := ⟨hp, hzre, hzim⟩
  obtain ⟨y, hy, t, ht, he, huniq⟩ :=
    exists_leftEdge_flow_coordinates (φ p) (hvs p) (hnz p hp) (hderiv p hp)
      (hfixed p hp) hzre hzim
  have hback : φ p (-t) z = y • Complex.I := by
    calc
      φ p (-t) z = φ p (-t) (φ p t (y • Complex.I)) := by rw [he]
      _ = y • Complex.I := by
        rw [← (φ p).map_add, neg_add_cancel, (φ p).map_zero_apply]
  have hroot : (-Complex.reCLM) (γ' ((p, z), 1 + t)) = 0 := by
    dsimp only [γ']
    rw [show 1 - (1 + t) = -t by ring, hback]
    simp [Complex.reCLM_apply, Complex.real_smul]
  have hτeq : τ (p, z) = 1 + t := (hτuniq (p, z) hq (1 + t) hroot).symm
  have hRq : R (p, z) = (y, t) := by
    dsimp only [R]
    rw [hτeq]
    dsimp only [γ']
    rw [show 1 - (1 + t) = -t by ring, hback]
    simp [Complex.real_smul]
  rw [hRq]
  exact ⟨hy, ht, he, fun y' t' he' => Prod.ext (huniq y' t' he').1 (huniq y' t' he').2⟩

end DifferentialGeometry.Analysis

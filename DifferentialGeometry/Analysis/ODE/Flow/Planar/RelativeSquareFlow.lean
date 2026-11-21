module

public import DifferentialGeometry.Analysis.Calculus.Interpolation.IntervalReparametrization
public import DifferentialGeometry.Analysis.Calculus.Interpolation.RelativeIntervalDiffeomorph
public import DifferentialGeometry.Analysis.Calculus.Interpolation.VerticalInterpolation
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantSegmentFlow
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.LeftEdgeCoordinates
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.SmoothLeftEdgeCoordinates

@[expose] public section

noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem mem_square_iff_time_mem_Icc
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {y T : ℝ} (hy : y ∈ Icc 0 1) (hT : (φ T (y • Complex.I)).re = 1) (t : ℝ) :
    φ t (y • Complex.I) ∈ Complex.reProdIm (Icc 0 1) (Icc 0 1) ↔ t ∈ Icc 0 T := by
  let γ : ℝ → ℂ := fun t ↦ φ t (y • Complex.I)
  have hγ (t : ℝ) : HasDerivAt γ (v (γ t)) t := hderiv (y • Complex.I) t
  have hright (z : ℂ) (hz : 1 ≤ z.re) : v z = 1 := hfixed z (Or.inr (Or.inl hz))
  have hrealray {s r : ℝ} (hs : 1 ≤ (γ s).re) (hr : 0 ≤ r) :
      (γ (s + r)).re = (γ s).re + r := by
    have he := integralCurve_eq_translation_in_constant_halfSpace hv Complex.reCLM (1 : ℂ)
      (by simp) hright hγ hs hr
    simpa [Complex.real_smul] using congrArg Complex.re he
  constructor
  · intro hz
    obtain ⟨u, _, s, hs, _, huniq⟩ := exists_leftEdge_flow_coordinates φ hv hnz hderiv hfixed
      hz.1 hz.2
    have hts : t = s := (huniq y t rfl).2
    refine ⟨hts ▸ hs, ?_⟩
    by_contra ht
    have he := hrealray hT.ge (sub_nonneg.mpr (lt_of_not_ge ht).le)
    rw [add_sub_cancel] at he
    have hzre : (γ t).re ≤ 1 := hz.1.2
    linarith [hzre]
  · intro ht
    have hleft : 0 ≤ (γ t).re :=
      le_of_integralCurve_constant_incoming_halfSpace hv Complex.reCLM (1 : ℂ)
        (by simp) (fun z hz ↦ hfixed z (Or.inl hz)) hγ
        (by simp [γ, Complex.real_smul]) ht.1
    have hupper : (γ t).re ≤ 1 := by
      by_contra hu
      have he := hrealray (lt_of_not_ge hu).le (sub_nonneg.mpr ht.2)
      rw [add_sub_cancel] at he
      linarith [ht.2]
    have hlo := le_iff_of_integralCurve_constant_hyperplane (hv.of_le (by simp))
      (-Complex.imCLM) 1 (by simp) (b := 0)
      (fun z hz ↦ hfixed z (Or.inr (Or.inr (Or.inl (by simpa using hz.ge))))) hγ t 0
    have hhi := le_iff_of_integralCurve_constant_hyperplane (hv.of_le (by simp))
      Complex.imCLM 1 (by simp) (b := 1)
      (fun z hz ↦ hfixed z (Or.inr (Or.inr (Or.inr hz.ge)))) hγ t 0
    refine ⟨⟨hleft, hupper⟩, ?_, ?_⟩
    · simpa [γ] using hlo.mpr (by simpa [γ, Complex.real_smul] using hy.1)
    · exact hhi.mpr (by simpa [γ, Complex.real_smul] using hy.2)

theorem bijOn_leftEdge_flow_strip
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {τ : ℝ → ℝ} (hexit : ∀ y ∈ Icc (0 : ℝ) 1, (φ (τ y) (y • Complex.I)).re = 1) :
    BijOn (fun p : ℝ × ℝ ↦ φ p.2 (p.1 • Complex.I))
      {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (τ p.1)}
      (Complex.reProdIm (Icc 0 1) (Icc 0 1)) := by
  refine ⟨fun p hp ↦ (mem_square_iff_time_mem_Icc φ hv hnz hderiv hfixed hp.1
      (hexit p.1 hp.1) p.2).mpr hp.2,
    (injective_leftEdge_flow_coordinates φ hv hderiv (fun z hz ↦ hfixed z (Or.inl hz))).injOn, ?_⟩
  intro z hz
  obtain ⟨y, hy, t, _, he, _⟩ := exists_leftEdge_flow_coordinates φ hv hnz hderiv hfixed hz.1 hz.2
  refine ⟨(y, t), ⟨hy, ?_⟩, he⟩
  exact (mem_square_iff_time_mem_Icc φ hv hnz hderiv hfixed hy (hexit y hy) t).mp (he.symm ▸ hz)

def leftEdgeSquareMap {P : Type*} (φ : P → _root_.Flow ℝ ℂ) (τ : P × ℝ → ℝ)
    (D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞) (q : P × ℂ) : ℂ :=
  φ q.1 (D (τ (q.1, q.2.im)) q.2.re) (q.2.im • Complex.I)

theorem exists_smooth_inverse_leftEdgeSquareMap
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2)) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1)
    {τ : P × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, (φ p (τ (p, y)) (y • Complex.I)).re = 1)
    (D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞)
    (hD : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ D q.1 q.2) (Ioi 0 ×ˢ univ))
    (hDi : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (D q.1).symm q.2) (Ioi 0 ×ˢ univ))
    (hDmap : ∀ r : ℝ, 0 < r → BijOn (D r) (Icc 0 1) (Icc 0 r)) :
    ∃ G : P × ℂ → ℂ,
      ContDiffOn ℝ ∞ (leftEdgeSquareMap φ τ D)
        (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ContDiffOn ℝ ∞ G (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ∀ p ∈ S,
        MapsTo (fun z ↦ leftEdgeSquareMap φ τ D (p, z))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        MapsTo (fun z ↦ G (p, z))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        (∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), G (p, leftEdgeSquareMap φ τ D (p, z)) = z) ∧
        ∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), leftEdgeSquareMap φ τ D (p, G (p, z)) = z := by
  let K : Set ℂ := Complex.reProdIm (Icc 0 1) (Icc 0 1)
  let Q : Set (P × ℂ) := S ×ˢ K
  let F := leftEdgeSquareMap φ τ D
  have hvs (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have htime : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ τ (q.1, q.2.im)) Q :=
    hτ.comp (contDiffOn_fst.prodMk (Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun q hq ↦ ⟨hq.1, hq.2.2⟩)
  have hchange : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ D (τ (q.1, q.2.im)) q.2.re) Q :=
    hD.comp (htime.prodMk (Complex.reCLM.contDiff.comp_contDiffOn contDiffOn_snd))
      (fun q hq ↦ ⟨hτpos q.1 hq.1 q.2.im hq.2.2, mem_univ _⟩)
  have hF : ContDiffOn ℝ ∞ F Q :=
    hφ.comp_contDiffOn (contDiffOn_fst.prodMk (hchange.prodMk
      ((Complex.imCLM.contDiff.comp_contDiffOn contDiffOn_snd).smul contDiffOn_const)))
  have hFmap (p : P) (hp : p ∈ S) : MapsTo (fun z ↦ F (p, z)) K K := by
    intro z hz
    exact (mem_square_iff_time_mem_Icc (φ p) (hvs p) (hnz p hp) (hderiv p hp)
      (hfixed p hp) hz.2 (hexit p hp z.im hz.2) _).mpr
      ((hDmap _ (hτpos p hp z.im hz.2)).mapsTo hz.1)
  obtain ⟨R, hR, hcoords⟩ := exists_smooth_leftEdge_coordinates hv φ hφ hnz hderiv hfixed
  have hlength : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ τ (q.1, (R q).1)) Q :=
    hτ.comp (contDiffOn_fst.prodMk hR.fst)
      (fun q hq ↦ ⟨hq.1, (hcoords q.1 hq.1 q.2 hq.2.1 hq.2.2).1⟩)
  have hX : ContDiffOn ℝ ∞ (fun q : P × ℂ ↦ (D (τ (q.1, (R q).1))).symm (R q).2) Q :=
    hDi.comp (hlength.prodMk hR.snd) (fun q hq ↦
      ⟨hτpos q.1 hq.1 _ (hcoords q.1 hq.1 q.2 hq.2.1 hq.2.2).1, mem_univ _⟩)
  let G : P × ℂ → ℂ := fun q ↦
    ((D (τ (q.1, (R q).1))).symm (R q).2 : ℂ) + (R q).1 • Complex.I
  have hG : ContDiffOn ℝ ∞ G Q :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hX).add (hR.fst.smul contDiffOn_const)
  have hGre (q : P × ℂ) : (G q).re = (D (τ (q.1, (R q).1))).symm (R q).2 := by
    simp [G, Complex.real_smul]
  have hGim (q : P × ℂ) : (G q).im = (R q).1 := by simp [G, Complex.real_smul]
  have hDimap (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc 0 r) :
      (D r).symm t ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨s, hs, he⟩ := (hDmap r hr).surjOn ht
    rw [← he, (D r).symm_apply_apply]
    exact hs
  refine ⟨G, hF, hG, fun p hp ↦ ⟨hFmap p hp, ?_, ?_, ?_⟩⟩
  · intro z hz
    have hc := hcoords p hp z hz.1 hz.2
    have ht : (R (p, z)).2 ∈ Icc 0 (τ (p, (R (p, z)).1)) :=
      (mem_square_iff_time_mem_Icc (φ p) (hvs p) (hnz p hp) (hderiv p hp)
        (hfixed p hp) hc.1 (hexit p hp _ hc.1) _).mp (hc.2.2.1.symm ▸ hz)
    change (G (p, z)).re ∈ Icc 0 1 ∧ (G (p, z)).im ∈ Icc 0 1
    exact ⟨by rw [hGre]; exact hDimap _ (hτpos p hp _ hc.1) ht, by rw [hGim]; exact hc.1⟩
  · intro z hz
    have hFz := hFmap p hp hz
    have hRF : R (p, F (p, z)) = (z.im, D (τ (p, z.im)) z.re) :=
      ((hcoords p hp (F (p, z)) hFz.1 hFz.2).2.2.2 _ _ rfl).symm
    change G (p, F (p, z)) = z
    dsimp only [G]
    rw [hRF]
    simp only [Diffeomorph.symm_apply_apply]
    apply Complex.ext <;> simp [Complex.real_smul]
  · intro z hz
    change φ p (D (τ (p, (G (p, z)).im)) (G (p, z)).re) ((G (p, z)).im • Complex.I) = z
    rw [hGre, hGim, Diffeomorph.apply_symm_apply]
    exact (hcoords p hp z hz.1 hz.2).2.2.1

theorem leftEdgeSquareMap_eq_on_constant_horizontal
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {y : ℝ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ 1 v)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (φ p t z)) t)
    (hfixed : ∀ z : ℂ, z.im = y → v z = 1)
    (hexit : (φ p (τ (p, y)) (y • Complex.I)).re = 1)
    (hDone : D 1 = Diffeomorph.refl 𝓘(ℝ) ℝ ∞) (x : ℝ) :
    leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) = (x : ℂ) + y • Complex.I := by
  have hline (t : ℝ) : φ p t (y • Complex.I) = y • Complex.I + t • (1 : ℂ) := by
    simpa only [_root_.Flow.map_zero, id_eq, sub_zero] using
      integralCurve_eq_translation_on_constant_hyperplane hv Complex.imCLM 1
        (by simp) hfixed (hderiv (y • Complex.I))
        (t := 0) (by simp [Complex.real_smul]) t
  have ht : τ (p, y) = 1 := by
    rw [hline] at hexit
    simpa [Complex.real_smul] using hexit
  simp only [leftEdgeSquareMap, Complex.add_re, Complex.ofReal_re, Complex.smul_re,
    Complex.I_re, smul_eq_mul, mul_zero, add_zero, Complex.add_im, Complex.ofReal_im,
    Complex.smul_im, Complex.I_im, mul_one, zero_add, ht, hDone]
  change φ p x (y • Complex.I) = (x : ℂ) + y • Complex.I
  simpa only [Complex.real_smul, mul_one, add_comm] using hline x

theorem leftEdgeSquareMap_re_eq_one_iff
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {z : ℂ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ w t, HasDerivAt (fun s ↦ φ p s w) (v (φ p t w)) t)
    (hfixed : ∀ w : ℂ, 1 ≤ w.re → v w = 1)
    (hexit : (φ p (τ (p, z.im)) (z.im • Complex.I)).re = 1)
    (hDend : D (τ (p, z.im)) 1 = τ (p, z.im)) :
    (leftEdgeSquareMap φ τ D (p, z)).re = 1 ↔ z.re = 1 := by
  constructor
  · intro h
    have ht := eq_of_integralCurve_constant_halfSpace_crossings hv Complex.reCLM 1
      (by simp) hfixed (hderiv (z.im • Complex.I)) h hexit
    exact (D (τ (p, z.im))).injective (ht.trans hDend.symm)
  · intro hz
    simpa only [leftEdgeSquareMap, hz, hDend] using hexit

def rightEdgeExitMap {P : Type*} (φ : P → _root_.Flow ℝ ℂ) (τ : P × ℝ → ℝ)
    (q : P × ℝ) : ℝ := (φ q.1 (τ q) (q.2 • Complex.I)).im

theorem exists_smooth_inverse_rightEdgeExitMap
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2)) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1)
    {τ : P × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, (φ p (τ (p, y)) (y • Complex.I)).re = 1) :
    ∃ g : P × ℝ → ℝ,
      ContDiffOn ℝ ∞ (rightEdgeExitMap φ τ) (S ×ˢ Icc 0 1) ∧
      ContDiffOn ℝ ∞ g (S ×ˢ Icc 0 1) ∧
      ∀ p ∈ S,
        MapsTo (fun y ↦ rightEdgeExitMap φ τ (p, y)) (Icc 0 1) (Icc 0 1) ∧
        MapsTo (fun y ↦ g (p, y)) (Icc 0 1) (Icc 0 1) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, g (p, rightEdgeExitMap φ τ (p, y)) = y) ∧
        (∀ y ∈ Icc (0 : ℝ) 1, rightEdgeExitMap φ τ (p, g (p, y)) = y) ∧
        ∀ y ∈ Icc (0 : ℝ) 1, (∀ z : ℂ, z.im = y → v (p, z) = 1) →
          rightEdgeExitMap φ τ (p, y) = y ∧ g (p, y) = y := by
  obtain ⟨D, hD, hDi, hDone, hDprop⟩ := exists_smooth_interval_reparametrization_diffeomorph
  have hDend (r : ℝ) (hr : 0 < r) : D r 1 = r := by
    obtain ⟨ε, hε, _, _, _, he⟩ := (hDprop r hr).2.2
    simpa only [add_sub_cancel_left] using he 1 (by linarith)
  obtain ⟨G, hF, hG, hinv⟩ := exists_smooth_inverse_leftEdgeSquareMap hv φ hφ hnz hderiv
    hfixed hτ hτpos hexit D hD hDi (fun r hr ↦ (hDprop r hr).2.1)
  let F := leftEdgeSquareMap φ τ D
  let e : ℝ → ℂ := fun y ↦ 1 + y • Complex.I
  have he (y : ℝ) : (e y).re = 1 ∧ (e y).im = y := by simp [e, Complex.real_smul]
  have hemap {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
      e y ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1) := by
    change (e y).re ∈ Icc 0 1 ∧ (e y).im ∈ Icc 0 1
    rw [(he y).1, (he y).2]
    exact ⟨⟨zero_le_one, le_rfl⟩, hy⟩
  have hreconstruct {z : ℂ} (hz : z.re = 1) : e z.im = z := by
    apply Complex.ext
    · exact (he z.im).1.trans hz.symm
    · exact (he z.im).2
  have hFe (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      F (p, e y) = φ p (τ (p, y)) (y • Complex.I) := by
    dsimp only [F, leftEdgeSquareMap]
    rw [(he y).1, (he y).2, hDend _ (hτpos p hp y hy)]
  have hFem (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      F (p, e y) = e (rightEdgeExitMap φ τ (p, y)) := by
    rw [hFe p hp y hy]
    exact (hreconstruct (hexit p hp y hy)).symm
  have hvp (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  have hGere (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      (G (p, e y)).re = 1 := by
    have hGy := (hinv p hp).2.1 (hemap hy)
    apply (leftEdgeSquareMap_re_eq_one_iff (hvp p) (hderiv p hp)
      (fun z hz ↦ hfixed p hp z (Or.inr (Or.inl hz)))
      (hexit p hp _ hGy.2) (hDend _ (hτpos p hp _ hGy.2))).mp
    rw [(hinv p hp).2.2.2 _ (hemap hy)]
    exact (he y).1
  let g : P × ℝ → ℝ := fun q ↦ (G (q.1, e q.2)).im
  have hGe (p : P) (hp : p ∈ S) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      G (p, e y) = e (g (p, y)) := (hreconstruct (hGere p hp y hy)).symm
  have hpair : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (q.1, e q.2)) (S ×ˢ Icc 0 1) :=
    contDiffOn_fst.prodMk (contDiffOn_const.add (contDiffOn_snd.smul contDiffOn_const))
  have hpairmap : MapsTo (fun q : P × ℝ ↦ (q.1, e q.2))
      (S ×ˢ Icc 0 1) (S ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) :=
    fun q hq ↦ ⟨hq.1, hemap hq.2⟩
  have hforward : ContDiffOn ℝ ∞ (rightEdgeExitMap φ τ) (S ×ˢ Icc 0 1) := by
    apply (Complex.imCLM.contDiff.comp_contDiffOn (hF.comp hpair hpairmap)).congr
    intro q hq
    exact congrArg Complex.im (hFe q.1 hq.1 q.2 hq.2).symm
  have hg : ContDiffOn ℝ ∞ g (S ×ˢ Icc 0 1) :=
    Complex.imCLM.contDiff.comp_contDiffOn (hG.comp hpair hpairmap)
  refine ⟨g, hforward, hg, fun p hp ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    have hm := ((hinv p hp).1 (hemap hy)).2
    change (F (p, e y)).im ∈ Icc 0 1 at hm
    rw [hFe p hp y hy] at hm
    exact hm
  · intro y hy
    exact ((hinv p hp).2.1 (hemap hy)).2
  · intro y hy
    change (G (p, e (rightEdgeExitMap φ τ (p, y)))).im = y
    rw [← hFem p hp y hy, (hinv p hp).2.2.1 _ (hemap hy)]
    exact (he y).2
  · intro y hy
    have hgy : g (p, y) ∈ Icc (0 : ℝ) 1 := ((hinv p hp).2.1 (hemap hy)).2
    have hf := (hinv p hp).2.2.2 _ (hemap hy)
    change F (p, G (p, e y)) = e y at hf
    rw [hGe p hp y hy, hFe p hp _ hgy] at hf
    exact (congrArg Complex.im hf).trans (he y).2
  · intro y hy hline
    have hf : F (p, e y) = e y :=
      leftEdgeSquareMap_eq_on_constant_horizontal ((hvp p).of_le (by simp)) (hderiv p hp)
        hline (hexit p hp y hy) hDone 1
    have heq : rightEdgeExitMap φ τ (p, y) = y := by
      rw [hFe p hp y hy] at hf
      exact (congrArg Complex.im hf).trans (he y).2
    refine ⟨heq, ?_⟩
    have hi := (hinv p hp).2.2.1 _ (hemap hy)
    change G (p, F (p, e y)) = e y at hi
    rw [hf] at hi
    exact (congrArg Complex.im hi).trans (he y).2

theorem leftEdgeSquareMap_eq_on_left_strip
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {δ ε x y : ℝ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hδ : 0 ≤ δ)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (φ p t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ δ → v z = 1)
    (hDlower : ∀ u ≤ ε, D (τ (p, y)) u = u) (hxε : x ≤ ε) (hxδ : x ≤ δ) :
    leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) = (x : ℂ) + y • Complex.I := by
  have he := integralCurve_eq_translation_in_constant_halfSpace_of_endpoints
    hv (-Complex.reCLM) 1 (b := -δ)
    (fun z hz ↦ hfixed z (by simpa only [neg_apply, neg_le_neg_iff, Complex.reCLM_apply] using hz))
    (hderiv (y • Complex.I)) x 0
    (by simpa [Complex.real_smul] using hδ)
    (by simpa [Complex.real_smul] using hxδ)
  have hflow : φ p x (y • Complex.I) = (x : ℂ) + y • Complex.I := by
    simpa [Complex.real_smul, add_comm] using he
  simpa [leftEdgeSquareMap, Complex.real_smul, hDlower x hxε] using hflow

theorem leftEdgeSquareMap_eq_on_right_strip
    {P : Type*} {φ : P → _root_.Flow ℝ ℂ} {τ : P × ℝ → ℝ}
    {D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞} {p : P} {δ ε x y : ℝ}
    {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hδ : 0 ≤ δ)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (φ p t z)) t)
    (hfixed : ∀ z : ℂ, 1 - δ ≤ z.re → v z = 1)
    (hexit : (φ p (τ (p, y)) (y • Complex.I)).re = 1)
    (hDupper : ∀ u, 1 - ε ≤ u → D (τ (p, y)) u = u + τ (p, y) - 1)
    (hxε : 1 - ε ≤ x) (hxδ : 1 - δ ≤ x) :
    leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) =
      (x : ℂ) + rightEdgeExitMap φ τ (p, y) • Complex.I := by
  have he := integralCurve_eq_translation_in_constant_halfSpace_of_endpoints
    hv Complex.reCLM 1 (b := 1 - δ) hfixed (hderiv (y • Complex.I))
    (x + τ (p, y) - 1) (τ (p, y))
    (by change 1 - δ ≤ (φ p (τ (p, y)) (y • Complex.I)).re; rw [hexit]; linarith)
    (by simp only [map_add, map_smul, Complex.reCLM_apply, Complex.one_re, smul_eq_mul, mul_one, hexit]; linarith)
  have hflow : φ p (x + τ (p, y) - 1) (y • Complex.I) =
      (x : ℂ) + rightEdgeExitMap φ τ (p, y) • Complex.I := by
    rw [he]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one,
        hexit, Complex.ofReal_re, Complex.I_re, mul_zero, add_zero]
      ring
    · simp [rightEdgeExitMap, Complex.real_smul]
  simpa [leftEdgeSquareMap, Complex.real_smul, hDupper x hxε] using hflow

theorem exists_reparametrization_with_uniform_square_strips
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    {S : Set P} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → v (p, z) = 1)
    {τ : P × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (S ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1, (φ p (τ (p, y)) (y • Complex.I)).re = 1) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ D q.1 q.2) (Ioi 0 ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ (D q.1).symm q.2) (Ioi 0 ×ˢ univ) ∧
      D 1 = Diffeomorph.refl 𝓘(ℝ) ℝ ∞ ∧
      (∀ r : ℝ, 0 < r → BijOn (D r) (Icc 0 1) (Icc 0 r)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ε ≤ δ ∧ ∀ p ∈ S, ∀ y ∈ Icc (0 : ℝ) 1,
        (∀ x ≤ ε, leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) =
          (x : ℂ) + y • Complex.I) ∧
        (∀ x, 1 - ε ≤ x → leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) =
          (x : ℂ) + rightEdgeExitMap φ τ (p, y) • Complex.I) ∧
        ∀ x : ℝ, y ≤ δ ∨ 1 - δ ≤ y →
          leftEdgeSquareMap φ τ D (p, (x : ℂ) + y • Complex.I) = (x : ℂ) + y • Complex.I := by
  obtain ⟨D, hD, hDi, hDone, hprop, huniform⟩ := exists_smooth_interval_diffeomorphs_uniform_ends
  let K := τ '' (S ×ˢ Icc 0 1)
  have hK : IsCompact K := (hS.prod isCompact_Icc).image_of_continuousOn hτ.continuousOn
  have hKpos : K ⊆ Ioi 0 := by
    rintro _ ⟨q, hq, rfl⟩
    exact hτpos q.1 hq.1 q.2 hq.2
  obtain ⟨η, hη, hηhalf, hends⟩ := huniform K hK hKpos
  let ε := min η δ
  have hε : 0 < ε := lt_min hη hδ
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε ≤ δ := min_le_right _ _
  have hvp (p : P) : ContDiff ℝ ∞ (fun z ↦ v (p, z)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨D, hD, hDi, hDone, fun r hr ↦ (hprop r hr).2.1,
    ε, hε, hεη.trans_lt hηhalf, hεδ, fun p hp y hy ↦ ?_⟩
  have hlength : τ (p, y) ∈ K := mem_image_of_mem _ ⟨hp, hy⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hyedge ↦ ?_⟩
  · exact leftEdgeSquareMap_eq_on_left_strip (hvp p) hδ.le (hderiv p hp)
      (fun z hz ↦ hfixed p hp z (Or.inl hz)) (hends _ hlength).2.1
      (hx.trans hεη) (hx.trans hεδ)
  · exact leftEdgeSquareMap_eq_on_right_strip (hvp p) hδ.le (hderiv p hp)
      (fun z hz ↦ hfixed p hp z (Or.inr (Or.inl hz))) (hexit p hp y hy)
      (hends _ hlength).2.2 (by linarith) (by linarith)
  · apply leftEdgeSquareMap_eq_on_constant_horizontal ((hvp p).of_le (by simp))
      (hderiv p hp) _ (hexit p hp y hy) hDone x
    intro z hz
    apply hfixed p hp z
    rcases hyedge with hyedge | hyedge
    · exact Or.inr (Or.inr (Or.inl (hz ▸ hyedge)))
    · exact Or.inr (Or.inr (Or.inr (hz ▸ hyedge)))

theorem exists_boundary_fixed_square_reconstruction
    {v : ℝ × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : ℝ → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2))
    {δ : ℝ} (hδ : 0 < δ)
    (hnz : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z t,
      HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
      z.re ≤ δ ∨ 1 - δ ≤ z.re ∨ z.im ≤ δ ∨ 1 - δ ≤ z.im → v (p, z) = 1)
    {τ : ℝ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ (Icc 0 1 ×ˢ Icc 0 1))
    (hτpos : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, 0 < τ (p, y))
    (hexit : ∀ p ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (φ p (τ (p, y)) (y • Complex.I)).re = 1) :
    ∃ D : ℝ → Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞,
      D 1 = Diffeomorph.refl 𝓘(ℝ) ℝ ∞ ∧ ∃ F G : ℝ × ℂ → ℂ,
      ContDiffOn ℝ ∞ F (univ ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      ContDiffOn ℝ ∞ G (univ ×ˢ Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
      (∀ i : ℝ, i = 0 ∨ i = 1 →
        (∀ y ∈ Icc (0 : ℝ) 1, rightEdgeExitMap φ τ (i, y) = y) →
        ∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1),
          F (i, z) = leftEdgeSquareMap φ τ D (i, z)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ p : ℝ,
        MapsTo (fun z ↦ F (p, z)) (Complex.reProdIm (Icc 0 1) (Icc 0 1))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        MapsTo (fun z ↦ G (p, z)) (Complex.reProdIm (Icc 0 1) (Icc 0 1))
          (Complex.reProdIm (Icc 0 1) (Icc 0 1)) ∧
        (∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), G (p, F (p, z)) = z) ∧
        (∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1), F (p, G (p, z)) = z) ∧
        ∀ z ∈ Complex.reProdIm (Icc (0 : ℝ) 1) (Icc 0 1),
          z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im →
            F (p, z) = z ∧ G (p, z) = z := by
  let Q : Set ℂ := Complex.reProdIm (Icc 0 1) (Icc 0 1)
  have hunit (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (z : ℂ)
      (hz : z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im) : v (p, z) = 1 := by
    apply hfixed p hp z
    rcases hz with hz | hz | hz | hz
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  obtain ⟨D, hD, hDi, hDone, hDmap, η, hη, hηhalf, hηδ, hstrips⟩ :=
    exists_reparametrization_with_uniform_square_strips hv φ isCompact_Icc hδ hderiv hfixed hτ hτpos hexit
  obtain ⟨J, hA, hJ, hAJ⟩ := exists_smooth_inverse_leftEdgeSquareMap hv φ hφ hnz hderiv
    hunit hτ hτpos hexit D hD hDi hDmap
  let A := leftEdgeSquareMap φ τ D
  obtain ⟨g, hgplus, hg, hgprop⟩ := exists_smooth_inverse_rightEdgeExitMap hv φ hφ hnz hderiv
    hunit hτ hτpos hexit
  have hgfix (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1)
      (he : y ≤ δ ∨ 1 - δ ≤ y) : rightEdgeExitMap φ τ (p, y) = y ∧ g (p, y) = y := by
    apply (hgprop p hp).2.2.2.2 y hy
    intro z hz
    apply hfixed p hp z
    rcases he with he | he
    · exact Or.inr (Or.inr (Or.inl (hz ▸ he)))
    · exact Or.inr (Or.inr (Or.inr (hz ▸ he)))
  obtain ⟨E, hE, hEi, hEprop⟩ := exists_diffeomorph_extension_of_interval_family
    (a := 0) (b := 1) (ε := δ) (by norm_num) hδ hg hgplus
    (fun p hp ↦ (hgprop p hp).2.1) (fun p hp ↦ (hgprop p hp).1)
    (fun p hp ↦ (hgprop p hp).2.2.2.1) (fun p hp ↦ (hgprop p hp).2.2.1)
    (fun p hp y hy he ↦ (hgfix p hp y hy (by simpa only [zero_add] using he)).symm)
  let κ := Real.smoothTransition
  have hκ : ContDiff ℝ ∞ κ := Real.smoothTransition.contDiff
  have hκrange (p : ℝ) : κ p ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩
  let f : ℝ × ℝ → ℝ := fun q ↦ E (κ q.1) q.2
  have hf : ContDiff ℝ ∞ f := contDiffOn_univ.mp
    (hE.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q _ ↦ ⟨hκrange q.1, mem_univ _⟩))
  have hfpos (p y : ℝ) : 0 < deriv (fun y ↦ f (p, y)) y := (hEprop _ (hκrange p)).2.2.2 y
  have hfid (p y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) : f (p, y) = y := by
    rw [show f (p, y) = extendIntervalById 0 1 g (κ p, y) from (hEprop _ (hκrange p)).1 y]
    by_cases hi : y ∈ Icc (0 : ℝ) 1
    · rw [extendIntervalById, ite_eq_left hi]
      exact (hgfix _ (hκrange p) y hi (hy.imp (fun h ↦ by linarith) (fun h ↦ by linarith))).2
    · exact ite_eq_right hi
  let ε : ℝ := min η (1 / 4)
  have hε : 0 < ε := lt_min hη (by norm_num)
  have hεη : ε ≤ η := min_le_left _ _
  have hεδ : ε ≤ δ := hεη.trans hηδ
  have hεquarter : ε ≤ 1 / 4 := min_le_right _ _
  let β : ℝ → ℝ := fun x ↦ Real.smoothTransition ((x - (1 - 2 * ε)) / ε)
  have hβ : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const ε)
  have hβrange (x : ℝ) : β x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβzero (x : ℝ) (hx : x ≤ ε) : β x = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le)
  have hβone (x : ℝ) (hx : 1 - ε ≤ x) : β x = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).mpr (by linarith))
  obtain ⟨K, hK, hKi, hKprop⟩ := exists_vertical_interpolation_diffeomorphs hf hβ hβrange hfpos hfid
  have hKmap (p : ℝ) : BijOn (K p) Q Q := (hKprop p).2 0 1
  have hKimap (p : ℝ) : MapsTo (K p).symm Q Q := by
    intro z hz
    obtain ⟨w, hw, he⟩ := (hKmap p).surjOn hz
    rw [← he, Diffeomorph.symm_apply_apply]
    exact hw
  let F : ℝ × ℂ → ℂ := fun q ↦ K q.1 (A (κ q.1, q.2))
  let G : ℝ × ℂ → ℂ := fun q ↦ J (κ q.1, (K q.1).symm q.2)
  have hAflat : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ ↦ A (κ q.1, q.2)) (univ ×ˢ Q) :=
    hA.comp ((hκ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun q hq ↦ ⟨hκrange q.1, hq.2⟩)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ Q) :=
    hK.comp_contDiffOn (contDiffOn_fst.prodMk hAflat)
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ Q) :=
    hJ.comp ((hκ.comp contDiff_fst).contDiffOn.prodMk hKi.contDiffOn)
      (fun q hq ↦ ⟨hκrange q.1, hKimap q.1 hq.2⟩)
  have hFG (p : ℝ) (z : ℂ) (hz : z ∈ Q) : F (p, G (p, z)) = z := by
    change K p (leftEdgeSquareMap φ τ D (κ p, J (κ p, (K p).symm z))) = z
    rw [(hAJ _ (hκrange p)).2.2.2 _ (hKimap p hz), Diffeomorph.apply_symm_apply]
  have hGF (p : ℝ) (z : ℂ) (hz : z ∈ Q) : G (p, F (p, z)) = z := by
    change J (κ p, (K p).symm (K p (A (κ p, z)))) = z
    rw [Diffeomorph.symm_apply_apply]
    exact (hAJ _ (hκrange p)).2.2.1 z hz
  have hrepr (z : ℂ) : (z.re : ℂ) + z.im • Complex.I = z := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hKfix (p : ℝ) (z : ℂ) (he : f (p, z.im) = z.im) : K p z = z := by
    rw [(hKprop p).1, he]
    have hs : (1 - β z.re) * z.im + β z.re * z.im = z.im := by ring
    rw [hs]
    exact hrepr z
  have hboundary (p : ℝ) (z : ℂ) (hz : z ∈ Q)
      (he : z.re ≤ ε ∨ 1 - ε ≤ z.re ∨ z.im ≤ ε ∨ 1 - ε ≤ z.im) : F (p, z) = z := by
    have hstrip := hstrips (κ p) (hκrange p) z.im hz.2
    have hAy : z.im ∈ Icc (0 : ℝ) 1 := hz.2
    rcases he with he | he | he | he
    · have ha : A (κ p, z) = z := by simpa only [hrepr] using hstrip.1 z.re (he.trans hεη)
      change K p (A (κ p, z)) = z
      rw [ha, (hKprop p).1, hβzero z.re he]
      simp
    · have ha : A (κ p, z) = (z.re : ℂ) + rightEdgeExitMap φ τ (κ p, z.im) • Complex.I := by
        simpa only [hrepr] using hstrip.2.1 z.re (by linarith)
      have hyplus := (hgprop _ (hκrange p)).1 hAy
      have heinv : f (p, rightEdgeExitMap φ τ (κ p, z.im)) = z.im := by
        rw [show f (p, rightEdgeExitMap φ τ (κ p, z.im)) =
          extendIntervalById 0 1 g (κ p, rightEdgeExitMap φ τ (κ p, z.im)) from
            (hEprop _ (hκrange p)).1 _]
        rw [extendIntervalById, ite_eq_left hyplus]
        exact (hgprop _ (hκrange p)).2.2.1 z.im hAy
      change K p (A (κ p, z)) = z
      rw [ha, (hKprop p).1]
      simp [Complex.real_smul, hβone z.re he, heinv]
    · have hyedge : z.im ≤ δ ∨ 1 - δ ≤ z.im := Or.inl (he.trans hεδ)
      have ha : A (κ p, z) = z := by simpa only [hrepr] using hstrip.2.2 z.re hyedge
      change K p (A (κ p, z)) = z
      rw [ha]
      apply hKfix
      rw [show f (p, z.im) = extendIntervalById 0 1 g (κ p, z.im) from (hEprop _ (hκrange p)).1 _]
      rw [extendIntervalById, ite_eq_left hAy]
      exact (hgfix _ (hκrange p) z.im hAy hyedge).2
    · have hyedge : z.im ≤ δ ∨ 1 - δ ≤ z.im := Or.inr (by linarith)
      have ha : A (κ p, z) = z := by simpa only [hrepr] using hstrip.2.2 z.re hyedge
      change K p (A (κ p, z)) = z
      rw [ha]
      apply hKfix
      rw [show f (p, z.im) = extendIntervalById 0 1 g (κ p, z.im) from (hEprop _ (hκrange p)).1 _]
      rw [extendIntervalById, ite_eq_left hAy]
      exact (hgfix _ (hκrange p) z.im hAy hyedge).2
  refine ⟨D, hDone, F, G, hF, hG, ?_, ε, hε, by linarith, fun p ↦ ?_⟩
  · intro i hi hexitid z _
    have hκi : κ i = i := by rcases hi with rfl | rfl <;> simp [κ]
    have hfi (y : ℝ) : f (i, y) = y := by
      rw [show f (i, y) = extendIntervalById 0 1 g (κ i, y) from (hEprop _ (hκrange i)).1 y, hκi]
      by_cases hy : y ∈ Icc (0 : ℝ) 1
      · rw [extendIntervalById, ite_eq_left hy]
        have hip : i ∈ Icc (0 : ℝ) 1 := hκi ▸ hκrange i
        have he := (hgprop i hip).2.2.1 y hy
        rw [hexitid y hy] at he
        exact he
      · exact ite_eq_right hy
    change K i (A (κ i, z)) = A (i, z)
    rw [hκi]
    exact hKfix i _ (hfi _)
  · refine ⟨fun z hz ↦ (hKmap p).mapsTo ((hAJ _ (hκrange p)).1 hz),
      fun z hz ↦ (hAJ _ (hκrange p)).2.1 (hKimap p hz), hGF p, hFG p, fun z hz he ↦ ?_⟩
    have hfz := hboundary p z hz he
    exact ⟨hfz, by have hi := hGF p z hz; rw [hfz] at hi; exact hi⟩

end DifferentialGeometry.Analysis

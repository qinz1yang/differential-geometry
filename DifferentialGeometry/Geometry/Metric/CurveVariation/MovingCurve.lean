module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Geometry.Curve.Frenet

@[expose] public section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.CurveVariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem fderivWithin_strip_inl {a b : ℝ} (Φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc a b)
    (h : DifferentiableWithinAt ℝ Φ (univ ×ˢ Icc a b) p) :
    fderivWithin ℝ Φ (univ ×ˢ Icc a b) p (1, 0) = deriv (fun y => Φ (y, p.2)) p.1 := by
  have hι : HasFDerivWithinAt (fun y : ℝ => (y, p.2)) (ContinuousLinearMap.inl ℝ ℝ ℝ)
      univ p.1 :=
    (hasFDerivAt_prodMk_left p.1 p.2).hasFDerivWithinAt
  have hmap : MapsTo (fun y : ℝ => (y, p.2)) univ (univ ×ˢ Icc a b) := fun y _ => hp
  have hcomp := (h.hasFDerivWithinAt).comp p.1 hι hmap
  have hderiv : HasDerivAt (fun y : ℝ => Φ (y, p.2))
      ((fderivWithin ℝ Φ (univ ×ˢ Icc a b) p ∘SL ContinuousLinearMap.inl ℝ ℝ ℝ) 1) p.1 :=
    (hcomp.hasFDerivAt univ_mem).hasDerivAt
  rw [hderiv.deriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]

omit [FiniteDimensional ℝ E] in
private theorem fderivWithin_strip_inr {a b : ℝ} (Φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ univ ×ˢ Icc a b) (hab : a < b)
    (h : DifferentiableWithinAt ℝ Φ (univ ×ˢ Icc a b) p) :
    fderivWithin ℝ Φ (univ ×ˢ Icc a b) p (0, 1) =
      derivWithin (fun r => Φ (p.1, r)) (Icc a b) p.2 := by
  have hι : HasFDerivWithinAt (fun r : ℝ => (p.1, r)) (ContinuousLinearMap.inr ℝ ℝ ℝ)
      (Icc a b) p.2 :=
    (hasFDerivAt_prodMk_right p.1 p.2).hasFDerivWithinAt
  have hmap : MapsTo (fun r : ℝ => (p.1, r)) (Icc a b) (univ ×ˢ Icc a b) :=
    fun r hr => ⟨trivial, hr⟩
  have hcomp := (h.hasFDerivWithinAt).comp p.2 hι hmap
  have hderiv : HasDerivWithinAt (fun r : ℝ => Φ (p.1, r))
      ((fderivWithin ℝ Φ (univ ×ˢ Icc a b) p ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ) 1)
      (Icc a b) p.2 :=
    hcomp.hasDerivWithinAt
  have huniq : UniqueDiffWithinAt ℝ (Icc a b) p.2 := (uniqueDiffOn_Icc hab) p.2 hp.2
  rw [hderiv.derivWithin huniq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

omit [FiniteDimensional ℝ E] in
private theorem derivWithin_deriv_eq_deriv_derivWithin {a b : ℝ} (F : ℝ × ℝ → ℝ) (hab : a < b)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Icc a b)) {x t : ℝ} (ht : t ∈ Icc a b) :
    derivWithin (fun r => deriv (fun y => F (y, r)) x) (Icc a b) t =
      deriv (fun y => derivWithin (fun r => F (y, r)) (Icc a b) t) x := by
  have hSunique : UniqueDiffOn ℝ (univ ×ˢ Icc a b) :=
    UniqueDiffOn.prod (𝕜 := ℝ) (s := (univ : Set ℝ)) (t := Icc a b)
    uniqueDiffOn_univ (uniqueDiffOn_Icc hab)
  have hmem : (x, t) ∈ univ ×ˢ Icc a b := ⟨mem_univ x, ht⟩
  have hclos : (x, t) ∈ closure (interior (univ ×ˢ Icc a b)) := by
    rw [interior_prod_eq, interior_univ, interior_Icc, closure_prod_eq, closure_univ,
      closure_Ioo (ne_of_lt hab)]
    exact ⟨mem_univ x, ht⟩
  have hmin : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    simp
  have hsymm := (hF (x, t) hmem).isSymmSndFDerivWithinAt hmin hSunique hclos hmem
  have htwo : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    have hone : (1 : ℕ∞ω) + 1 = (2 : ℕ∞ω) := by norm_num
    rw [hone]
    exact WithTop.coe_le_coe.mpr le_top
  have hcont1 : ContDiffWithinAt ℝ (1 : ℕ∞ω) (fderivWithin ℝ F (univ ×ˢ Icc a b))
      (univ ×ˢ Icc a b) (x, t) :=
    (hF (x, t) hmem).fderivWithin_right hSunique htwo hmem
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ F (univ ×ˢ Icc a b))
      (univ ×ˢ Icc a b) (x, t) := hcont1.differentiableWithinAt (by norm_num)
  have hd1 : DifferentiableWithinAt ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (0, 1))
      (univ ×ˢ Icc a b) (x, t) :=
    hdiff.clm_apply (differentiableWithinAt_const (0, 1))
  have hd0 : DifferentiableWithinAt ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (1, 0))
      (univ ×ˢ Icc a b) (x, t) :=
    hdiff.clm_apply (differentiableWithinAt_const (1, 0))
  have hident1 : fderivWithin ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (0, 1))
      (univ ×ˢ Icc a b) (x, t) (1, 0) =
      fderivWithin ℝ (fderivWithin ℝ F (univ ×ˢ Icc a b)) (univ ×ˢ Icc a b) (x, t)
        (1, 0) (0, 1) := by
    rw [fderivWithin_clm_apply (hSunique (x, t) hmem)
      hdiff (differentiableWithinAt_const (0, 1))]
    simp
  have hident0 : fderivWithin ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (1, 0))
      (univ ×ˢ Icc a b) (x, t) (0, 1) =
      fderivWithin ℝ (fderivWithin ℝ F (univ ×ˢ Icc a b)) (univ ×ˢ Icc a b) (x, t)
        (0, 1) (1, 0) := by
    rw [fderivWithin_clm_apply (hSunique (x, t) hmem)
      hdiff (differentiableWithinAt_const (1, 0))]
    simp
  have hA : fderivWithin ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (1, 0))
      (univ ×ˢ Icc a b) (x, t) (0, 1) =
      derivWithin (fun r => deriv (fun y => F (y, r)) x) (Icc a b) t := by
    rw [fderivWithin_strip_inr
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (1, 0)) hmem hab hd0]
    exact derivWithin_congr (fun r hr =>
      fderivWithin_strip_inl F ⟨mem_univ x, hr⟩
        ((hF (x, r) ⟨mem_univ x, hr⟩).differentiableWithinAt (by norm_num)))
      (fderivWithin_strip_inl F ⟨mem_univ x, ht⟩
        ((hF (x, t) hmem).differentiableWithinAt (by norm_num)))
  have hB : fderivWithin ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (0, 1))
      (univ ×ˢ Icc a b) (x, t) (1, 0) =
      deriv (fun y => derivWithin (fun r => F (y, r)) (Icc a b) t) x := by
    rw [fderivWithin_strip_inl
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (0, 1)) hmem hd1]
    exact Filter.EventuallyEq.deriv_eq (Filter.Eventually.of_forall fun y =>
      fderivWithin_strip_inr F ⟨mem_univ y, ht⟩ hab
        ((hF (y, t) ⟨mem_univ y, ht⟩).differentiableWithinAt (by norm_num)))
  rw [← hA, ← hB, hident0, hident1]
  exact hsymm (0, 1) (1, 0)

omit [FiniteDimensional ℝ E] in
private theorem hasDerivWithinAt_deriv_strip {a b : ℝ} (F : ℝ × ℝ → ℝ) (hab : a < b)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Icc a b)) {x t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r => deriv (fun y => F (y, r)) x)
      (deriv (fun y => derivWithin (fun r => F (y, r)) (Icc a b) t) x) (Icc a b) t := by
  have hval := derivWithin_deriv_eq_deriv_derivWithin F hab hF (x := x) ht
  have hSunique : UniqueDiffOn ℝ (univ ×ˢ Icc a b) :=
    UniqueDiffOn.prod (𝕜 := ℝ) (s := (univ : Set ℝ)) (t := Icc a b)
    uniqueDiffOn_univ (uniqueDiffOn_Icc hab)
  have hmem : (x, t) ∈ univ ×ˢ Icc a b := ⟨mem_univ x, ht⟩
  have htwo : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    have hone : (1 : ℕ∞ω) + 1 = (2 : ℕ∞ω) := by norm_num
    rw [hone]
    exact WithTop.coe_le_coe.mpr le_top
  have hcont1 : ContDiffWithinAt ℝ (1 : ℕ∞ω) (fderivWithin ℝ F (univ ×ˢ Icc a b))
      (univ ×ˢ Icc a b) (x, t) :=
    (hF (x, t) hmem).fderivWithin_right hSunique htwo hmem
  have hdiff : DifferentiableWithinAt ℝ (fderivWithin ℝ F (univ ×ˢ Icc a b))
      (univ ×ˢ Icc a b) (x, t) := hcont1.differentiableWithinAt (by norm_num)
  have hd1 : DifferentiableWithinAt ℝ
      (fun q : ℝ × ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) q (1, 0))
      (univ ×ˢ Icc a b) (x, t) :=
    hdiff.clm_apply (differentiableWithinAt_const (1, 0))
  have hinner : DifferentiableWithinAt ℝ (fun r : ℝ => (x, r)) (Icc a b) t :=
    (differentiableWithinAt_const x).prodMk differentiableWithinAt_id
  have hmap : MapsTo (fun r : ℝ => (x, r)) (Icc a b) (univ ×ˢ Icc a b) :=
    fun r hr => ⟨trivial, hr⟩
  have hline : DifferentiableWithinAt ℝ
      (fun r : ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) (x, r) (1, 0)) (Icc a b) t :=
    hd1.comp t hinner hmap
  have hon : EqOn (fun r : ℝ => fderivWithin ℝ F (univ ×ˢ Icc a b) (x, r) (1, 0))
      (fun r => deriv (fun y => F (y, r)) x) (Icc a b) :=
    fun r hr => fderivWithin_strip_inl F ⟨mem_univ x, hr⟩
      ((hF (x, r) ⟨mem_univ x, hr⟩).differentiableWithinAt (by norm_num))
  rw [← hval]
  exact (hline.congr hon.symm (hon ht).symm).hasDerivWithinAt

omit [FiniteDimensional ℝ E] in
theorem scalar_arclength_commutator_of_speed
    {c : ℝ → ℝ → M} {g : ℝ → SmoothRiemannianMetric I M} {s u : ℝ} (hsu : s < u)
    {q : ℝ → ℝ → ℝ}
    (hi : ∀ x t, t ∈ Icc s u → mfderiv 𝓘(ℝ, ℝ) I (fun y => c y t) x (1 : ℝ) ≠ 0)
    (hsp : ∀ x t, t ∈ Icc s u → HasDerivWithinAt
      (fun r => DifferentialGeometry.Geometry.Curve.speed (g r) (fun y => c y r) x)
      (-(q x t) * DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c y t) x)
      (Icc s u) t)
    {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    derivWithin (fun r => DifferentialGeometry.Geometry.Curve.ds (g r)
        (fun y => c y r) (fun y => f y r) x) (Icc s u) t -
      DifferentialGeometry.Geometry.Curve.ds (g t) (fun y => c y t)
        (fun y => derivWithin (f y) (Icc s u) t) x =
    q x t * DifferentialGeometry.Geometry.Curve.ds (g t) (fun y => c y t)
      (fun y => f y t) x := by
  change derivWithin (fun r => (DifferentialGeometry.Geometry.Curve.speed (g r)
        (fun y => c y r) x)⁻¹ * deriv (fun y => f y r) x) (Icc s u) t -
      (DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c y t) x)⁻¹ *
        deriv (fun y => derivWithin (f y) (Icc s u) t) x =
    q x t * ((DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c y t) x)⁻¹ *
      deriv (fun y => f y t) x)
  have huniq : UniqueDiffWithinAt ℝ (Icc s u) t := (uniqueDiffOn_Icc hsu) t ht
  have hvpos : 0 < DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c y t) x :=
    Real.sqrt_pos.mpr ((g t).pos (c x t) (mfderiv 𝓘(ℝ, ℝ) I (fun y => c y t) x (1 : ℝ))
      (hi x t ht))
  have hinv := (hsp x t ht).inv (ne_of_gt hvpos)
  have hgd : HasDerivWithinAt (fun r => deriv (fun y => f y r) x)
      (deriv (fun y => derivWithin (f y) (Icc s u) t) x) (Icc s u) t := by
    simpa only using
      hasDerivWithinAt_deriv_strip (x := x) (fun p : ℝ × ℝ => f p.1 p.2) hsu hf ht
  have hmul := hinv.mul hgd
  change derivWithin ((fun r => DifferentialGeometry.Geometry.Curve.speed (g r)
        (fun y => c y r) x)⁻¹ * fun r => deriv (fun y => f y r) x) (Icc s u) t -
      (DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c y t) x)⁻¹ *
        deriv (fun y => derivWithin (f y) (Icc s u) t) x =
    q x t * ((DifferentialGeometry.Geometry.Curve.speed (g t) (fun y => c y t) x)⁻¹ *
      deriv (fun y => f y t) x)
  rw [hmul.derivWithin huniq]
  simp only [Pi.inv_apply]
  field_simp [ne_of_gt hvpos]
  ring

end DifferentialGeometry.Geometry.Metric.CurveVariation

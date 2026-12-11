module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import DifferentialGeometry.Analysis.Calculus.Taylor
public import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

@[expose] public section

section

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Calculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem deriv_snd_eq_fderiv (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f) (p : E × ℝ) :
    deriv (fun t => f (p.1, t)) p.2 = fderiv ℝ f p (0, 1) := by
  have hd : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hd).deriv

omit [CompleteSpace F] in
theorem contDiffOn_hadamardFactor_param
    {S : Set E} {U : Set ℝ} (hS : IsOpen S) (hU : IsOpen U)
    (hstar : StarConvex ℝ 0 U) {f : E × ℝ → F}
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => hadamardFactor (fun t => f (p.1, t)) 0 p.2)
      (S ×ˢ U) := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) (S ×ˢ U) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen (hS.prod hU)).mp hf |>.2
  have hder : ContDiffOn ℝ ∞ (fun p : E × ℝ => deriv (fun t => f (p.1, t)) p.2)
      (S ×ˢ U) := by
    apply (hfd.clm_apply (contDiffOn_const (c := ((0 : E), (1 : ℝ))))).congr
    intro p hp
    have hd : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hdif := (hf.contDiffAt ((hS.prod hU).mem_nhds hp)).differentiableAt (by simp)
    exact (hdif.hasFDerivAt.comp_hasDerivAt p.2 hd).deriv
  have hint := DifferentialGeometry.Analysis.Integration.contDiffOn_radialIntegral_joint (⊤ : ℕ∞) 0
    hS hU hstar (f := fun p r => deriv (fun t => f (p, t)) r) hder
  simpa only [hadamardFactor, DifferentialGeometry.Analysis.Integration.radialIntegral,
    sub_zero, zero_add, smul_eq_mul, pow_zero, one_smul] using hint

omit [CompleteSpace F] in
theorem contDiff_hadamardFactor_param
    (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : E × ℝ => hadamardFactor (fun t => f (p.1, t)) a p.2) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hder : ContDiff ℝ ∞ (fun p : E × ℝ => deriv (fun t => f (p.1, t)) p.2) := by
    convert hfd.clm_apply (contDiff_const (c := ((0 : E), (1 : ℝ)))) using 1
    funext p
    exact deriv_snd_eq_fderiv f hf p
  have hshift : ContDiff ℝ ∞ (fun p : E × ℝ => deriv (fun t => f (p.1, t)) (a + p.2)) :=
    hder.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
  have hint := DifferentialGeometry.Analysis.Integration.contDiffOn_radialIntegral_joint (⊤ : ℕ∞) 0
    isOpen_univ isOpen_univ (starConvex_univ (𝕜 := ℝ) (x := (0 : ℝ)))
    (f := fun p r => deriv (fun t => f (p, t)) (a + r)) hshift.contDiffOn
  have hint' : ContDiff ℝ ∞
      (fun p : E × ℝ => DifferentialGeometry.Analysis.Integration.radialIntegral 0
        (fun r => deriv (fun t => f (p.1, t)) (a + r)) p.2) := by
    simpa only [univ_prod_univ, contDiffOn_univ] using hint
  have hfinal := hint'.comp (contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const (c := a))))
  change ContDiff ℝ ∞ (fun p : E × ℝ => DifferentialGeometry.Analysis.Integration.radialIntegral 0
    (fun r => deriv (fun t => f (p.1, t)) (a + r)) (p.2 - a)) at hfinal
  simpa only [DifferentialGeometry.Analysis.Integration.radialIntegral, hadamardFactor,
    pow_zero, one_smul, smul_eq_mul] using hfinal

theorem hadamardFactor_zero (f : ℝ → F) :
    hadamardFactor f 0 0 = deriv f 0 := by
  simp [hadamardFactor]

omit [CompleteSpace F] in
theorem contDiff_rescaled_hadamardFactor
    (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun q : E × ℝ × ℝ =>
      q.2.1 • hadamardFactor (fun t => f (q.1, t)) 0 (q.2.2 * q.2.1)) :=
  contDiff_snd.fst.smul ((contDiff_hadamardFactor_param f hf 0).comp
    (contDiff_fst.prodMk (contDiff_snd.snd.mul contDiff_snd.fst)))

theorem rescaled_hadamardFactor_eq (f : E × ℝ → F) (hf : ContDiff ℝ ∞ f)
    (p : E) (t s : ℝ) (hs : s ≠ 0) :
    t • hadamardFactor (fun r => f (p, r)) 0 (s * t) =
      s⁻¹ • (f (p, s * t) - f (p, 0)) := by
  have hsmooth : ContDiff ℝ ∞ (fun r => f (p, r)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  rw [hadamard_factorization (fun r => f (p, r)) hsmooth 0 (s * t), sub_zero,
    smul_smul, inv_mul_cancel_left₀ hs]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem rescaled_hadamardFactor_at_zero (f : E × ℝ → F) (p : E) (t : ℝ) :
    t • hadamardFactor (fun r => f (p, r)) 0 ((0 : ℝ) * t) =
      t • deriv (fun r => f (p, r)) 0 := by
  rw [zero_mul, hadamardFactor_zero]

end DifferentialGeometry.Analysis.Calculus
end
end

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Calculus.Hadamard

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def normalizedFactor (d : V → ℝ) (dilation : ℝ) (a : V) (r : ℝ) (z : V) : ℝ :=
  1 + dilation * hadamardFactor (fun t : ℝ => d (a + t • z)) 0 (dilation * r)

theorem contDiff_normalizedFactor {d : V → ℝ} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun q : ℝ × ((V × ℝ) × V) =>
      normalizedFactor d q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  let D : (V × V) × ℝ → ℝ := fun p => d (p.1.1 + p.2 • p.1.2)
  have hD : ContDiff ℝ ∞ D :=
    hd.comp (contDiff_fst.fst.add (contDiff_snd.smul contDiff_fst.snd))
  have hH := contDiff_hadamardFactor_param D hD 0
  have hP : ContDiff ℝ ∞ (fun q : ℝ × ((V × ℝ) × V) =>
      ((q.2.1.1, q.2.2), q.1 * q.2.1.2)) := by fun_prop
  exact contDiff_const.add (contDiff_fst.mul (hH.comp hP))

theorem defining_function_eq_scale_mul_normalizedFactor
    {d : V → ℝ} (hd : ContDiff ℝ ∞ d) (dilation : ℝ) (a : V) (r : ℝ) (z : V)
    (hr : r = d a) :
    d (a + (dilation * r) • z) = r * normalizedFactor d dilation a r z := by
  have hf : ContDiff ℝ ∞ (fun t : ℝ => d (a + t • z)) :=
    hd.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hh := hadamard_factorization (fun t : ℝ => d (a + t • z)) hf 0 (dilation * r)
  simp only [zero_smul, add_zero, sub_zero, smul_eq_mul] at hh
  rw [← hr] at hh
  dsimp only [normalizedFactor]
  nlinarith [hh]

theorem exists_uniform_small_scale_normalizedFactor
    {d : V → ℝ} (hd : ContDiff ℝ ∞ d) {K : Set (V × ℝ)} {Z : Set V}
    (hK : IsCompact K) (hZ : IsCompact Z) :
    ∃ η : ℝ, 0 < η ∧ ∀ dilation : ℝ, |dilation| < η → ∀ p ∈ K, ∀ z ∈ Z,
      (1 / 2 : ℝ) < normalizedFactor d dilation p.1 p.2 z ∧
        normalizedFactor d dilation p.1 p.2 z < 3 / 2 := by
  let R : ℝ × ((V × ℝ) × V) → ℝ := fun q =>
    normalizedFactor d q.1 q.2.1.1 q.2.1.2 q.2.2
  have hR : Continuous R := (contDiff_normalizedFactor hd).continuous
  have hnear : ∀ᶠ dilation : ℝ in 𝓝 0, ∀ p ∈ K ×ˢ Z,
      (1 / 2 : ℝ) < R (dilation, p) ∧ R (dilation, p) < 3 / 2 := by
    apply (hK.prod hZ).eventually_forall_of_forall_eventually
    intro p _
    have hRzero : R (0, p) = 1 := by simp [R, normalizedFactor]
    exact hR.continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      change (1 / 2 : ℝ) < R (0, p) ∧ R (0, p) < 3 / 2
      rw [hRzero]
      constructor <;> norm_num))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨η, hη, fun dilation hdilation p hp z hz => ?_⟩
  exact hball (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hdilation)
    (p, z) ⟨hp, hz⟩

end DifferentialGeometry.Analysis.Calculus.Hadamard

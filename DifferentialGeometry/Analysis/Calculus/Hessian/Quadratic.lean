module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem fderiv_clm_apply_const
    {P X Y : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c : P → X →L[ℝ] Y} {p : P}
    (hc : DifferentiableAt ℝ c p) (x : X) (a : P) :
    fderiv ℝ (fun z => c z x) p a = fderiv ℝ c p a x := by
  rw [fderiv_clm_apply hc (differentiableAt_const x)]
  simp

omit [FiniteDimensional ℝ E] in
private theorem fderiv_apply_eq_zero_of_orthogonal
    {ι : Type*} [Fintype ι]
    {eb : OrthonormalBasis ι ℝ E}
    {g : E → ℝ} {U : Set E} {i : ι}
    (hzero : ∀ z ∈ U, ∀ j, j ≠ i → fderiv ℝ g z (eb j) = 0)
    {z : E} (hz : z ∈ U) {v : E} (hv : ⟪eb i, v⟫ = 0) :
    fderiv ℝ g z v = 0 := by
  have hvcoord : eb.repr v i = 0 := by
    rw [OrthonormalBasis.repr_apply_apply]
    exact hv
  conv_lhs => rw [← eb.sum_repr v]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_smul, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    rw [hvcoord, zero_mul]
  · rw [hzero z hz j hji, mul_zero]

omit [FiniteDimensional ℝ E] in
private theorem eq_of_fderiv_eq_zero_off_coord
    {ι : Type*} [Fintype ι]
    {eb : OrthonormalBasis ι ℝ E}
    {g : E → ℝ} {U : Set E} (hU : IsOpen U) (hconv : Convex ℝ U)
    (hdiff : DifferentiableOn ℝ g U)
    {i : ι} (hzero : ∀ z ∈ U, ∀ j, j ≠ i → fderiv ℝ g z (eb j) = 0)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) (hxy : ⟪eb i, y - x⟫ = 0) :
    g x = g y := by
  have hdiffφ : DifferentiableOn ℝ
      (g ∘ fun s : ℝ => x + s • (y - x)) (Set.Icc (0 : ℝ) 1) := by
    have hLdiff : Differentiable ℝ (fun s : ℝ => x + s • (y - x)) := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
        simpa only [one_smul, id_eq] using
          ((hasDerivAt_id (𝕜 := ℝ) t).smul_const (y - x))
      exact (h1.const_add x).differentiableAt
    exact hdiff.comp hLdiff.differentiableOn (fun t ht => by
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [hcomb]
      exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring))
  have hderiv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      fderivWithin ℝ (g ∘ fun s : ℝ => x + s • (y - x))
        (Set.Icc (0 : ℝ) 1) t = 0 := by
    intro t ht
    have hmem : x + t • (y - x) ∈ U := by
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
      rw [hcomb]
      exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hgAt : DifferentiableAt ℝ g (x + t • (y - x)) :=
      hdiff.differentiableAt (hU.mem_nhds hmem)
    have hφAt : DifferentiableAt ℝ (g ∘ fun s : ℝ => x + s • (y - x)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
        simpa only [one_smul, id_eq] using
          ((hasDerivAt_id (𝕜 := ℝ) t).smul_const (y - x))
      exact hgAt.comp t (h1.const_add x).differentiableAt
    have hudi : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
      uniqueDiffOn_Icc (by norm_num) t ht
    rw [hφAt.fderivWithin hudi, ← toSpanSingleton_deriv]
    have hder : HasDerivAt (g ∘ fun s : ℝ => x + s • (y - x))
        (fderiv ℝ g (x + t • (y - x)) (y - x)) t := by
      have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) (y - x) t := by
        simpa only [one_smul, id_eq] using
          ((hasDerivAt_id (𝕜 := ℝ) t).smul_const (y - x))
      exact hgAt.hasFDerivAt.comp_hasDerivAt t (h1.const_add x)
    have hc : fderiv ℝ g (x + t • (y - x)) (y - x) = 0 :=
      fderiv_apply_eq_zero_of_orthogonal (eb := eb) hzero hmem hxy
    rw [hc] at hder
    rw [hder.deriv]
    simp
  have hconst := (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero hdiffφ hderiv0
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have h0 : (g ∘ fun s : ℝ => x + s • (y - x)) 0 = g x := by
    simp only [Function.comp_apply, zero_smul, add_zero]
  have h1 : (g ∘ fun s : ℝ => x + s • (y - x)) 1 = g y := by
    have hxy' : x + (1 : ℝ) • (y - x) = y := by module
    simp only [Function.comp_apply, hxy']
  rw [h0, h1] at hconst
  exact hconst

omit [FiniteDimensional ℝ E] in
private theorem fderiv_eq_of_eq_on_orthogonal
    {ι : Type*} [Fintype ι]
    {eb : OrthonormalBasis ι ℝ E}
    {g : E → ℝ} {c : E} {r : ℝ} {i : ι}
    (hdiff : DifferentiableOn ℝ g (Metric.ball c r))
    (hfac : ∀ x y, x ∈ Metric.ball c r → y ∈ Metric.ball c r →
      ⟪eb i, x - y⟫ = 0 → g x = g y)
    {z w : E} (hz : z ∈ Metric.ball c r) (hw : w ∈ Metric.ball c r)
    (hzw : ⟪eb i, z - w⟫ = 0) (v : E) :
    fderiv ℝ g z v = fderiv ℝ g w v := by
  have hev : (fun u => g (z + u)) =ᶠ[𝓝 (0 : E)] fun u => g (w + u) := by
    have hTz : Tendsto (fun u : E => z + u) (𝓝 0) (𝓝 z) :=
      (continuous_const.add continuous_id).tendsto' 0 z (add_zero z)
    have hTw : Tendsto (fun u : E => w + u) (𝓝 0) (𝓝 w) :=
      (continuous_const.add continuous_id).tendsto' 0 w (add_zero w)
    have hz' : ∀ᶠ u in 𝓝 (0 : E), z + u ∈ Metric.ball c r :=
      hTz.eventually (Metric.isOpen_ball.mem_nhds hz)
    have hw' : ∀ᶠ u in 𝓝 (0 : E), w + u ∈ Metric.ball c r :=
      hTw.eventually (Metric.isOpen_ball.mem_nhds hw)
    filter_upwards [hz', hw'] with u hzu hwu
    apply hfac _ _ hzu hwu
    have hsub : (z + u) - (w + u) = z - w := by abel
    rw [hsub, hzw]
  have hzf : HasFDerivAt (fun u => g (z + u)) (fderiv ℝ g z) 0 := by
    have hgz : HasFDerivAt g (fderiv ℝ g z) z :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasFDerivAt
    have hgz' : HasFDerivAt g (fderiv ℝ g z) (z + (0 : E)) := by
      rw [add_zero]
      exact hgz
    have htr : HasFDerivAt (fun u : E => z + u)
        (ContinuousLinearMap.id ℝ E) 0 := by
      simpa using (hasFDerivAt_id (0 : E)).const_add z
    have hcomp := hgz'.comp 0 htr
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have hwf : HasFDerivAt (fun u => g (w + u)) (fderiv ℝ g w) 0 := by
    have hgw : HasFDerivAt g (fderiv ℝ g w) w :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasFDerivAt
    have hgw' : HasFDerivAt g (fderiv ℝ g w) (w + (0 : E)) := by
      rw [add_zero]
      exact hgw
    have htr : HasFDerivAt (fun u : E => w + u)
        (ContinuousLinearMap.id ℝ E) 0 := by
      simpa using (hasFDerivAt_id (0 : E)).const_add w
    have hcomp := hgw'.comp 0 htr
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp
  have heq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hev
  rw [hzf.fderiv, hwf.fderiv] at heq
  exact congrFun (congrArg DFunLike.coe heq) v


omit [FiniteDimensional ℝ E] in
private theorem exists_ball_hessian_scalar_const
    {ι : Type*} [Fintype ι]
    (eb : OrthonormalBasis ι ℝ E) {i0 a0 : ι} (hne : a0 ≠ i0)
    {U : Set E} (hU : IsOpen U) {rho : E → ℝ}
    (hdiff : DifferentiableOn ℝ (fderiv ℝ rho) U)
    (hH : ∀ x ∈ U, ∃ A : ℝ, ∀ v w : E,
      fderiv ℝ (fderiv ℝ rho) x v w = A * inner ℝ v w)
    {x0 : E} (hx0 : x0 ∈ U) :
    ∃ ρ > 0, Metric.ball x0 ρ ⊆ U ∧
      ∀ y ∈ Metric.ball x0 ρ,
        (fderiv ℝ (fderiv ℝ rho) y (eb i0)) (eb i0) =
        (fderiv ℝ (fderiv ℝ rho) x0 (eb i0)) (eb i0) := by
  classical
  let g : ι → E → ℝ := fun i z => fderiv ℝ rho z (eb i)
  have hgDiff : ∀ i, DifferentiableOn ℝ (g i) U :=
    fun i => hdiff.clm_apply (differentiableOn_const (eb i))
  have hgderiv : ∀ (i j : ι) {z : E}, z ∈ U →
      fderiv ℝ (g i) z (eb j) =
        (fderiv ℝ (fderiv ℝ rho) z (eb j)) (eb i) := by
    intro i j z hz
    exact fderiv_clm_apply_const (hdiff.differentiableAt (hU.mem_nhds hz)) (eb i) (eb j)
  have hdiag : ∀ (i : ι) {z : E}, z ∈ U →
      fderiv ℝ (g i) z (eb i) = fderiv ℝ (g i0) z (eb i0) := by
    intro i z hz
    obtain ⟨A, hA⟩ := hH z hz
    rw [hgderiv i i hz, hgderiv i0 i0 hz, hA (eb i) (eb i), hA (eb i0) (eb i0)]
    simp only [real_inner_self_eq_norm_sq, eb.orthonormal.1 i,
      eb.orthonormal.1 i0, one_pow, mul_one]
  have hzero : ∀ (i : ι) {z : E}, z ∈ U → ∀ j, j ≠ i →
      fderiv ℝ (g i) z (eb j) = 0 := by
    intro i z hz j hji
    obtain ⟨A, hA⟩ := hH z hz
    rw [hgderiv i j hz, hA (eb j) (eb i), eb.orthonormal.2 hji, mul_zero]
  obtain ⟨r, hr, hballr⟩ := Metric.isOpen_iff.mp hU x0 hx0
  refine ⟨r / 2, by positivity, ?_, ?_⟩
  · intro y hy
    exact hballr (_root_.Metric.ball_subset_ball (by linarith) hy)
  · intro y hy
    let z := x0 + inner ℝ (eb i0) (y - x0) • eb i0
    have hy2 : y ∈ Metric.ball x0 r := _root_.Metric.ball_subset_ball (by linarith) hy
    have hz_dist : dist z x0 = |inner ℝ (eb i0) (y - x0)| := by
      rw [dist_eq_norm]
      have hsub : z - x0 = inner ℝ (eb i0) (y - x0) • eb i0 := by
        dsimp only [z]
        abel
      rw [hsub, norm_smul, Real.norm_eq_abs, eb.orthonormal.1 i0, mul_one]
    have hle : |inner ℝ (eb i0) (y - x0)| ≤ ‖y - x0‖ := by
      calc |inner ℝ (eb i0) (y - x0)| ≤ ‖eb i0‖ * ‖y - x0‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖y - x0‖ := by rw [eb.orthonormal.1 i0, one_mul]
    have hyd : ‖y - x0‖ < r / 2 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hzρ : z ∈ Metric.ball x0 (r / 2) := by
      rw [Metric.mem_ball, hz_dist]
      exact lt_of_le_of_lt hle hyd
    have hz2 : z ∈ Metric.ball x0 r := _root_.Metric.ball_subset_ball (by linarith) hzρ
    have hzU : z ∈ U := hballr hz2
    have hx02 : x0 ∈ Metric.ball x0 r := Metric.mem_ball_self hr
    have hzy : inner ℝ (eb i0) (y - z) = 0 := by
      have hsub : y - z = (y - x0) - inner ℝ (eb i0) (y - x0) • eb i0 := by
        dsimp only [z]
        abel
      rw [hsub, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        eb.orthonormal.1 i0, one_pow, mul_one, sub_self]
    have hfac_i : ∀ (i : ι), ∀ x y, x ∈ Metric.ball x0 r →
        y ∈ Metric.ball x0 r → inner ℝ (eb i) (x - y) = 0 → g i x = g i y := by
      intro i x y hx hy hxy
      have hxy' : inner ℝ (eb i) (y - x) = 0 := by
        rw [show y - x = -(x - y) by abel, inner_neg_right, hxy, neg_zero]
      exact eq_of_fderiv_eq_zero_off_coord (eb := eb)
        Metric.isOpen_ball (convex_ball x0 r) ((hgDiff i).mono hballr)
        (fun w hw j hji => hzero i (hballr hw) j hji) hx hy hxy'
    have h1 : fderiv ℝ (g i0) y (eb i0) = fderiv ℝ (g i0) z (eb i0) :=
      fderiv_eq_of_eq_on_orthogonal (eb := eb) (i := i0)
        ((hgDiff i0).mono hballr) (hfac_i i0) hy2 hz2 hzy (eb i0)
    have h2 : fderiv ℝ (g i0) z (eb i0) = fderiv ℝ (g a0) z (eb a0) :=
      (hdiag a0 hzU).symm
    have hzx0 : inner ℝ (eb a0) (z - x0) = 0 := by
      have hsub : z - x0 = inner ℝ (eb i0) (y - x0) • eb i0 := by
        dsimp only [z]
        abel
      rw [hsub, inner_smul_right, eb.orthonormal.2 hne, mul_zero]
    have h3 : fderiv ℝ (g a0) z (eb a0) = fderiv ℝ (g a0) x0 (eb a0) :=
      fderiv_eq_of_eq_on_orthogonal (eb := eb) (i := a0)
        ((hgDiff a0).mono hballr) (hfac_i a0) hz2 hx02 hzx0 (eb a0)
    have h4 : fderiv ℝ (g a0) x0 (eb a0) = fderiv ℝ (g i0) x0 (eb i0) :=
      hdiag a0 hx0
    rw [← hgderiv i0 i0 (hballr hy2), ← hgderiv i0 i0 hx0]
    exact h1.trans (h2.trans (h3.trans h4))


theorem exists_quadratic_of_hessian_eq_smul_inner
    [CompleteSpace E]
    {U : Set E} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {rho : E → ℝ} (hrho : ContDiffOn ℝ 2 rho U)
    (hH : ∀ x ∈ U, ∃ A : ℝ, ∀ v w : E,
      fderiv ℝ (fderiv ℝ rho) x v w = A * inner ℝ v w) :
    ∃ A : ℝ, ∃ b : E, ∃ c : ℝ, ∀ x ∈ U,
      rho x = A / 2 * ‖x‖ ^ 2 + inner ℝ b x + c := by
  classical
  have hdf : ContDiffOn ℝ 1 (fderiv ℝ rho) U :=
    hrho.fderiv_of_isOpen hU (m := 1) (by norm_num)
  have hdiff : DifferentiableOn ℝ (fderiv ℝ rho) U :=
    hdf.differentiableOn (by norm_num)
  by_cases hne : U.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    let eb := stdOrthonormalBasis ℝ E
    let i0 : Fin (Module.finrank ℝ E) :=
      ⟨0, Nat.lt_of_lt_of_le (by norm_num) hdim⟩
    let a0 : Fin (Module.finrank ℝ E) :=
      ⟨1, Nat.lt_of_lt_of_le (by norm_num) hdim⟩
    have hneia : a0 ≠ i0 := by simp only [i0, a0, ne_eq, Fin.mk.injEq]; norm_num
    let A : E → ℝ := fun x =>
      (fderiv ℝ (fderiv ℝ rho) x (eb i0)) (eb i0)
    have hAloc : ∀ x ∈ U, ∃ ρ > 0, Metric.ball x ρ ⊆ U ∧
        ∀ y ∈ Metric.ball x ρ, A y = A x := by
      intro x hx
      obtain ⟨ρ, hρ, hball, heq⟩ :=
        exists_ball_hessian_scalar_const eb hneia hU hdiff hH hx
      exact ⟨ρ, hρ, hball, fun y hy => heq y hy⟩
    have hpre : PreconnectedSpace {x // x ∈ U} :=
      (isPreconnected_iff_preconnectedSpace (s := U)).mp hconn
    have huniv : IsPreconnected (Set.univ : Set {x // x ∈ U}) :=
      hpre.isPreconnected_univ
    let AU : {x // x ∈ U} → ℝ := fun x => A (x : E)
    have hloc : IsLocallyConstant AU := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro (x : {x // x ∈ U})
      obtain ⟨ρ, hρ, -, heq⟩ := hAloc (x : E) x.2
      have hmem : ((fun y : {x // x ∈ U} => (y : E)) ⁻¹'
          Metric.ball (x : E) ρ) ∈ 𝓝 x :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
      filter_upwards [hmem] with y hy
      exact heq (y : E) hy
    have hconst_all : ∀ x y : {x // x ∈ U}, AU x = AU y :=
      fun x y => hloc.apply_eq_of_isPreconnected huniv (Set.mem_univ x) (Set.mem_univ y)
    have hAconst : ∀ x ∈ U, A x = A x0 := by
      intro x hx
      have h := hconst_all ⟨x, hx⟩ ⟨x0, hx0⟩
      simpa only [AU] using h
    let L : E →L[ℝ] ℝ := fderiv ℝ rho x0 - A x0 • innerSL ℝ x0
    let b : E := (InnerProductSpace.toDual ℝ E).symm L
    have hb : innerSL ℝ b = L := by
      ext x
      dsimp only [b]
      rw [innerSL_apply_apply]
      exact InnerProductSpace.toDual_symm_apply
    have hfderiv : ∀ x ∈ U, fderiv ℝ (fderiv ℝ rho) x =
        A x0 • innerSL ℝ := by
      intro x hx
      obtain ⟨C, hC⟩ := hH x hx
      have hCeq : C = A x := by
        have h1 := hC (eb i0) (eb i0)
        rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i0, one_pow, mul_one] at h1
        exact h1.symm
      ext v w
      rw [hC v w, hCeq, hAconst x hx]
      simp only [smul_apply, smul_eq_mul]
      rfl
    let G : E → (E →L[ℝ] ℝ) := fun x =>
      fderiv ℝ rho x - (A x0 • innerSL ℝ x + innerSL ℝ b)
    have hGdiff : DifferentiableOn ℝ G U := by
      intro x hx
      have h1 : DifferentiableAt ℝ (fderiv ℝ rho) x :=
        hdiff.differentiableAt (hU.mem_nhds hx)
      have h2 : DifferentiableAt ℝ
          (fun y : E => A x0 • innerSL ℝ y + innerSL ℝ b) x :=
        (((innerSL ℝ).differentiableAt.const_smul (A x0)).add
          (differentiableAt_const (innerSL ℝ b)))
      exact (h1.sub h2).differentiableWithinAt
    have hGderiv : U.EqOn (fderiv ℝ G) 0 := by
      intro x hx
      have h1 : DifferentiableAt ℝ (fderiv ℝ rho) x :=
        hdiff.differentiableAt (hU.mem_nhds hx)
      have h2 : DifferentiableAt ℝ
          (fun y : E => A x0 • innerSL ℝ y + innerSL ℝ b) x :=
        (((innerSL ℝ).differentiableAt.const_smul (A x0)).add
          (differentiableAt_const (innerSL ℝ b)))
      have hlin : fderiv ℝ
          (fun y : E => A x0 • innerSL ℝ y + innerSL ℝ b) x =
          A x0 • innerSL ℝ := by
        have hbase : HasFDerivAt (fun y : E => innerSL ℝ y)
            (innerSL ℝ) x := (innerSL ℝ).hasFDerivAt
        have hsmul : HasFDerivAt
            (fun y : E => (A x0 • innerSL ℝ) y) (A x0 • innerSL ℝ) x :=
          (A x0 • innerSL ℝ).hasFDerivAt
        have hadd : HasFDerivAt
            (fun y : E => (A x0 • innerSL ℝ) y + innerSL ℝ b)
            (A x0 • innerSL ℝ) x := by
          simpa only [add_zero] using hsmul.add_const (innerSL ℝ b)
        simpa only [smul_apply] using hadd.fderiv
      change fderiv ℝ (fun y : E => fderiv ℝ rho y -
        (A x0 • innerSL ℝ y + innerSL ℝ b)) x =
        (0 : E →L[ℝ] (E →L[ℝ] ℝ))
      rw [show (fun y : E => fderiv ℝ rho y -
        (A x0 • innerSL ℝ y + innerSL ℝ b)) =
        fderiv ℝ rho - (fun y : E => A x0 • innerSL ℝ y + innerSL ℝ b)
        from rfl]
      rw [fderiv_sub h1 h2, hfderiv x hx, hlin, sub_self]
    have hGzero : ∀ x ∈ U, G x = 0 := by
      intro x hx
      have hconstG := hU.is_const_of_fderiv_eq_zero hconn hGdiff hGderiv hx hx0
      have hx0G : G x0 = 0 := by
        dsimp only [G]
        rw [hb]
        dsimp only [L]
        abel
      simpa only [hx0G] using hconstG
    have hderiv_eq : ∀ x ∈ U,
        fderiv ℝ rho x = A x0 • innerSL ℝ x + innerSL ℝ b := by
      intro x hx
      have h := hGzero x hx
      dsimp only [G] at h
      exact sub_eq_zero.mp h
    let q : E → ℝ := fun x => A x0 / 2 * ‖x‖ ^ 2 + inner ℝ b x
    have hqdiff : DifferentiableOn ℝ q U := by
      intro x hx
      have h1 : DifferentiableAt ℝ (fun y : E => A x0 / 2 * ‖y‖ ^ 2) x :=
        ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
          (A x0 / 2)).differentiableAt
      have h2 : DifferentiableAt ℝ (fun y : E => inner ℝ b y) x :=
        (innerSL ℝ b).differentiableAt
      exact (h1.add h2).differentiableWithinAt
    have hRdiff : DifferentiableOn ℝ (fun x => rho x - q x) U :=
      (hrho.differentiableOn (by norm_num)).sub hqdiff
    have hRderiv : U.EqOn (fderiv ℝ (fun x => rho x - q x)) 0 := by
      intro x hx
      have hrd : DifferentiableAt ℝ rho x :=
        (hrho.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
      have hqd : DifferentiableAt ℝ q x :=
        hqdiff.differentiableAt (hU.mem_nhds hx)
      have hqderiv : fderiv ℝ q x = A x0 • innerSL ℝ x + innerSL ℝ b := by
        have hq1 : HasFDerivAt (fun y : E => A x0 / 2 * ‖y‖ ^ 2)
            (A x0 • innerSL ℝ x) x := by
          have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul
            (A x0 / 2)
          convert h using 1
          ext v
          simp only [smul_apply, smul_eq_mul]
          ring
        have hq2 : HasFDerivAt (fun y : E => inner ℝ b y) (innerSL ℝ b) x :=
          (innerSL ℝ b).hasFDerivAt
        have hsum : HasFDerivAt q
            (A x0 • innerSL ℝ x + innerSL ℝ b) x := by
          convert hq1.add hq2 using 1
        exact hsum.fderiv
      change fderiv ℝ (fun x => rho x - q x) x = (0 : E →L[ℝ] ℝ)
      rw [show (fun x => rho x - q x) = rho - q from rfl]
      rw [fderiv_sub hrd hqd, hderiv_eq x hx, hqderiv, sub_self]
    obtain ⟨c, hc⟩ := hU.exists_is_const_of_fderiv_eq_zero hconn hRdiff hRderiv
    refine ⟨A x0, b, c, fun x hx => ?_⟩
    have hxc := hc x hx
    dsimp only [q] at hxc
    linarith
  · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    refine ⟨0, 0, 0, fun x hx => ?_⟩
    simp only [hUempty, mem_empty_iff_false] at hx


omit [FiniteDimensional ℝ E] in
theorem fderiv_quadratic (A : ℝ) (b : E) (c : ℝ) (x : E) :
    fderiv ℝ (fun y : E => A / 2 * ‖y‖ ^ 2 + inner ℝ b y + c) x =
      A • innerSL ℝ x + innerSL ℝ b := by
  have h1 : HasFDerivAt (fun y : E => A / 2 * ‖y‖ ^ 2)
      (A • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (A / 2)
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have h2 : HasFDerivAt (fun y : E => inner ℝ b y) (innerSL ℝ b) x :=
    (innerSL ℝ b).hasFDerivAt
  have h3 : HasFDerivAt (fun y : E => A / 2 * ‖y‖ ^ 2 + inner ℝ b y)
      (A • innerSL ℝ x + innerSL ℝ b) x := h1.add h2
  have h4 : HasFDerivAt
      (fun y : E => A / 2 * ‖y‖ ^ 2 + inner ℝ b y + c)
      (A • innerSL ℝ x + innerSL ℝ b) x := by
    simpa only [add_zero] using h3.add_const c
  exact h4.fderiv

omit [FiniteDimensional ℝ E] in
theorem fderiv_fderiv_quadratic (A : ℝ) (b : E) (c : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ
      (fun y : E => A / 2 * ‖y‖ ^ 2 + inner ℝ b y + c)) x =
      A • innerSL ℝ := by
  have hfun : (fun y : E => fderiv ℝ
      (fun z : E => A / 2 * ‖z‖ ^ 2 + inner ℝ b z + c) y) =
      fun y : E => (A • innerSL ℝ) y + innerSL ℝ b := by
    funext y
    rw [fderiv_quadratic]
    simp only [smul_apply]
  change fderiv ℝ (fun y : E => fderiv ℝ
    (fun z : E => A / 2 * ‖z‖ ^ 2 + inner ℝ b z + c) y) x = A • innerSL ℝ
  rw [hfun]
  have hbase : HasFDerivAt (fun y : E => (A • innerSL ℝ) y)
      (A • innerSL ℝ) x := (A • innerSL ℝ).hasFDerivAt
  simpa only [add_zero] using (hbase.add_const (innerSL ℝ b)).fderiv

omit [FiniteDimensional ℝ E] in
theorem fderiv_fderiv_quadratic_apply (A : ℝ) (b : E) (c : ℝ) (x v w : E) :
    fderiv ℝ (fderiv ℝ
      (fun y : E => A / 2 * ‖y‖ ^ 2 + inner ℝ b y + c)) x v w =
      A * inner ℝ v w := by
  rw [fderiv_fderiv_quadratic]
  simp only [smul_apply, smul_eq_mul]
  rfl

end Calculus
end Analysis
end DifferentialGeometry

end

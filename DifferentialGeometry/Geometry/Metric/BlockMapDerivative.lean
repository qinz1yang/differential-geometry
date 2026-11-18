module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.Normed.Lp.ProdLp
public import DifferentialGeometry.Geometry.Metric.BlockMap
public import DifferentialGeometry.Geometry.Metric.Splitting.VerticalDerivativeBridge

@[expose] public section

set_option autoImplicit false

open Set Filter Function
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

noncomputable def blockDeriv (r z : ℝ) (v : W) (dR dζ : E →L[ℝ] ℝ) (dη : E →L[ℝ] W) :
    E →L[ℝ] WithLp 2 (W × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm : (W × ℝ) →L[ℝ] WithLp 2 (W × ℝ)).comp
    (((r * z) • dη + (r • dζ + z • dR).smulRight v).prod (r • dζ + z • dR))

theorem hasFDerivAt_block {R ζ : E → ℝ} {η : E → W} {x : E} {dR dζ : E →L[ℝ] ℝ}
    {dη : E →L[ℝ] W} (hR : HasFDerivAt R dR x) (hζ : HasFDerivAt ζ dζ x)
    (hη : HasFDerivAt η dη x) :
    HasFDerivAt (fun y => WithLp.toLp 2 ((R y * ζ y) • η y, R y * ζ y))
      (blockDeriv (R x) (ζ x) (η x) dR dζ dη) x := by
  have hm : HasFDerivAt (fun y => R y * ζ y) (R x • dζ + ζ x • dR) x := hR.mul hζ
  have hv : HasFDerivAt (fun y => (R y * ζ y) • η y)
      ((R x * ζ x) • dη + (R x • dζ + ζ x • dR).smulRight (η x)) x := hm.smul hη
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm :
    (W × ℝ) →L[ℝ] WithLp 2 (W × ℝ)).hasFDerivAt.comp x (hv.prodMk hm)

theorem norm_blockDeriv_apply_le {r z : ℝ} {v : W} {dR dζ : E →L[ℝ] ℝ} {dη : E →L[ℝ] W}
    {a b C l : ℝ} (hr : 0 ≤ r) (hz : z ∈ Icc (0 : ℝ) 1) (hv : ‖v‖ ≤ C)
    (ha : r * ‖dη‖ ≤ a) (hb : r * ‖dζ‖ ≤ b) (hl : ‖dR‖ ≤ l) (h : E) :
    ‖blockDeriv r z v dR dζ dη h‖ ≤ (a + (C + 1) * (b + l)) * ‖h‖ := by
  have hC : 0 ≤ C := (norm_nonneg v).trans hv
  have hm : |(r • dζ + z • dR) h| ≤ (b + l) * ‖h‖ := by
    have h1 : |(r • dζ + z • dR) h| ≤ r * (‖dζ‖ * ‖h‖) + z * (‖dR‖ * ‖h‖) := by
      simp only [add_apply, smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hr]
        exact mul_le_mul_of_nonneg_left (by simpa using dζ.le_opNorm h) hr
      · rw [abs_mul, abs_of_nonneg hz.1]
        exact mul_le_mul_of_nonneg_left (by simpa using dR.le_opNorm h) hz.1
    have h2 : z * (‖dR‖ * ‖h‖) ≤ l * ‖h‖ := by
      calc z * (‖dR‖ * ‖h‖) ≤ 1 * (l * ‖h‖) :=
            mul_le_mul hz.2 (mul_le_mul_of_nonneg_right hl (norm_nonneg h))
              (by positivity) zero_le_one
        _ = l * ‖h‖ := one_mul _
    have h3 : r * (‖dζ‖ * ‖h‖) ≤ b * ‖h‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hb (norm_nonneg h)
    nlinarith
  have hvec : ‖((r * z) • dη + (r • dζ + z • dR).smulRight v) h‖ ≤
      a * ‖h‖ + C * ((b + l) * ‖h‖) := by
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr hz.1)]
      calc r * z * ‖dη h‖ ≤ r * 1 * (‖dη‖ * ‖h‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hr) (dη.le_opNorm h) (norm_nonneg _)
              (by positivity)
        _ ≤ a * ‖h‖ := by
            rw [mul_one, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg h)
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul hv hm (abs_nonneg _) hC
  calc ‖blockDeriv r z v dR dζ dη h‖
      ≤ ‖((r * z) • dη + (r • dζ + z • dR).smulRight v) h‖ + |(r • dζ + z • dR) h| := by
        simpa [blockDeriv] using WithLp.norm_toLp_prod_le _ _
    _ ≤ a * ‖h‖ + C * ((b + l) * ‖h‖) + (b + l) * ‖h‖ := add_le_add hvec hm
    _ = (a + (C + 1) * (b + l)) * ‖h‖ := by ring

section Assembly

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

omit [Fintype κ] in
theorem hasFDerivAt_blockMap_apply_of_notMem_tsupport {R ζ : κ → E → ℝ} {η : ∀ i, E → V i}
    {i : κ} {y : E} (hy : y ∉ tsupport (ζ i)) :
    HasFDerivAt (fun x => blockMap R ζ η x i) (0 : E →L[ℝ] WithLp 2 (V i × ℝ)) y := by
  have hev : (fun x => blockMap R ζ η x i) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (ζ i)).isOpen_compl.mem_nhds hy] with x hx
    rw [blockMap_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_smul]
    rfl
  exact (hasFDerivAt_const 0 y).congr_of_eventuallyEq hev

theorem norm_fderiv_blockMap_le {R ζ : κ → E → ℝ} {η : ∀ i, E → V i} {U : κ → Set E}
    {ρ : E → ℝ} (iρ iE : κ) (hρE : iρ ≠ iE) (hU : ∀ i, IsOpen (U i))
    (hsupp : ∀ i, tsupport (ζ i) ⊆ U i) (hη : ∀ i, DifferentiableOn ℝ (η i) (U i))
    (hζd : ∀ i, Differentiable ℝ (ζ i)) (hζv : ∀ i y, ζ i y ∈ Icc (0 : ℝ) 1)
    (hρd : Differentiable ℝ ρ) (hρ0 : ∀ y, 0 ≤ ρ y) {Λ : ℝ} (hΛ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ Λ)
    (hRρ : R iρ = ρ) (hζρ : ζ iρ = fun _ => 1) (hηρ : η iρ = fun _ => 0) (hRE : R iE = ρ)
    (rad : κ → ℝ) (hrad : ∀ i, 0 ≤ rad i)
    (hconst : ∀ i, i ≠ iρ → i ≠ iE → R i = fun _ => rad i) {N : ℕ}
    (hcount : ∀ y, {i | i ≠ iρ ∧ i ≠ iE ∧ y ∈ tsupport (ζ i)}.ncard ≤ N)
    {a b C : κ → ℝ} {B : ℝ}
    (hblock : ∀ i, i ≠ iρ → i ≠ iE → ∀ y ∈ tsupport (ζ i), ‖η i y‖ ≤ C i ∧
      rad i * ‖fderiv ℝ (η i) y‖ ≤ a i ∧ rad i * ‖fderiv ℝ (ζ i) y‖ ≤ b i)
    (hB : ∀ i, i ≠ iρ → i ≠ iE → a i + (C i + 1) * b i ≤ B)
    {aE bE CE : ℝ} (haE : 0 ≤ aE) (hbE : 0 ≤ bE) (hCE : 0 ≤ CE)
    (hE : ∀ y ∈ tsupport (ζ iE), ‖η iE y‖ ≤ CE ∧ ρ y * ‖fderiv ℝ (η iE) y‖ ≤ aE ∧
      ρ y * ‖fderiv ℝ (ζ iE) y‖ ≤ bE) (y : E) :
    ‖fderiv ℝ (blockMap R ζ η) y‖ ≤
      Real.sqrt (Λ ^ 2 + N * B ^ 2 + (aE + (CE + 1) * (bE + Λ)) ^ 2) := by
  classical
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ y)
  set BE : ℝ := aE + (CE + 1) * (bE + Λ) with hBE
  have hBE0 : 0 ≤ BE := by positivity
  let bv : κ → ℝ := fun i => if i = iρ then Λ else if i = iE then BE else
    if y ∈ tsupport (ζ i) then B else 0
  have hD : ∀ i, ∃ D : E →L[ℝ] WithLp 2 (V i × ℝ),
      HasFDerivAt (fun x => blockMap R ζ η x i) D y ∧ ∀ h, ‖D h‖ ≤ bv i * ‖h‖ := by
    intro i
    by_cases hiρ : i = iρ
    · subst hiρ
      refine ⟨blockDeriv (ρ y) 1 0 (fderiv ℝ ρ y) 0 0, ?_, fun h => ?_⟩
      · have := hasFDerivAt_block (W := V i) (hρd y).hasFDerivAt
          (hasFDerivAt_const (1 : ℝ) y) (hasFDerivAt_const (0 : V i) y)
        convert this using 2 with x
        simp only [blockMap_apply, hRρ, hζρ, hηρ]
      · have := norm_blockDeriv_apply_le (W := V i) (v := 0) (dζ := 0) (dη := 0) (a := 0) (b := 0)
          (C := 0) (hρ0 y) (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (by simp) (by simp) (by simp)
          (hΛ y) h
        simpa [bv] using this
    by_cases hiE : i = iE
    · subst hiE
      by_cases hy : y ∈ tsupport (ζ i)
      · obtain ⟨hC, ha, hb⟩ := hE y hy
        have hηy : HasFDerivAt (η i) (fderiv ℝ (η i) y) y :=
          ((hη i).differentiableAt ((hU i).mem_nhds (hsupp i hy))).hasFDerivAt
        refine ⟨blockDeriv (ρ y) (ζ i y) (η i y) (fderiv ℝ ρ y) (fderiv ℝ (ζ i) y)
          (fderiv ℝ (η i) y), ?_, fun h => ?_⟩
        · have := hasFDerivAt_block (hρd y).hasFDerivAt (hζd i y).hasFDerivAt hηy
          convert this using 2 with x
          simp only [blockMap_apply, hRE]
        · have := norm_blockDeriv_apply_le (hρ0 y) (hζv i y) hC ha hb (hΛ y) h
          simpa [bv, hρE.symm] using this
      · refine ⟨0, hasFDerivAt_blockMap_apply_of_notMem_tsupport hy, fun h => ?_⟩
        rw [show (0 : E →L[ℝ] WithLp 2 (V i × ℝ)) h = 0 from rfl, norm_zero]
        have : bv i = BE := by simp [bv, hρE.symm]
        rw [this]
        positivity
    by_cases hy : y ∈ tsupport (ζ i)
    · obtain ⟨hC, ha, hb⟩ := hblock i hiρ hiE y hy
      have hηy : HasFDerivAt (η i) (fderiv ℝ (η i) y) y :=
        ((hη i).differentiableAt ((hU i).mem_nhds (hsupp i hy))).hasFDerivAt
      refine ⟨blockDeriv (rad i) (ζ i y) (η i y) 0 (fderiv ℝ (ζ i) y) (fderiv ℝ (η i) y), ?_,
        fun h => ?_⟩
      · have := hasFDerivAt_block (hasFDerivAt_const (rad i) y) (hζd i y).hasFDerivAt hηy
        convert this using 2 with x
        simp only [blockMap_apply, hconst i hiρ hiE]
      · have := norm_blockDeriv_apply_le (hrad i) (hζv i y) hC ha hb (le_refl ‖(0 : E →L[ℝ] ℝ)‖) h
        have hbv : bv i = B := by simp [bv, hiρ, hiE, hy]
        rw [hbv]
        refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
        simpa using hB i hiρ hiE
    · refine ⟨0, hasFDerivAt_blockMap_apply_of_notMem_tsupport hy, fun h => ?_⟩
      simp [bv, hiρ, hiE, hy]
  choose D hDd hDb using hD
  let T : E →L[ℝ] BlockSpace V :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ)).symm :
      (∀ i, WithLp 2 (V i × ℝ)) →L[ℝ] BlockSpace V).comp (ContinuousLinearMap.pi D)
  have hT : HasFDerivAt (blockMap R ζ η) T y := by
    have hpi : HasFDerivAt (fun x i => blockMap R ζ η x i) (ContinuousLinearMap.pi D) y :=
      hasFDerivAt_pi.2 hDd
    exact ((PiLp.continuousLinearEquiv 2 ℝ fun i => WithLp 2 (V i × ℝ)).symm :
      (∀ i, WithLp 2 (V i × ℝ)) →L[ℝ] BlockSpace V).hasFDerivAt.comp y hpi
  rw [hT.fderiv]
  have hTapply : ∀ h i, T h i = D i h := fun h i => rfl
  have hTb : ∀ h i, ‖T h i‖ ≤ bv i * ‖h‖ := fun h i => by rw [hTapply]; exact hDb i h
  have hsum0 : 0 ≤ ∑ i, bv i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hTn : ‖T‖ ≤ Real.sqrt (∑ i, bv i ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun h => ?_
    have hsq : ‖T h‖ ^ 2 ≤ (Real.sqrt (∑ i, bv i ^ 2) * ‖h‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hsum0, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hTb h i) 2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  refine hTn.trans (Real.sqrt_le_sqrt ?_)
  set A : Finset κ := Finset.univ.filter fun i => i ≠ iρ ∧ i ≠ iE ∧ y ∈ tsupport (ζ i) with hAdef
  have hA : (A.card : ℝ) ≤ N := by
    have h := hcount y
    have hset : {i | i ≠ iρ ∧ i ≠ iE ∧ y ∈ tsupport (ζ i)} = (A : Set κ) := by
      ext i; simp [A]
    rw [hset, Set.ncard_coe_finset] at h
    exact_mod_cast h
  have hle : ∀ i, bv i ^ 2 ≤ (if i = iρ then Λ ^ 2 else 0) + (if i = iE then BE ^ 2 else 0) +
      (if i ∈ A then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = iρ
    · subst h1
      have hA1 : i ∉ A := by simp [A]
      simp [bv, hρE, hA1]
    by_cases h2 : i = iE
    · subst h2
      have hA2 : i ∉ A := by simp [A]
      simp [bv, h1, hA2]
    by_cases h3 : y ∈ tsupport (ζ i)
    · have hA3 : i ∈ A := by simp [A, h1, h2, h3]
      simp [bv, h1, h2, h3, hA3]
    · have hA3 : i ∉ A := by simp [A, h3]
      simp [bv, h1, h2, h3, hA3]
  calc ∑ i, bv i ^ 2 ≤ ∑ i, ((if i = iρ then Λ ^ 2 else 0) + (if i = iE then BE ^ 2 else 0) +
        (if i ∈ A then B ^ 2 else 0)) := Finset.sum_le_sum fun i _ => hle i
    _ = Λ ^ 2 + BE ^ 2 + A.card * B ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ iρ,
          Finset.sum_ite_eq' Finset.univ iE, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        simp
    _ ≤ Λ ^ 2 + N * B ^ 2 + BE ^ 2 := by nlinarith [sq_nonneg B]

end Assembly

section BlockMFDeriv

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem hasMFDerivAt_block {R ζ : M → ℝ} {η : M → W} {x : M} {dR dζ : E →L[ℝ] ℝ}
    {dη : E →L[ℝ] W} (hR : HasMFDerivAt I 𝓘(ℝ, ℝ) R x dR)
    (hζ : HasMFDerivAt I 𝓘(ℝ, ℝ) ζ x dζ) (hη : HasMFDerivAt I 𝓘(ℝ, W) η x dη) :
    HasMFDerivAt I 𝓘(ℝ, WithLp 2 (W × ℝ))
      (fun y => WithLp.toLp 2 ((R y * ζ y) • η y, R y * ζ y)) x
      (blockDeriv (E := E) (R x) (ζ x) (η x) dR dζ dη) := by
  let e : (W × ℝ) →L[ℝ] WithLp 2 (W × ℝ) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ W ℝ).symm : (W × ℝ) →L[ℝ] WithLp 2 (W × ℝ))
  refine ⟨?_, ?_⟩
  · have hm : ContinuousAt (fun y => R y * ζ y) x := hR.1.mul hζ.1
    exact e.continuous.continuousAt.comp ((hm.smul hη.1).prodMk hm)
  · have h1 := hR.2
    have h2 := hζ.2
    have h3 := hη.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h1 h2 h3 ⊢
    have hx : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
    have hm := h1.mul h2
    have hv := hm.smul h3
    have hp := e.hasFDerivAt.comp_hasFDerivWithinAt (extChartAt I x x) (hv.prodMk hm)
    convert hp using 1
    · funext y
      rfl
    · refine ContinuousLinearMap.ext fun v => ?_
      simp only [Pi.mul_apply, Function.comp_apply, hx]
      rfl

theorem norm_mvfderiv_block_apply_le {R ζ : M → ℝ} {η : M → W} {x : M}
    (hR : MDifferentiableAt I 𝓘(ℝ, ℝ) R x) (hζ : MDifferentiableAt I 𝓘(ℝ, ℝ) ζ x)
    (hη : MDifferentiableAt I 𝓘(ℝ, W) η x) (v : TangentSpace I x) {ν a b C l : ℝ}
    (hr : 0 ≤ R x) (hz : ζ x ∈ Icc (0 : ℝ) 1) (hC : ‖η x‖ ≤ C)
    (ha : R x * ‖mvfderiv I η x v‖ ≤ a * ν) (hb : R x * |mvfderiv I ζ x v| ≤ b * ν)
    (hl : |mvfderiv I R x v| ≤ l * ν) :
    ‖mvfderiv I (fun y => WithLp.toLp 2 ((R y * ζ y) • η y, R y * ζ y)) x v‖ ≤
      (a + (C + 1) * (b + l)) * ν := by
  have hD := (hasMFDerivAt_block hR.hasMFDerivAt hζ.hasMFDerivAt hη.hasMFDerivAt).mfderiv
  have hval : mvfderiv I (fun y => WithLp.toLp 2 ((R y * ζ y) • η y, R y * ζ y)) x v =
      WithLp.toLp 2 ((R x * ζ x) • mvfderiv I η x v +
        (R x * mvfderiv I ζ x v + ζ x * mvfderiv I R x v) • η x,
        R x * mvfderiv I ζ x v + ζ x * mvfderiv I R x v) := by
    rw [DifferentialGeometry.Analysis.mvfderiv_apply, hD]
    rfl
  rw [hval]
  set p : W := mvfderiv I η x v with hp
  set s : ℝ := mvfderiv I ζ x v with hs
  set t : ℝ := mvfderiv I R x v with ht
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hC
  have hm : |R x * s + ζ x * t| ≤ b * ν + l * ν := by
    have h1 : |R x * s| ≤ b * ν := by rw [abs_mul, abs_of_nonneg hr]; exact hb
    have h2 : |ζ x * t| ≤ l * ν := by
      rw [abs_mul, abs_of_nonneg hz.1]
      calc ζ x * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hz.2 (abs_nonneg t)
        _ ≤ l * ν := by rw [one_mul]; exact hl
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hfirst : ‖(R x * ζ x) • p + (R x * s + ζ x * t) • η x‖ ≤ a * ν + C * (b * ν + l * ν) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr hz.1)]
      calc R x * ζ x * ‖p‖ ≤ R x * 1 * ‖p‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz.2 hr) (norm_nonneg p)
        _ ≤ a * ν := by rw [mul_one]; exact ha
    · rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul hC hm (abs_nonneg _) hC0
  calc ‖(WithLp.toLp 2 ((R x * ζ x) • p + (R x * s + ζ x * t) • η x, R x * s + ζ x * t) :
          WithLp 2 (W × ℝ))‖
      ≤ ‖(R x * ζ x) • p + (R x * s + ζ x * t) • η x‖ + |R x * s + ζ x * t| :=
        WithLp.norm_toLp_prod_le _ _
    _ ≤ a * ν + C * (b * ν + l * ν) + (b * ν + l * ν) := add_le_add hfirst hm
    _ = (a + (C + 1) * (b + l)) * ν := by ring

end BlockMFDeriv

noncomputable def scaleBlockMap (ρ : E → ℝ) : E → BlockSpace (fun _ : Fin 2 => ℝ) :=
  blockMap (fun _ => ρ) (fun i _ => if i = 0 then 1 else 0) (fun _ _ => 0)

theorem contMDiff_scaleBlockMap {ρ : E → ℝ} {n : WithTop ℕ∞}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ρ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, BlockSpace (fun _ : Fin 2 => ℝ)) n (scaleBlockMap ρ) :=
  contMDiff_blockMap (V := fun _ : Fin 2 => ℝ) (U := fun _ => univ) (fun _ => isOpen_univ)
    (fun _ => contMDiffOn_const) (fun _ => contMDiff_const) (fun _ => hρ)
    (fun _ => subset_univ _)

theorem norm_fderiv_scaleBlockMap_le {ρ : E → ℝ} (hρd : Differentiable ℝ ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) {Λ : ℝ} (hΛ : ∀ y, ‖fderiv ℝ ρ y‖ ≤ Λ) (y : E) :
    ‖fderiv ℝ (scaleBlockMap ρ) y‖ ≤ Real.sqrt 2 * Λ := by
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ y)
  have hz : tsupport (fun _ : E => if (1 : Fin 2) = 0 then (1 : ℝ) else 0) = ∅ := by
    simp
  have hfin : ∀ i : Fin 2, i ≠ 0 → i ≠ 1 → False := by
    intro i h0 h1
    fin_cases i
    · exact h0 rfl
    · exact h1 rfl
  have h := norm_fderiv_blockMap_le (κ := Fin 2) (V := fun _ : Fin 2 => ℝ)
    (U := fun _ => univ) (ρ := ρ)
    (R := fun _ => ρ) (ζ := fun i _ => if i = 0 then (1 : ℝ) else 0) (η := fun _ _ => (0 : ℝ))
    0 1 (by decide) (fun _ => isOpen_univ) (fun _ => subset_univ _)
    (fun _ => differentiableOn_const 0)
    (fun i => differentiable_const (if i = 0 then (1 : ℝ) else 0))
    (fun i y => by by_cases hi : i = 0 <;> simp [hi]) hρd hρ0 hΛ rfl rfl rfl rfl
    (fun _ => (0 : ℝ)) (fun _ => le_rfl) (fun i h0 h1 => (hfin i h0 h1).elim) (N := 0)
    (fun y => by
      rw [Nat.le_zero, Set.ncard_eq_zero]
      ext i; fin_cases i <;> simp)
    (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ)) (C := fun _ => (0 : ℝ)) (B := 0)
    (fun i h0 h1 => (hfin i h0 h1).elim) (fun i h0 h1 => (hfin i h0 h1).elim)
    le_rfl le_rfl le_rfl (fun y hy => by rw [hz] at hy; exact absurd hy (notMem_empty y)) y
  have hval : Real.sqrt (Λ ^ 2 + ((0 : ℕ) : ℝ) * 0 ^ 2 + (0 + (0 + 1) * (0 + Λ)) ^ 2) =
      Real.sqrt 2 * Λ := by
    rw [show Λ ^ 2 + ((0 : ℕ) : ℝ) * 0 ^ 2 + (0 + (0 + 1) * (0 + Λ)) ^ 2 = 2 * Λ ^ 2 by
      push_cast; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq hΛ0]
  exact h.trans hval.le

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scaleRadius_scaleBlockMap (ρ : E → ℝ) (σ : ℝ) (p : E) :
    scaleRadius 0 σ (scaleBlockMap ρ p) = σ * ρ p :=
  scaleRadius_blockMap (fun _ => rfl) (fun _ => rfl) σ p

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Collapse

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

section Assembly

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

theorem mvfderiv_blockMap_apply {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, BlockSpace V) (blockMap R ζ η) x) (v : TangentSpace I x)
    (i : κ) :
    mvfderiv I (blockMap R ζ η) x v i = mvfderiv I (fun y => blockMap R ζ η y i) x v := by
  let π : BlockSpace V →L[ℝ] WithLp 2 (V i × ℝ) := PiLp.proj 2 (fun i => WithLp 2 (V i × ℝ)) i
  have h := π.hasFDerivAt.hasMFDerivAt.comp x hF.hasMFDerivAt
  have hfun : (π ∘ blockMap R ζ η) = fun y => blockMap R ζ η y i := rfl
  rw [hfun] at h
  rw [DifferentialGeometry.Analysis.mvfderiv_apply,
    DifferentialGeometry.Analysis.mvfderiv_apply, h.mfderiv]
  rfl

omit [Fintype κ] in
theorem mvfderiv_blockMap_apply_eq_zero_of_notMem_tsupport {R ζ : κ → M → ℝ} {η : ∀ i, M → V i}
    {x : M} {i : κ} (hx : x ∉ tsupport (ζ i)) (v : TangentSpace I x) :
    mvfderiv I (fun y => blockMap R ζ η y i) x v = 0 := by
  have hev : (fun y => blockMap R ζ η y i) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport (ζ i)).isOpen_compl.mem_nhds hx] with y hy
    rw [blockMap_apply, image_eq_zero_of_notMem_tsupport hy, mul_zero, zero_smul]
    rfl
  have h := (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, WithLp 2 (V i × ℝ)))
    (0 : WithLp 2 (V i × ℝ)) x).congr_of_eventuallyEq hev
  rw [DifferentialGeometry.Analysis.mvfderiv_apply, h.mfderiv]
  rfl

open Classical in
theorem norm_mvfderiv_blockMap_apply_le {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, BlockSpace V) (blockMap R ζ η) x) (v : TangentSpace I x)
    {ν : ℝ} (hν : 0 ≤ ν) {K : κ → ℝ}
    (hK : ∀ i, x ∈ tsupport (ζ i) →
      ‖mvfderiv I (fun y => blockMap R ζ η y i) x v‖ ≤ K i * ν) :
    ‖mvfderiv I (blockMap R ζ η) x v‖ ≤
      Real.sqrt (∑ i ∈ Finset.univ.filter (fun i => x ∈ tsupport (ζ i)), K i ^ 2) * ν := by
  have hcomp : ∀ i, ‖mvfderiv I (blockMap R ζ η) x v i‖ ^ 2 ≤
      if x ∈ tsupport (ζ i) then K i ^ 2 * ν ^ 2 else 0 := by
    intro i
    rw [mvfderiv_blockMap_apply hF v i]
    split_ifs with hi
    · have h := hK i hi
      have h0 : 0 ≤ K i * ν := (norm_nonneg _).trans h
      calc ‖mvfderiv I (fun y => blockMap R ζ η y i) x v‖ ^ 2 ≤ (K i * ν) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ = K i ^ 2 * ν ^ 2 := by ring
    · rw [mvfderiv_blockMap_apply_eq_zero_of_notMem_tsupport hi v, norm_zero]
      norm_num
  have hsum : ∑ i, (if x ∈ tsupport (ζ i) then K i ^ 2 * ν ^ 2 else 0) =
      (∑ i ∈ Finset.univ.filter (fun i => x ∈ tsupport (ζ i)), K i ^ 2) * ν ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hS0 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i => x ∈ tsupport (ζ i)), K i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [PiLp.norm_eq_of_L2]
  calc Real.sqrt (∑ i, ‖mvfderiv I (blockMap R ζ η) x v i‖ ^ 2)
      ≤ Real.sqrt (∑ i, (if x ∈ tsupport (ζ i) then K i ^ 2 * ν ^ 2 else 0)) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcomp i)
    _ = Real.sqrt (∑ i ∈ Finset.univ.filter (fun i => x ∈ tsupport (ζ i)), K i ^ 2) * ν := by
        rw [hsum, Real.sqrt_mul hS0, Real.sqrt_sq hν]

open Classical in
theorem norm_mvfderiv_blockMap_le_of_two_distinguished {R ζ : κ → M → ℝ} {η : ∀ i, M → V i} {x : M}
    (hF : MDifferentiableAt I 𝓘(ℝ, BlockSpace V) (blockMap R ζ η) x) (v : TangentSpace I x)
    {ν : ℝ} (hν : 0 ≤ ν) (iρ iE : κ) (hρE : iρ ≠ iE) {Λ B BE : ℝ}
    (hscale : ‖mvfderiv I (fun y => blockMap R ζ η y iρ) x v‖ ≤ Λ * ν)
    (hEblock : x ∈ tsupport (ζ iE) →
      ‖mvfderiv I (fun y => blockMap R ζ η y iE) x v‖ ≤ BE * ν)
    (hblock : ∀ i, i ≠ iρ → i ≠ iE → x ∈ tsupport (ζ i) →
      ‖mvfderiv I (fun y => blockMap R ζ η y i) x v‖ ≤ B * ν)
    {N : ℕ} (hcount : {i | i ≠ iρ ∧ i ≠ iE ∧ x ∈ tsupport (ζ i)}.ncard ≤ N) :
    ‖mvfderiv I (blockMap R ζ η) x v‖ ≤ Real.sqrt (Λ ^ 2 + N * B ^ 2 + BE ^ 2) * ν := by
  let K : κ → ℝ := fun i => if i = iρ then Λ else if i = iE then BE else B
  have hK : ∀ i, x ∈ tsupport (ζ i) →
      ‖mvfderiv I (fun y => blockMap R ζ η y i) x v‖ ≤ K i * ν := by
    intro i hi
    by_cases h1 : i = iρ
    · subst h1
      simpa [K] using hscale
    by_cases h2 : i = iE
    · subst h2
      simpa [K, h1] using hEblock hi
    simpa [K, h1, h2] using hblock i h1 h2 hi
  have hmain := norm_mvfderiv_blockMap_apply_le hF v hν hK
  set S := Finset.univ.filter (fun i => x ∈ tsupport (ζ i)) with hS
  have hpt : ∀ i, K i ^ 2 = (if i = iρ then Λ ^ 2 else 0) + (if i = iE then BE ^ 2 else 0) +
      (if i ≠ iρ ∧ i ≠ iE then B ^ 2 else 0) := by
    intro i
    by_cases h1 : i = iρ
    · subst h1
      simp [K, hρE]
    by_cases h2 : i = iE
    · subst h2
      simp [K, h1]
    simp [K, h1, h2]
  have h1 : ∑ i ∈ S, (if i = iρ then Λ ^ 2 else 0) ≤ Λ ^ 2 := by
    rw [Finset.sum_ite_eq' S iρ (fun _ => Λ ^ 2)]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg Λ
  have h2 : ∑ i ∈ S, (if i = iE then BE ^ 2 else 0) ≤ BE ^ 2 := by
    rw [Finset.sum_ite_eq' S iE (fun _ => BE ^ 2)]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg BE
  have hcard : (S.filter (fun i => i ≠ iρ ∧ i ≠ iE)).card ≤ N := by
    have hset : ((S.filter (fun i => i ≠ iρ ∧ i ≠ iE) : Finset κ) : Set κ) =
        {i | i ≠ iρ ∧ i ≠ iE ∧ x ∈ tsupport (ζ i)} := by
      ext i
      simp only [hS, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq]
      tauto
    rw [← Set.ncard_coe_finset, hset]
    exact hcount
  have h3 : ∑ i ∈ S, (if i ≠ iρ ∧ i ≠ iE then B ^ 2 else 0) ≤ N * B ^ 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg B)
  have hsum : ∑ i ∈ S, K i ^ 2 ≤ Λ ^ 2 + N * B ^ 2 + BE ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsum) hν)

end Assembly

theorem norm_mvfderiv_scaleBlock_le {ρ : M → ℝ} {x : M} (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x)
    (hρ0 : 0 ≤ ρ x) (v : TangentSpace I x) {Λ ν : ℝ} (hl : |mvfderiv I ρ x v| ≤ Λ * ν) :
    ‖mvfderiv I (fun y => WithLp.toLp 2 ((ρ y * 1) • (0 : W), ρ y * 1)) x v‖ ≤ Λ * ν := by
  have h0 : mvfderiv I (fun _ : M => (0 : W)) x v = 0 := by
    rw [mvfderiv_const]
    rfl
  have h1 : mvfderiv I (fun _ : M => (1 : ℝ)) x v = 0 := by
    rw [mvfderiv_const]
    rfl
  have h := norm_mvfderiv_block_apply_le (R := ρ) (ζ := fun _ => (1 : ℝ))
    (η := fun _ => (0 : W)) hρ mdifferentiableAt_const mdifferentiableAt_const v (ν := ν)
    (a := 0) (b := 0) (C := 0) (l := Λ) hρ0 (by norm_num) (by simp)
    (by rw [h0, norm_zero, mul_zero, zero_mul]) (by rw [h1, abs_zero, mul_zero, zero_mul]) hl
  have he : (0 + (0 + 1) * (0 + Λ)) * ν = Λ * ν := by ring
  rw [he] at h
  exact h

end General

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompleteSpace M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem norm_mvfderiv_scaleBlock_le_of_lipschitz (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ a b : M, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {ρ : M → ℝ}
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hρL : LipschitzWith (Real.toNNReal Λ) ρ) {x : M}
    (hρ : MDifferentiableAt I 𝓘(ℝ, ℝ) ρ x) (hρ0 : 0 ≤ ρ x) (v : TangentSpace I x) :
    ‖mvfderiv I (fun y => WithLp.toLp 2 ((ρ y * 1) • (0 : W), ρ y * 1)) x v‖ ≤
      Λ * Real.sqrt (g.inner x v v) :=
  norm_mvfderiv_scaleBlock_le hρ hρ0 v
    (DifferentialGeometry.Geometry.Riemannian.Geodesic.abs_mvfderiv_le_of_lipschitzWith_riemannianEDistOf
      g hmetric hΛ hρL hρ v)

end Lipschitz

end DifferentialGeometry.Geometry.Metric

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.MetricSpace.Cauchy
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.HilbertBasis
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.TimeH1Multiplication

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {ι : Type*} [Countable ι]


omit [CompleteSpace H] [Countable ι] in
private lemma eq_of_forall_inner_e (e : HilbertBasis ι ℝ H) {x y : H}
    (h : ∀ i, inner ℝ (e i) x = inner ℝ (e i) y) : x = y := by
  have hx := e.hasSum_repr x
  have hy := e.hasSum_repr y
  have hsum : (fun i => e.repr x i • e i) = fun i => e.repr y i • e i := by
    funext i
    rw [e.repr_apply_apply, e.repr_apply_apply, h i]
  rw [hsum] at hx
  exact hx.unique hy

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma S_f_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i) (i : ι) :
    S (f i) = Real.sqrt (μ i) • e i := by
  apply eq_of_forall_inner_e e
  intro j
  calc
    inner ℝ (e j) (S (f i)) = inner ℝ (S (f i)) (e j) := real_inner_comm _ _
    _ = inner ℝ (T (e j)) (f i) := hST (f i) (e j)
    _ = inner ℝ (Real.sqrt (μ j) • f j) (f i) := by rw [hT j]
    _ = Real.sqrt (μ j) * inner ℝ (f j) (f i) := real_inner_smul_left _ _ _
    _ = Real.sqrt (μ i) * inner ℝ (e j) (e i) := by
      by_cases hij : i = j
      · subst j
        have hff : inner ℝ (f i) (f i) = 1 := by
          rw [real_inner_self_eq_norm_sq, f.orthonormal.1 i]
          norm_num
        have hee : inner ℝ (e i) (e i) = 1 := by
          rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i]
          norm_num
        rw [hff, hee]
      · have hff : inner ℝ (f j) (f i) = 0 := f.orthonormal.2 (Ne.symm hij)
        have hee : inner ℝ (e j) (e i) = 0 := e.orthonormal.2 (Ne.symm hij)
        rw [hff, hee]
        ring
    _ = inner ℝ (e j) (Real.sqrt (μ i) • e i) := by
      rw [real_inner_smul_right]

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma S_T_e_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i) (i : ι) :
    S (T (e i)) = μ i • e i := by
  rw [hT i, map_smul, S_f_eq hST e f μ hT i, smul_smul,
    Real.mul_self_sqrt (hμ i).le]

private noncomputable def spectralProjection
    (e : HilbertBasis ι ℝ H) (s : Finset ι) : H →L[ℝ] H :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℝ (e i) (e i)

private noncomputable def spectralMassProjection
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (s : Finset ι) : H →L[ℝ] L :=
  ∑ i ∈ s, ((Real.sqrt (μ i))⁻¹) • InnerProductSpace.rankOne ℝ (f i) (e i)

omit [CompleteSpace H] [Countable ι] in
private lemma spectralProjection_apply
    (e : HilbertBasis ι ℝ H) (s : Finset ι) (x : H) :
    spectralProjection e s x = ∑ i ∈ s, inner ℝ (e i) x • e i := by
  classical
  rw [spectralProjection, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [InnerProductSpace.rankOne_apply]

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma spectralMassProjection_apply
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (s : Finset ι) (x : H) :
    spectralMassProjection e f μ s x =
      ∑ i ∈ s, ((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) x) • f i := by
  classical
  rw [spectralMassProjection, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [smul_apply, InnerProductSpace.rankOne_apply, smul_smul]

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma spectralMassProjection_S_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    (s : Finset ι) (f₀ : L) :
    spectralMassProjection e f μ s (S f₀) =
      ∑ i ∈ s, inner ℝ (f i) f₀ • f i := by
  classical
  rw [spectralMassProjection_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hsqrt : Real.sqrt (μ i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hμ i))
  have hcoef : (Real.sqrt (μ i))⁻¹ * inner ℝ (e i) (S f₀) =
      inner ℝ (f i) f₀ := by
    calc
      (Real.sqrt (μ i))⁻¹ * inner ℝ (e i) (S f₀) =
          (Real.sqrt (μ i))⁻¹ * inner ℝ (S f₀) (e i) := by
        rw [real_inner_comm]
      _ = (Real.sqrt (μ i))⁻¹ * inner ℝ (T (e i)) f₀ := by
        rw [hST f₀ (e i)]
      _ = (Real.sqrt (μ i))⁻¹ *
            (Real.sqrt (μ i) * inner ℝ (f i) f₀) := by
        rw [hT i, real_inner_smul_left]
      _ = inner ℝ (f i) f₀ := by
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  rw [hcoef]

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma norm_sq_spectralMassProjection_S_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    (s : Finset ι) (f₀ : L) :
    ‖spectralMassProjection e f μ s (S f₀)‖ ^ 2 =
      ∑ i ∈ s, (inner ℝ (f i) f₀) ^ 2 := by
  classical
  rw [spectralMassProjection_S_eq hST e f μ hμ hT s f₀,
    ← real_inner_self_eq_norm_sq]
  rw [f.orthonormal.inner_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [starRingEnd_apply, star_trivial]
  ring

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma spectralMassProjection_union
    [DecidableEq ι]
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    {s r : Finset ι} (h : Disjoint s r) :
    spectralMassProjection e f μ (s ∪ r) =
      spectralMassProjection e f μ s + spectralMassProjection e f μ r := by
  classical
  ext x
  rw [spectralMassProjection_apply, add_apply,
    spectralMassProjection_apply, spectralMassProjection_apply, Finset.sum_union h]

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma spectralMassProjection_eq_sdiff_add_inter
    [DecidableEq ι]
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (s r : Finset ι) :
    spectralMassProjection e f μ s =
      spectralMassProjection e f μ (s \ r) +
        spectralMassProjection e f μ (s ∩ r) := by
  classical
  rw [← spectralMassProjection_union e f μ (s := s \ r) (r := s ∩ r)]
  · congr 1
    ext i
    by_cases hi : i ∈ s <;> by_cases hir : i ∈ r <;> simp [hi, hir]
  · rw [Finset.disjoint_left]
    intro i hi hir
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hir).2

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma spectralMassProjection_sub_eq
    [DecidableEq ι]
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (s r : Finset ι) :
    spectralMassProjection e f μ s - spectralMassProjection e f μ r =
      spectralMassProjection e f μ (s \ r) -
        spectralMassProjection e f μ (r \ s) := by
  classical
  rw [spectralMassProjection_eq_sdiff_add_inter e f μ s r,
    spectralMassProjection_eq_sdiff_add_inter e f μ r s,
    Finset.inter_comm r s]
  abel

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma inner_f_T_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    (hSTe : ∀ i, S (T (e i)) = μ i • e i)
    (i : ι) (y : H) :
    inner ℝ (f i) (T y) = Real.sqrt (μ i) * inner ℝ (e i) y := by
  have hsqrt : Real.sqrt (μ i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hμ i))
  have h1 : inner ℝ (T (e i)) (T y) =
      Real.sqrt (μ i) * inner ℝ (f i) (T y) := by
    rw [hT i, real_inner_smul_left]
  have h2 : inner ℝ (T (e i)) (T y) = μ i * inner ℝ (e i) y := by
    calc
      inner ℝ (T (e i)) (T y) = inner ℝ (T y) (T (e i)) := real_inner_comm _ _
      _ = inner ℝ (S (T (e i))) y := (hST (T (e i)) y).symm
      _ = μ i * inner ℝ (e i) y := by rw [hSTe i, real_inner_smul_left]
  rw [h1] at h2
  have h3 : (Real.sqrt (μ i))⁻¹ *
      (Real.sqrt (μ i) * inner ℝ (f i) (T y)) = inner ℝ (f i) (T y) := by
    rw [← mul_assoc, inv_mul_cancel₀ hsqrt, one_mul]
  have h4 : (Real.sqrt (μ i))⁻¹ * (μ i * inner ℝ (e i) y) =
      Real.sqrt (μ i) * inner ℝ (e i) y := by
    field_simp [hsqrt]
    rw [Real.sq_sqrt (hμ i).le]
  calc
    inner ℝ (f i) (T y) =
        (Real.sqrt (μ i))⁻¹ *
          (Real.sqrt (μ i) * inner ℝ (f i) (T y)) := h3.symm
    _ = (Real.sqrt (μ i))⁻¹ * (μ i * inner ℝ (e i) y) := by rw [← h2]
    _ = Real.sqrt (μ i) * inner ℝ (e i) y := h4

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma spectralMassProjection_S_T_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    (hSTe : ∀ i, S (T (e i)) = μ i • e i)
    (s : Finset ι) (y : H) :
    spectralMassProjection e f μ s (S (T y)) =
      T (spectralProjection e s y) := by
  classical
  rw [spectralMassProjection_apply, spectralProjection_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hsqrt : Real.sqrt (μ i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (hμ i))
  have hinner : inner ℝ (e i) (S (T y)) =
      Real.sqrt (μ i) * inner ℝ (f i) (T y) := by
    rw [real_inner_comm, hST (T y) (e i), hT i, real_inner_smul_left]
  have hc : inner ℝ (f i) (T y) = Real.sqrt (μ i) * inner ℝ (e i) y :=
    inner_f_T_eq hST e f μ hμ hT hSTe i y
  rw [hinner, hc, map_smul, hT i, smul_smul]
  congr 1
  field_simp [hsqrt]

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma inner_T_proj_massProjection
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    (s : Finset ι) (y z : H) :
    inner ℝ (T (spectralProjection e s y))
      (spectralMassProjection e f μ s z) =
      inner ℝ (spectralProjection e s y) z := by
  classical
  rw [spectralMassProjection_apply, spectralProjection_apply]
  have hterm (i) (hi : i ∈ s) :
      inner ℝ (T (∑ j ∈ s, inner ℝ (e j) y • e j))
          (((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) z) • f i) =
        inner ℝ (e i) y * inner ℝ (e i) z := by
    have hTproj : inner ℝ (T (∑ j ∈ s, inner ℝ (e j) y • e j)) (f i) =
        Real.sqrt (μ i) * inner ℝ (e i) y := by
      rw [← hST (f i) (∑ j ∈ s, inner ℝ (e j) y • e j),
        S_f_eq hST e f μ hT i, real_inner_smul_left]
      rw [e.orthonormal.inner_right_sum (fun j => inner ℝ (e j) y) (s := s) (i := i) hi]
    rw [real_inner_smul_right, hTproj]
    have hsqrt : Real.sqrt (μ i) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (hμ i))
    field_simp [hsqrt]
  calc
    inner ℝ (T (∑ j ∈ s, inner ℝ (e j) y • e j))
        (∑ i ∈ s, ((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) z) • f i) =
        ∑ i ∈ s, inner ℝ (T (∑ j ∈ s, inner ℝ (e j) y • e j))
          (((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) z) • f i) := by
      rw [inner_sum]
    _ = ∑ i ∈ s, inner ℝ (e i) y * inner ℝ (e i) z := by
      apply Finset.sum_congr rfl
      exact hterm
    _ = inner ℝ (∑ i ∈ s, inner ℝ (e i) y • e i) z := by
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_smul_left]

private noncomputable def spectralMassCurve
    {t : ℝ} (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (w : timeH1 H t) (s : Finset ι) : timeH1 L t :=
  Classical.choose (exists_timeH1_comp_clm (spectralMassProjection e f μ s) w)

omit [Countable ι] in
private lemma spectralMassCurve_toFun
    {t : ℝ} (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (w : timeH1 H t) (s : Finset ι) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) t) :
    (spectralMassCurve e f μ w s).toFun r =
      spectralMassProjection e f μ s (w.toFun r) :=
  (Classical.choose_spec (exists_timeH1_comp_clm
    (spectralMassProjection e f μ s) w)).2.1 r hr

omit [Countable ι] in
private lemma spectralMassCurve_deriv
    {t : ℝ} (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L) (μ : ι → ℝ)
    (w : timeH1 H t) (s : Finset ι) :
    (spectralMassCurve e f μ w s).deriv =ᵐ[timeMeasure t]
      fun r => spectralMassProjection e f μ s (w.deriv r) :=
  (Classical.choose_spec (exists_timeH1_comp_clm
    (spectralMassProjection e f μ s) w)).2.2

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma norm_sq_spectralProjection_compLpL
    {t : ℝ} (e : HilbertBasis ι ℝ H) (s : Finset ι) (u : timeL2 H t) :
    ‖(spectralProjection e s).compLpL 2 (timeMeasure t) u‖ ^ 2 =
      ∑ i ∈ s, ‖hilbertBasisTimeCoeff e u i‖ ^ 2 := by
  classical
  rw [TimeSobolev.norm_sq_eq_integral]
  have hproj := (spectralProjection e s).coeFn_compLpL
    (p := 2) (μ := timeMeasure t) u
  have hcoeff : ∀ᵐ r ∂(timeMeasure t), ∀ i ∈ s,
      hilbertBasisTimeCoeff e u i r = inner ℝ (e i) (u r) :=
    (Finset.eventually_all (I := s)).2 fun i hi =>
      hilbertBasisTimeCoeff_coeFn e u i
  have hpoint : ∀ᵐ r ∂(timeMeasure t),
      ‖((spectralProjection e s).compLpL 2
        (timeMeasure t) u) r‖ ^ 2 =
        ∑ i ∈ s, ‖hilbertBasisTimeCoeff e u i r‖ ^ 2 := by
    filter_upwards [hproj, hcoeff] with r hr hc
    rw [hr, spectralProjection_apply]
    rw [← real_inner_self_eq_norm_sq]
    rw [e.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hc i hi, starRingEnd_apply, star_trivial, Real.norm_eq_abs, sq_abs]
    ring
  have hpointIcc : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) t)),
      ‖((spectralProjection e s).compLpL 2
        (timeMeasure t) u) r‖ ^ 2 =
        ∑ i ∈ s, ‖hilbertBasisTimeCoeff e u i r‖ ^ 2 := by
    simpa only [timeMeasure] using hpoint
  rw [integral_congr_ae hpointIcc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    exact (TimeSobolev.norm_sq_eq_integral
      (hilbertBasisTimeCoeff e u i)).symm
  · intro i hi
    simpa only [timeMeasure, Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (hilbertBasisTimeCoeff e u i)).integrable_sq

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma inner_spectralMassCurve_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    {t : ℝ} (u : timeL2 H t) (w : timeH1 H t) (s : Finset ι)
    {r : ℝ} (hwr : w.toFun r = S (T (u r))) :
    inner ℝ (spectralMassProjection e f μ s (w.toFun r))
      (spectralMassProjection e f μ s (w.deriv r)) =
      inner ℝ (spectralProjection e s (u r)) (w.deriv r) := by
  have hSTe : ∀ i, S (T (e i)) = μ i • e i :=
    fun i => S_T_e_eq hST e f μ hμ hT i
  rw [hwr, spectralMassProjection_S_T_eq hST e f μ hμ hT hSTe s (u r)]
  exact inner_T_proj_massProjection hST e f μ hμ hT s (u r) (w.deriv r)

omit [Countable ι] in
private lemma spectralMassCurve_energy
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    {t : ℝ} (u : timeL2 H t) (w : timeH1 H t)
    (h : w.toFun =ᵐ[timeMeasure t] fun r => S (T (u r)))
    (s : Finset ι) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) t) (hb : b ∈ Icc (0 : ℝ) t) :
    ‖(spectralMassCurve e f μ w s).toFun b‖ ^ 2 -
      ‖(spectralMassCurve e f μ w s).toFun a‖ ^ 2 =
      2 * ∫ r in a..b,
        inner ℝ (spectralProjection e s (u r)) (w.deriv r) := by
  classical
  have hbase := timeH1.norm_sq_sub_norm_sq_eq_two_intervalIntegral
    (spectralMassCurve e f μ w s) ha hb
  rw [hbase, ← intervalIntegral.integral_const_mul (2 : ℝ)]
  apply intervalIntegral.integral_congr_ae
  have hsub : uIoc a b ⊆ Icc (0 : ℝ) t :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have hderiv : ∀ᵐ r ∂(volume.restrict (uIoc a b)),
      (spectralMassCurve e f μ w s).deriv r =
        spectralMassProjection e f μ s (w.deriv r) := by
    have h' := (spectralMassCurve_deriv e f μ w s).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [h'] with r hr
    simpa only [timeMeasure] using hr
  have hw : ∀ᵐ r ∂(volume.restrict (uIoc a b)),
      w.toFun r = S (T (u r)) := by
    have h' := h.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [h'] with r hr
    simpa only [timeMeasure] using hr
  filter_upwards [ae_imp_of_ae_restrict (hderiv.and hw)] with r hmem hr_mem
  have hd := (hmem hr_mem).1
  have hwt := (hmem hr_mem).2
  have hrIcc : r ∈ Icc (0 : ℝ) t := hsub hr_mem
  rw [spectralMassCurve_toFun e f μ w s hrIcc, hd,
    inner_spectralMassCurve_eq hST e f μ hμ hT u w s hwt]

omit [Countable ι] in
private lemma norm_sq_spectralMassCurve_le
    [Countable ι]
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    {t : ℝ} (u : timeL2 H t) (w : timeH1 H t)
    (h : w.toFun =ᵐ[timeMeasure t] fun r => S (T (u r)))
    (s : Finset ι) {τ r : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) t) (hr : r ∈ Icc (0 : ℝ) t) :
    ‖(spectralMassCurve e f μ w s).toFun r‖ ^ 2 ≤
      ‖(spectralMassCurve e f μ w s).toFun τ‖ ^ 2 +
        2 * ‖(spectralProjection e s).compLpL 2 (timeMeasure t) u‖ *
          ‖w.deriv‖ := by
  classical
  have henergy := spectralMassCurve_energy hST e f μ hμ hT u w h s hτ hr
  have hsub : uIoc τ r ⊆ Icc (0 : ℝ) t :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc hτ hr)
  have hcoe : ∀ᵐ x ∂(volume.restrict (uIoc τ r)),
      ((spectralProjection e s).compLpL 2 (timeMeasure t) u) x =
        spectralProjection e s (u x) := by
    have h' := (spectralProjection e s).coeFn_compLpL
      (p := 2) (μ := timeMeasure t) u
    have h'' := h'.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [h''] with x hx
    simpa only [timeMeasure, Function.comp_apply] using hx
  have hInt : (∫ x in τ..r,
        inner ℝ (spectralProjection e s (u x)) (w.deriv x)) =
      ∫ x in τ..r,
        inner ℝ (((spectralProjection e s).compLpL 2
          (timeMeasure t) u) x) (w.deriv x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hcoe] with x hxmem hx
    rw [← hxmem hx]
  rw [hInt] at henergy
  have hpair := abs_intervalIntegral_inner_le_norm
    ((spectralProjection e s).compLpL 2 (timeMeasure t) u) w.deriv hτ hr
  have hI : (∫ x in τ..r,
      inner ℝ (((spectralProjection e s).compLpL 2
        (timeMeasure t) u) x) (w.deriv x)) ≤
      |∫ x in τ..r,
        inner ℝ (((spectralProjection e s).compLpL 2
          (timeMeasure t) u) x) (w.deriv x)| := le_abs_self _
  nlinarith [hpair, hI]

private theorem finset_sum_le_tsum_compl
    {α : Type*} (f : α → ℝ)
    (hf : Summable f) (hfnn : ∀ i, 0 ≤ f i)
    (s d : Finset α) (hd : ∀ i ∈ d, i ∉ s) :
    ∑ i ∈ d, f i ≤ ∑' i : {x // x ∉ s}, f i := by
  classical
  let g : α → ℝ := fun i => if i ∉ s then f i else 0
  have hgnn : ∀ i, 0 ≤ g i := by
    intro i
    by_cases hi : i ∉ s
    · simp only [g, ite_eq_left hi]
      exact hfnn i
    · simp only [g, ite_eq_right hi]
      exact le_rfl
  have hgle : ∀ i, g i ≤ f i := by
    intro i
    by_cases hi : i ∉ s
    · simp only [g, ite_eq_left hi]
      exact le_rfl
    · simp only [g, ite_eq_right hi]
      exact hfnn i
  have hg : Summable g :=
    Summable.of_nonneg_of_le hgnn hgle hf
  calc
    ∑ i ∈ d, f i = ∑ i ∈ d, g i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [g, ite_eq_left (hd i hi)]
    _ ≤ ∑' i, g i := hg.sum_le_tsum d fun i hi => hgnn i
    _ = ∑' i, ({x | x ∉ s} : Set α).indicator f i := by
      apply tsum_congr
      intro i
      by_cases hi : i ∉ s
      · rw [show g i = f i by simp only [g, ite_eq_left hi],
          Set.indicator_of_mem (show i ∈ {x | x ∉ s} from hi)]
      · rw [show g i = 0 by simp only [g, ite_eq_right hi],
          Set.indicator_of_notMem (show i ∉ {x | x ∉ s} from hi)]
    _ = ∑' i : {x // x ∉ s}, f i :=
      (tsum_subtype {x | x ∉ s} f).symm

private lemma norm_sq_spectralMassCurve_le_tails
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    {t : ℝ} (u : timeL2 H t) (w : timeH1 H t)
    (h : w.toFun =ᵐ[timeMeasure t] fun r => S (T (u r)))
    (s d : Finset ι) (f₀ : L) {τ r : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) t) (hτeq : w.toFun τ = S f₀)
    (hd : ∀ i ∈ d, i ∉ s) (hr : r ∈ Icc (0 : ℝ) t) :
    ‖(spectralMassCurve e f μ w d).toFun r‖ ^ 2 ≤
      (∑' i : {x // x ∉ s}, (inner ℝ (f i) f₀) ^ 2) +
        2 * Real.sqrt (∑' i : {x // x ∉ s},
          ‖hilbertBasisTimeCoeff e u i‖ ^ 2) * ‖w.deriv‖ := by
  classical
  have hbase := norm_sq_spectralMassCurve_le hST e f μ hμ hT u w h d hτ hr
  have hinit : (spectralMassCurve e f μ w d).toFun τ =
      spectralMassProjection e f μ d (S f₀) := by
    rw [spectralMassCurve_toFun e f μ w d hτ, hτeq]
  have hbase_norm : ‖(spectralMassCurve e f μ w d).toFun τ‖ ^ 2 =
      ∑ i ∈ d, (inner ℝ (f i) f₀) ^ 2 := by
    rw [hinit, norm_sq_spectralMassProjection_S_eq hST e f μ hμ hT d f₀]
  have hfSummable : Summable fun i => (inner ℝ (f i) f₀) ^ 2 := by
    refine (f.orthonormal.inner_products_summable f₀).congr fun i => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hbase_tail : (∑ i ∈ d, (inner ℝ (f i) f₀) ^ 2) ≤
      ∑' i : {x // x ∉ s}, (inner ℝ (f i) f₀) ^ 2 :=
    finset_sum_le_tsum_compl _ hfSummable (fun i => sq_nonneg _) s d hd
  have huSummable := summable_norm_hilbertBasisTimeCoeff_sq e u
  have htime_tail : ‖(spectralProjection e d).compLpL 2
      (timeMeasure t) u‖ ^ 2 ≤
      ∑' i : {x // x ∉ s}, ‖hilbertBasisTimeCoeff e u i‖ ^ 2 := by
    rw [norm_sq_spectralProjection_compLpL]
    exact finset_sum_le_tsum_compl _ huSummable (fun i => sq_nonneg _) s d hd
  have htime_sqrt : ‖(spectralProjection e d).compLpL 2
      (timeMeasure t) u‖ ≤
      Real.sqrt (∑' i : {x // x ∉ s},
        ‖hilbertBasisTimeCoeff e u i‖ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt htime_tail
  calc
    ‖(spectralMassCurve e f μ w d).toFun r‖ ^ 2 ≤
        ‖(spectralMassCurve e f μ w d).toFun τ‖ ^ 2 +
          2 * ‖(spectralProjection e d).compLpL 2
            (timeMeasure t) u‖ * ‖w.deriv‖ := hbase
    _ = (∑ i ∈ d, (inner ℝ (f i) f₀) ^ 2) +
          2 * ‖(spectralProjection e d).compLpL 2
            (timeMeasure t) u‖ * ‖w.deriv‖ := by rw [hbase_norm]
    _ ≤ (∑' i : {x // x ∉ s}, (inner ℝ (f i) f₀) ^ 2) +
          2 * Real.sqrt (∑' i : {x // x ∉ s},
            ‖hilbertBasisTimeCoeff e u i‖ ^ 2) * ‖w.deriv‖ := by
      gcongr

omit [CompleteSpace H] in
private theorem intervalIntegrable_inner_timeL2
    [CompleteSpace H]
    {t : ℝ} (f g : timeL2 H t) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) t) (hb : b ∈ Icc (0 : ℝ) t) :
    IntervalIntegrable (fun r => inner ℝ (f r) (g r)) volume a b := by
  let ν : Measure ℝ := volume.restrict (uIoc a b)
  have hsub : uIoc a b ⊆ Icc (0 : ℝ) t :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have hν : ν ≤ timeMeasure t :=
    Measure.restrict_mono hsub le_rfl
  have hf : MemLp (fun r => f r) 2 ν :=
    (Lp.memLp f).mono_measure hν
  have hg : MemLp (fun r => g r) 2 ν :=
    (Lp.memLp g).mono_measure hν
  have hprod : Integrable (fun r => ‖f r‖ * ‖g r‖) ν := by
    change Integrable ((fun r => ‖f r‖) * fun r => ‖g r‖) ν
    exact hf.norm.integrable_mul hg.norm
  have hinner : Integrable (fun r => inner ℝ (f r) (g r)) ν := by
    refine hprod.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
    filter_upwards [] with r
    exact norm_inner_le_norm _ _
  rw [intervalIntegrable_iff]
  change Integrable (fun r => inner ℝ (f r) (g r))
    (volume.restrict (uIoc a b))
  simpa only [ν] using hinner

omit [Countable ι] in
private lemma tendsto_intervalIntegral_inner
    {t : ℝ} {w : timeH1 H t} {v : Finset ι → timeL2 H t} {vlim : timeL2 H t}
    (hv : Tendsto v atTop (𝓝 vlim)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) t) (hb : b ∈ Icc (0 : ℝ) t) :
    Tendsto (fun s => ∫ r in a..b, inner ℝ (v s r) (w.deriv r)) atTop
      (𝓝 (∫ r in a..b, inner ℝ (vlim r) (w.deriv r))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.1 hv
  have hbound : Tendsto (fun s => ‖v s - vlim‖ * ‖w.deriv‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using hnorm.mul_const ‖w.deriv‖
  refine squeeze_zero' (Eventually.of_forall fun s => dist_nonneg)
    (Eventually.of_forall fun s => ?_) hbound
  have hsub : uIoc a b ⊆ Icc (0 : ℝ) t :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have hsubcoe : ((v s - vlim : timeL2 H t) : ℝ → H) =ᵐ[
      volume.restrict (uIoc a b)] ((v s : ℝ → H) - vlim) := by
    exact (Lp.coeFn_sub (v s) vlim).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hdiff : (∫ r in a..b, inner ℝ (v s r) (w.deriv r)) -
      (∫ r in a..b, inner ℝ (vlim r) (w.deriv r)) =
      ∫ r in a..b, inner ℝ ((v s - vlim) r) (w.deriv r) := by
    rw [← intervalIntegral.integral_sub
      (intervalIntegrable_inner_timeL2 (v s) w.deriv ha hb)
      (intervalIntegrable_inner_timeL2 vlim w.deriv ha hb)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict hsubcoe] with r hmem hr
    rw [hmem hr, Pi.sub_apply, inner_sub_left]
  rw [dist_eq_norm, hdiff, Real.norm_eq_abs]
  exact abs_intervalIntegral_inner_le_norm (v s - vlim) w.deriv ha hb

omit [CompleteSpace H] [Countable ι] in
private lemma tendsto_spectralProjection
    [CompleteSpace H]
    (e : HilbertBasis ι ℝ H) (y : H) :
    Tendsto (fun s : Finset ι => spectralProjection e s y) atTop (𝓝 y) := by
  have h := e.hasSum_repr y
  change Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, e.repr y i • e i) atTop (𝓝 y) at h
  have h' : Tendsto (fun s : Finset ι =>
      ∑ i ∈ s, inner ℝ (e i) y • e i) atTop (𝓝 y) := by
    simpa only [e.repr_apply_apply] using h
  simpa only [spectralProjection_apply] using h'

omit [CompleteSpace H] [CompleteSpace L] [Countable ι] in
private lemma inner_spectralProjection_eq_norm_sq
    (e : HilbertBasis ι ℝ H) (s : Finset ι) (y : H) :
    inner ℝ (spectralProjection e s y) y =
      ‖spectralProjection e s y‖ ^ 2 := by
  classical
  rw [spectralProjection_apply, sum_inner]
  have hnorm : ‖∑ i ∈ s, inner ℝ (e i) y • e i‖ ^ 2 =
      ∑ i ∈ s, (inner ℝ (e i) y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, e.orthonormal.inner_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [starRingEnd_apply, star_trivial]
    ring
  rw [hnorm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left]
  ring

omit [CompleteSpace H] [Countable ι] in
private lemma inner_spectralProjection_compLpL_eq_norm_sq
    [CompleteSpace H]
    {t : ℝ} (e : HilbertBasis ι ℝ H) (s : Finset ι) (u : timeL2 H t) :
    inner ℝ ((spectralProjection e s).compLpL 2 (timeMeasure t) u) u =
      ‖(spectralProjection e s).compLpL 2 (timeMeasure t) u‖ ^ 2 := by
  rw [TimeSobolev.inner_def, TimeSobolev.norm_sq_eq_integral]
  apply integral_congr_ae
  have hproj := (spectralProjection e s).coeFn_compLpL
    (p := 2) (μ := timeMeasure t) u
  filter_upwards [hproj] with r hr
  rw [hr, inner_spectralProjection_eq_norm_sq]

omit [CompleteSpace H] [Countable ι] in
private lemma norm_sq_spectralProjection_compLpL_sub
    [CompleteSpace H] [Countable ι]
    {t : ℝ} (e : HilbertBasis ι ℝ H) (s : Finset ι) (u : timeL2 H t) :
    ‖(spectralProjection e s).compLpL 2 (timeMeasure t) u - u‖ ^ 2 =
      ‖u‖ ^ 2 -
        ∑ i ∈ s, ‖hilbertBasisTimeCoeff e u i‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_spectralProjection_compLpL_eq_norm_sq,
    norm_sq_spectralProjection_compLpL]
  ring

private lemma tendsto_spectralProjection_compLpL
    {t : ℝ} (e : HilbertBasis ι ℝ H) (u : timeL2 H t) :
    Tendsto (fun s : Finset ι =>
      (spectralProjection e s).compLpL 2 (timeMeasure t) u)
      atTop (𝓝 u) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum : Tendsto
      (fun s : Finset ι =>
        ∑ i ∈ s, ‖hilbertBasisTimeCoeff e u i‖ ^ 2)
      atTop (𝓝 (‖u‖ ^ 2)) := by
    have h := (summable_norm_hilbertBasisTimeCoeff_sq e u).hasSum
    change Tendsto
      (fun s : Finset ι =>
        ∑ i ∈ s, ‖hilbertBasisTimeCoeff e u i‖ ^ 2)
      atTop (𝓝 (∑' i,
        ‖hilbertBasisTimeCoeff e u i‖ ^ 2)) at h
    simpa only [← norm_sq_eq_tsum_norm_hilbertBasisTimeCoeff e u] using h
  have hsq : Tendsto
      (fun s : Finset ι =>
        ‖(spectralProjection e s).compLpL 2
          (timeMeasure t) u - u‖ ^ 2) atTop (𝓝 0) := by
    convert tendsto_const_nhds.sub hsum using 1
    · funext s
      exact norm_sq_spectralProjection_compLpL_sub e s u
    · ring_nf
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt

private lemma uniformCauchySeqOn_spectralMassCurve
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    {t : ℝ} (u : timeL2 H t) (w : timeH1 H t)
    (h : w.toFun =ᵐ[timeMeasure t] fun r => S (T (u r)))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) t) {f₀ : L}
    (hτeq : w.toFun τ = S f₀) :
    UniformCauchySeqOn
      (fun s : Finset ι => (spectralMassCurve e f μ w s).toFun)
      atTop (Icc (0 : ℝ) t) := by
  classical
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  let initialCoeff : ι → ℝ := fun i => (inner ℝ (f i) f₀) ^ 2
  let timeCoeff : ι → ℝ := fun i =>
    ‖hilbertBasisTimeCoeff e u i‖ ^ 2
  let initialTail : Finset ι → ℝ := fun s =>
    ∑' i : {x // x ∉ s}, initialCoeff i
  let timeTail : Finset ι → ℝ := fun s =>
    ∑' i : {x // x ∉ s}, timeCoeff i
  have hinitialTail : Tendsto initialTail atTop (𝓝 0) := by
    simpa only [initialTail] using
      (tendsto_tsum_compl_atTop_zero initialCoeff)
  have htimeTail : Tendsto timeTail atTop (𝓝 0) := by
    simpa only [timeTail] using
      (tendsto_tsum_compl_atTop_zero timeCoeff)
  have hboundTail : Tendsto
      (fun s => initialTail s +
        2 * Real.sqrt (timeTail s) * ‖w.deriv‖)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, zero_mul, add_zero] using
      hinitialTail.add ((htimeTail.sqrt.const_mul 2).mul_const ‖w.deriv‖)
  have hsmall : ∀ᶠ s in atTop,
      initialTail s + 2 * Real.sqrt (timeTail s) * ‖w.deriv‖ <
        (ε / 2) ^ 2 :=
    (tendsto_order.1 hboundTail).2 _ (sq_pos_of_pos (half_pos hε))
  rw [eventually_atTop] at hsmall
  obtain ⟨s, hs⟩ := hsmall
  refine ⟨s, ?_⟩
  intro m hm r hr x hx
  have hsmall_s := hs s le_rfl
  have htail (d : Finset ι) (hd : ∀ i ∈ d, i ∉ s) :
      ‖(spectralMassCurve e f μ w d).toFun x‖ < ε / 2 := by
    have hsq := norm_sq_spectralMassCurve_le_tails
      hST e f μ hμ hT u w h s d f₀ hτ hτeq hd hx
    have hsq' : ‖(spectralMassCurve e f μ w d).toFun x‖ ^ 2 <
        (ε / 2) ^ 2 := by
      refine hsq.trans_lt ?_
      simpa only [initialTail, timeTail, initialCoeff, timeCoeff] using hsmall_s
    exact (sq_lt_sq₀ (norm_nonneg _) (half_pos hε).le).mp hsq'
  have hmr :
      (spectralMassCurve e f μ w m).toFun x -
          (spectralMassCurve e f μ w r).toFun x =
        (spectralMassCurve e f μ w (m \ r)).toFun x -
          (spectralMassCurve e f μ w (r \ m)).toFun x := by
    rw [spectralMassCurve_toFun e f μ w m hx,
      spectralMassCurve_toFun e f μ w r hx,
      spectralMassCurve_toFun e f μ w (m \ r) hx,
      spectralMassCurve_toFun e f μ w (r \ m) hx]
    change (spectralMassProjection e f μ m -
        spectralMassProjection e f μ r) (w.toFun x) =
      (spectralMassProjection e f μ (m \ r) -
        spectralMassProjection e f μ (r \ m)) (w.toFun x)
    rw [spectralMassProjection_sub_eq e f μ m r]
  have hright : ‖(spectralMassCurve e f μ w (r \ m)).toFun x‖ < ε / 2 :=
    htail (r \ m) fun i hi hiS =>
      (Finset.mem_sdiff.mp hi).2 (hm hiS)
  have hleft : ‖(spectralMassCurve e f μ w (m \ r)).toFun x‖ < ε / 2 :=
    htail (m \ r) fun i hi hiS =>
      (Finset.mem_sdiff.mp hi).2 (hr hiS)
  rw [dist_eq_norm, hmr]
  calc
    ‖(spectralMassCurve e f μ w (m \ r)).toFun x -
        (spectralMassCurve e f μ w (r \ m)).toFun x‖ ≤
      ‖(spectralMassCurve e f μ w (m \ r)).toFun x‖ +
        ‖(spectralMassCurve e f μ w (r \ m)).toFun x‖ := norm_sub_le _ _
    _ < ε := lt_of_lt_of_eq (add_lt_add hleft hright) (add_halves ε)

private noncomputable def uniformCauchySeqOnLimit
    {ι α β : Type*} [Nonempty ι] [SemilatticeSup ι]
    [UniformSpace β] [CompleteSpace β] [Nonempty β]
    (F : ι → α → β) (s : Set α)
    (hF : UniformCauchySeqOn F atTop s) (x : α) : β := by
  let _ := Classical.propDecidable
  exact if hx : x ∈ s then
      Classical.choose (cauchySeq_tendsto_of_complete (hF.cauchySeq hx))
    else Classical.choice inferInstance

private theorem tendsto_uniformCauchySeqOnLimit
    {ι α β : Type*} [Nonempty ι] [SemilatticeSup ι]
    [UniformSpace β] [CompleteSpace β] [Nonempty β]
    {F : ι → α → β} {s : Set α}
    (hF : UniformCauchySeqOn F atTop s) {x : α} (hx : x ∈ s) :
    Tendsto (fun i => F i x) atTop
      (𝓝 (uniformCauchySeqOnLimit F s hF x)) := by
  rw [uniformCauchySeqOnLimit, dite_eq_left hx]
  exact Classical.choose_spec
    (cauchySeq_tendsto_of_complete (hF.cauchySeq hx))

private theorem tendstoUniformlyOn_uniformCauchySeqOnLimit
    {ι α β : Type*} [Nonempty ι] [SemilatticeSup ι]
    [UniformSpace β] [CompleteSpace β] [Nonempty β]
    {F : ι → α → β} {s : Set α}
    (hF : UniformCauchySeqOn F atTop s) :
    TendstoUniformlyOn F (uniformCauchySeqOnLimit F s hF) atTop s :=
  hF.tendstoUniformlyOn_of_tendsto fun x hx =>
    tendsto_uniformCauchySeqOnLimit hF (x := x) hx

theorem exists_continuous_representative_of_timeH1_of_ae_eq
    {S : L →L[ℝ] H} {T : H →L[ℝ] L}
    (hST : ∀ (x : L) (y : H), inner ℝ (S x) y = inner ℝ (T y) x)
    (e : HilbertBasis ι ℝ H) (f : HilbertBasis ι ℝ L)
    (μ : ι → ℝ) (hμ : ∀ i, 0 < μ i)
    (hT : ∀ i, T (e i) = Real.sqrt (μ i) • f i)
    {t : ℝ} (ht : 0 < t) (u : timeL2 H t) (w : timeH1 H t)
    (h : w.toFun =ᵐ[timeMeasure t] fun r => S (T (u r))) :
    ∃ U : ℝ → L,
      TendstoUniformlyOn
        (fun s : Finset ι => fun r =>
          ∑ i ∈ s, ((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) (w.toFun r)) • f i)
        U atTop (Icc (0 : ℝ) t) ∧
      ContinuousOn U (Icc (0 : ℝ) t) ∧
      U =ᵐ[timeMeasure t] (fun r => T (u r)) ∧
      (∀ a b, a ∈ Icc (0 : ℝ) t → b ∈ Icc (0 : ℝ) t →
        ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
          2 * ∫ r in a..b, inner ℝ (u r) (w.deriv r)) ∧
      (∀ τ ∈ Icc (0 : ℝ) t, ∀ f₀ : L, w.toFun τ = S f₀ → U τ = f₀) := by
  classical
  have hae : ∀ᵐ r ∂(timeMeasure t), w.toFun r = S (T (u r)) := h
  have hmem : ∀ᵐ r ∂(timeMeasure t), r ∈ Icc (0 : ℝ) t :=
    ae_restrict_mem measurableSet_Icc
  have hne : (ae (timeMeasure t)).NeBot :=
    ae_neBot.mpr (timeMeasure_ne_zero ht)
  obtain ⟨τ, hτh, hτmem⟩ := (hae.and hmem).exists
  let f₀ : L := T (u τ)
  have hτS : w.toFun τ = S f₀ := hτh
  have hUC := uniformCauchySeqOn_spectralMassCurve
    hST e f μ hμ hT u w h hτmem hτS
  let F : Finset ι → ℝ → L := fun s => (spectralMassCurve e f μ w s).toFun
  let U : ℝ → L := uniformCauchySeqOnLimit F (Icc (0 : ℝ) t) hUC
  have hFU : TendstoUniformlyOn F U atTop (Icc (0 : ℝ) t) :=
    tendstoUniformlyOn_uniformCauchySeqOnLimit hUC
  have hcurve_eq (s : Finset ι) : Set.EqOn (F s)
      (fun r => ∑ i ∈ s,
        ((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) (w.toFun r)) • f i)
      (Icc (0 : ℝ) t) := by
    intro r hr
    dsimp only [F]
    rw [spectralMassCurve_toFun e f μ w s hr, spectralMassProjection_apply]
  have hU : TendstoUniformlyOn
      (fun s : Finset ι => fun r =>
        ∑ i ∈ s,
          ((Real.sqrt (μ i))⁻¹ * inner ℝ (e i) (w.toFun r)) • f i)
      U atTop (Icc (0 : ℝ) t) :=
    hFU.congr (Eventually.of_forall hcurve_eq)
  have hUcont : ContinuousOn U (Icc (0 : ℝ) t) :=
    hFU.continuousOn ((Eventually.of_forall fun s =>
      (spectralMassCurve e f μ w s).continuousOn_toFun).frequently)
  have hSTe : ∀ i, S (T (e i)) = μ i • e i :=
    fun i => S_T_e_eq hST e f μ hμ hT i
  have hUae : U =ᵐ[timeMeasure t] (fun r => T (u r)) := by
    filter_upwards [hae, hmem] with r hwr hrIcc
    have hlim1 : Tendsto (fun s : Finset ι => F s r) atTop (𝓝 (U r)) :=
      hFU.tendsto_at hrIcc
    have hlim2 : Tendsto (fun s : Finset ι => F s r) atTop (𝓝 (T (u r))) := by
      have hWeq (s : Finset ι) : F s r = T (spectralProjection e s (u r)) := by
        dsimp only [F]
        rw [spectralMassCurve_toFun e f μ w s hrIcc, hwr,
          spectralMassProjection_S_T_eq hST e f μ hμ hT hSTe s (u r)]
      have hproj : Tendsto (fun s : Finset ι =>
          T (spectralProjection e s (u r))) atTop (𝓝 (T (u r))) :=
        (T.continuous.tendsto (u r)).comp (tendsto_spectralProjection e (u r))
      exact hproj.congr' (Eventually.of_forall fun s => (hWeq s).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  have henergy : ∀ a b, a ∈ Icc (0 : ℝ) t → b ∈ Icc (0 : ℝ) t →
      ‖U b‖ ^ 2 - ‖U a‖ ^ 2 =
        2 * ∫ r in a..b, inner ℝ (u r) (w.deriv r) := by
    intro a b ha hb
    let u_s : Finset ι → timeL2 H t := fun s =>
      (spectralProjection e s).compLpL 2 (timeMeasure t) u
    have hpartial (s : Finset ι) :
        ‖F s b‖ ^ 2 - ‖F s a‖ ^ 2 =
          2 * ∫ r in a..b, inner ℝ (u_s s r) (w.deriv r) := by
      dsimp only [F, u_s]
      rw [spectralMassCurve_energy hST e f μ hμ hT u w h s ha hb]
      congr 1
      have hsub : uIoc a b ⊆ Icc (0 : ℝ) t :=
        uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
      have hcoe : ∀ᵐ r ∂(volume.restrict (uIoc a b)),
          u_s s r = spectralProjection e s (u r) := by
        dsimp only [u_s]
        have h' := (spectralProjection e s).coeFn_compLpL
          (p := 2) (μ := timeMeasure t) u
        have h'' := h'.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
        filter_upwards [h''] with r hr
        simpa only [timeMeasure, Function.comp_apply] using hr
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae_imp_of_ae_restrict hcoe] with r hmem' hr
      rw [hmem' hr]
    have hleft : Tendsto
        (fun s : Finset ι => ‖F s b‖ ^ 2 - ‖F s a‖ ^ 2) atTop
        (𝓝 (‖U b‖ ^ 2 - ‖U a‖ ^ 2)) :=
      ((hFU.tendsto_at hb).norm.pow 2).sub
        ((hFU.tendsto_at ha).norm.pow 2)
    have hright : Tendsto
        (fun s : Finset ι =>
          2 * ∫ r in a..b, inner ℝ (u_s s r) (w.deriv r)) atTop
        (𝓝 (2 * ∫ r in a..b, inner ℝ (u r) (w.deriv r))) :=
      (tendsto_intervalIntegral_inner (w := w) (v := u_s) (vlim := u)
        (tendsto_spectralProjection_compLpL e u) ha hb).const_mul 2
    exact tendsto_nhds_unique hleft
      (hright.congr' (Eventually.of_forall fun s => (hpartial s).symm))
  have hinit : ∀ τ ∈ Icc (0 : ℝ) t, ∀ f₀ : L, w.toFun τ = S f₀ → U τ = f₀ := by
    intro τ hτ f₀ hτeq
    have hlim1 : Tendsto (fun s : Finset ι => F s τ) atTop (𝓝 (U τ)) :=
      hFU.tendsto_at hτ
    have hlim2 : Tendsto (fun s : Finset ι => F s τ) atTop (𝓝 f₀) := by
      have hWτ (s : Finset ι) : F s τ =
          ∑ i ∈ s, inner ℝ (f i) f₀ • f i := by
        dsimp only [F]
        rw [spectralMassCurve_toFun e f μ w s hτ, hτeq,
          spectralMassProjection_S_eq hST e f μ hμ hT s f₀]
      have hsum : Tendsto (fun s : Finset ι =>
          ∑ i ∈ s, inner ℝ (f i) f₀ • f i) atTop (𝓝 f₀) := by
        have h := f.hasSum_repr f₀
        change Tendsto (fun s : Finset ι =>
            ∑ i ∈ s, f.repr f₀ i • f i) atTop (𝓝 f₀) at h
        simpa only [f.repr_apply_apply] using h
      exact hsum.congr' (Eventually.of_forall fun s => (hWτ s).symm)
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨U, hU, hUcont, hUae, henergy, hinit⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

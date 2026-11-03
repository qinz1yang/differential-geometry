module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open scoped BigOperators

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

theorem LinearMap.IsSymmetric.re_trace_sq_le_finrank_mul_re_trace_comp
    {A : V →ₗ[𝕜] V} (hA : A.IsSymmetric) :
    (RCLike.re (LinearMap.trace 𝕜 V A)) ^ 2 ≤ (Module.finrank 𝕜 V : ℝ) * RCLike.re (LinearMap.trace 𝕜 V (A.comp A)) := by
  let b := hA.eigenvectorBasis (show Module.finrank 𝕜 V = Module.finrank 𝕜 V from rfl)
  let d := hA.eigenvalues (show Module.finrank 𝕜 V = Module.finrank 𝕜 V from rfl)
  have hd : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal (fun i => (d i : 𝕜)) :=
    hA.toMatrix_eigenvectorBasis rfl
  have hsq : LinearMap.toMatrix b.toBasis b.toBasis (A.comp A) =
      Matrix.diagonal (fun i => (d i : 𝕜) ^ 2) := by
    rw [LinearMap.toMatrix_comp b.toBasis b.toBasis b.toBasis, hd,
      Matrix.diagonal_mul_diagonal]
    simp only [pow_two]
  have htr : LinearMap.trace 𝕜 V A = ∑ i, (d i : 𝕜) := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, hd, Matrix.trace_diagonal]
  have htrsq : LinearMap.trace 𝕜 V (A.comp A) = ∑ i, (d i : 𝕜) ^ 2 := by
    rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis, hsq, Matrix.trace_diagonal]
  rw [htr, htrsq]
  simp only [map_sum, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  simpa only [Finset.card_univ, Fintype.card_fin] using sq_sum_le_card_mul_sum_sq
    (s := Finset.univ) (f := d)

theorem LinearMap.IsSymmetric.trace_sq_le_finrank_mul_trace_comp
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric) :
    (LinearMap.trace ℝ V A) ^ 2 ≤ (Module.finrank ℝ V : ℝ) * LinearMap.trace ℝ V (A.comp A) := by
  exact hA.re_trace_sq_le_finrank_mul_re_trace_comp

namespace LinearMap

theorem abs_trace_le_of_norm_le_mul_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) {c : ℝ} (_hc : 0 ≤ c)
    (hA : ∀ v, ‖A v‖ ≤ c * ‖v‖) :
    |LinearMap.trace ℝ E A| ≤ (Module.finrank ℝ E : ℝ) * c := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have htrace : LinearMap.trace ℝ E A = ∑ i, inner ℝ (b i) (A (b i)) := by
    rw [LinearMap.trace_eq_sum_inner A b]
  rw [htrace]
  calc
    |∑ i, inner ℝ (b i) (A (b i))| ≤
        ∑ i, |inner ℝ (b i) (A (b i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖b i‖ * ‖A (b i)‖ :=
        Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have h2 : ‖A (b i)‖ ≤ c := by
          simpa [hbi] using hA (b i)
        simpa [hbi] using h2
    _ = (Module.finrank ℝ E : ℝ) * c := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]

theorem abs_trace_le_of_sqrt_apply_le_mul_sqrt_apply
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hb_symm : ∀ x y, b x y = b y x)
    (hb_pos : ∀ x, x ≠ 0 → 0 < b x x)
    (A : E →ₗ[ℝ] E) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ v, Real.sqrt (b (A v) (A v)) ≤ c * Real.sqrt (b v v)) :
    |LinearMap.trace ℝ E A| ≤ (Module.finrank ℝ E : ℝ) * c := by
  let core : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => b x y
      conj_inner_symm := by
        intro x y
        rw [hb_symm y x]
        simp
      re_inner_nonneg := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hb_pos x hx).le
      add_left := by
        intro x y z
        change b (x + y) z = b x z + b y z
        rw [map_add]
        rfl
      smul_left := by
        intro x y r
        change b (r • x) y = r * b x y
        rw [map_smul]
        rfl
      definite := by
        intro x hx
        by_contra h
        exact (ne_of_gt (hb_pos x h)) hx }
  let : NormedAddCommGroup E := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ E := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y, inner ℝ x y = b x y := fun x y => rfl
  have hA' : ∀ v, ‖A v‖ ≤ c * ‖v‖ := by
    intro v
    rw [norm_eq_sqrt_real_inner (A v), norm_eq_sqrt_real_inner v, hinner, hinner]
    exact hA v
  exact abs_trace_le_of_norm_le_mul_norm A hc hA'

end LinearMap

namespace DifferentialGeometry.Analysis.InnerProductSpace

open scoped BigOperators

noncomputable def bilinTrace
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (H : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ V), H (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V i)

private theorem bilinTrace_eq_trace_riesz
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (H : V →L[ℝ] V →L[ℝ] ℝ) :
    bilinTrace H =
      LinearMap.trace ℝ V (InnerProductSpace.continuousLinearMapOfBilin H).toLinearMap := by
  classical
  rw [bilinTrace, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ V)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  exact (InnerProductSpace.continuousLinearMapOfBilin_apply (B := H)
    (v := stdOrthonormalBasis ℝ V i) (w := stdOrthonormalBasis ℝ V i)).symm

theorem bilinTrace_eq_sum_of_orthonormal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι]
    (H : V →L[ℝ] V →L[ℝ] ℝ) (b : OrthonormalBasis ι ℝ V) :
    bilinTrace H = ∑ i, H (b i) (b i) := by
  rw [bilinTrace_eq_trace_riesz H, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply (B := H)
    (v := b i) (w := b i)

private theorem trace_inv_gram_mul_eq_sum_orthonormal
    {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module ℝ F]
    (gb φ : LinearMap.BilinForm ℝ F) (u e : ι → F)
    (hspan : ∀ k, e k ∈ Submodule.span ℝ (Set.range u))
    (hON : ∀ k l, gb (e k) (e l) = if k = l then 1 else 0) :
    Matrix.trace ((Matrix.of fun i j => gb (u i) (u j))⁻¹ *
      Matrix.of fun i j => φ (u i) (u j)) =
      ∑ k, φ (e k) (e k) := by
  classical
  choose C hC using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan k)
  let C' : Matrix ι ι ℝ := Matrix.of C
  let G : Matrix ι ι ℝ := Matrix.of fun i j => gb (u i) (u j)
  have hCGC : C' * (G * C'.transpose) = 1 := by
    ext k l
    have h := hON k l
    rw [← hC k, ← hC l] at h
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [Matrix.one_apply, ← h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, C', G,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : G * C'.transpose * C' = 1 := mul_eq_one_comm.mp hCGC
  have hinv : G⁻¹ = C'.transpose * C' :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.mul_assoc]; exact h1)
  rw [hinv, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hC k]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [C']
  simp only [Matrix.of_apply]
  ring

private theorem sum_apply_self_eq_of_orthonormal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : ι → V) (e' : κ → V)
    (heON : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0)
    (he'ON : ∀ k l, inner ℝ (e' k) (e' l) = if k = l then 1 else 0)
    (hespan : Submodule.span ℝ (Set.range e) = ⊤)
    (he'span : Submodule.span ℝ (Set.range e') = ⊤) :
    (∑ i, H (e i) (e i)) = ∑ k, H (e' k) (e' k) := by
  classical
  have hONe : Orthonormal ℝ e := orthonormal_iff_ite.mpr heON
  have hONe' : Orthonormal ℝ e' := orthonormal_iff_ite.mpr he'ON
  have hcardι : Fintype.card ι = Module.finrank ℝ V := by
    rw [← finrank_span_eq_card hONe.linearIndependent, hespan]
    simp
  have hcardκ : Fintype.card κ = Module.finrank ℝ V := by
    rw [← finrank_span_eq_card hONe'.linearIndependent, he'span]
    simp
  let eqv : κ ≃ ι := Fintype.equivOfCardEq (hcardκ.trans hcardι.symm)
  let e'' : ι → V := fun i => e' (eqv.symm i)
  have he''ON : ∀ i j, inner ℝ (e'' i) (e'' j) = if i = j then 1 else 0 := by
    intro i j
    rw [show e'' i = e' (eqv.symm i) from rfl, show e'' j = e' (eqv.symm j) from rfl,
      he'ON (eqv.symm i) (eqv.symm j)]
    simp [eqv.symm.injective.eq_iff]
  have hspan'' : ∀ k, e'' k ∈ Submodule.span ℝ (Set.range e) := by
    intro k
    rw [hespan]
    exact Submodule.mem_top
  have h := trace_inv_gram_mul_eq_sum_orthonormal
    (gb := innerₗ V) (φ := H) e e'' hspan'' he''ON
  have hG : (Matrix.of fun i j => (innerₗ V) (e i) (e j)) = 1 := by
    ext i j
    simpa [Matrix.one_apply] using heON i j
  rw [hG] at h
  have hleft : (∑ i, H (e i) (e i)) = ∑ i, H (e'' i) (e'' i) := by
    simpa [Matrix.trace] using h
  calc
    (∑ i, H (e i) (e i)) = ∑ i, H (e'' i) (e'' i) := hleft
    _ = ∑ k, H (e' k) (e' k) := by
        simpa [e''] using eqv.symm.sum_comp (fun k => H (e' k) (e' k))

theorem sum_apply_self_eq_line_add_orthogonalBasis
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hb_symm : ∀ x y, b x y = b y x)
    (hb_pos : ∀ x, x ≠ 0 → 0 < b x x)
    (z : V) (hz : z ≠ 0) (v : κ → V)
    (hLI : LinearIndependent ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) =
      LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {z}))
    (H : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (e : ι → V)
    (heON : ∀ i j, b (e i) (e j) = if i = j then 1 else 0)
    (hespan : Submodule.span ℝ (Set.range e) = ⊤) :
    (∑ i, H (e i) (e i)) = (b z z)⁻¹ * H z z +
      Matrix.trace ((Matrix.of fun a c => b (v a) (v c))⁻¹ *
        Matrix.of fun a c => H (v a) (v c)) := by
  classical
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun x y => b x y
      conj_inner_symm := by
        intro x y
        rw [hb_symm y x]
        simp
      re_inner_nonneg := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · exact (hb_pos x hx).le
      add_left := by
        intro x y z
        change b (x + y) z = b x z + b y z
        rw [map_add]
        rfl
      smul_left := by
        intro x y r
        change b (r • x) y = r * b x y
        rw [map_smul]
        rfl
      definite := by
        intro x hx
        by_contra h
        exact (ne_of_gt (hb_pos x h)) hx }
  let : NormedAddCommGroup V := core.toNormedAddCommGroup
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hinner : ∀ x y, inner ℝ x y = b x y := fun x y => rfl
  let W : Submodule ℝ V := LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {z})
  let u : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let e0 : V := (Real.sqrt (b z z))⁻¹ • z
  have hbzz_pos : 0 < b z z := hb_pos z hz
  have hsqrt_pos : 0 < Real.sqrt (b z z) := Real.sqrt_pos.mpr hbzz_pos
  have he0 : b e0 e0 = 1 := by
    have hc : ((Real.sqrt (b z z))⁻¹) ^ 2 * b z z = 1 := by
      rw [inv_pow, Real.sq_sqrt hbzz_pos.le]
      field_simp [hbzz_pos.ne']
    simpa [e0, map_smul, smul_apply, smul_eq_mul, pow_two, mul_assoc] using hc
  have hzperp (i : Fin (Module.finrank ℝ W)) : b z (u i : V) = 0 := by
    exact (LinearMap.BilinForm.mem_orthogonal_iff (B := b)
      (N := Submodule.span ℝ {z}) (m := (u i : V))).mp (u i).property
      z (Submodule.mem_span_singleton_self z)
  have he0u (i : Fin (Module.finrank ℝ W)) : b e0 (u i : V) = 0 := by
    rw [show e0 = (Real.sqrt (b z z))⁻¹ • z from rfl, map_smul, LinearMap.smul_apply,
      hzperp i, smul_zero]
  have huON (i j : Fin (Module.finrank ℝ W)) :
      b (u i : V) (u j : V) = if i = j then 1 else 0 := by
    rw [← hinner, ← Submodule.coe_inner]
    exact (orthonormal_iff_ite.mp u.orthonormal) i j
  let e' : Option (Fin (Module.finrank ℝ W)) → V :=
    fun o => Option.rec e0 (fun i => (u i : V)) o
  have he'ON : ∀ o p, b (e' o) (e' p) = if o = p then 1 else 0 := by
    intro o p
    cases o with
    | none =>
        cases p with
        | none => simpa [e'] using he0
        | some j => simpa [e'] using he0u j
    | some i =>
        cases p with
        | none =>
            simpa [e', hb_symm (u i : V) e0] using he0u i
        | some j => simpa [e'] using huON i j
  have hb_nondegen : b.Nondegenerate := by
    constructor
    · intro x hx
      by_contra h
      exact (ne_of_gt (hb_pos x h)) (hx x)
    · intro y hy
      by_contra h
      exact (ne_of_gt (hb_pos y h)) (hy y)
  have hWdim : Module.finrank ℝ W + 1 = Module.finrank ℝ V := by
    have hrank := LinearMap.BilinForm.finrank_orthogonal (B := b) hb_nondegen
      (Submodule.span ℝ {z})
    rw [finrank_span_singleton hz] at hrank
    change Module.finrank ℝ W = Module.finrank ℝ V - 1 at hrank
    have hVpos : 0 < Module.finrank ℝ V :=
      Module.finrank_pos_iff.mpr ⟨z, ⟨0, hz⟩⟩
    omega
  have hcard' : Fintype.card (Option (Fin (Module.finrank ℝ W))) = Module.finrank ℝ V := by
    simp [Fintype.card_option, hWdim]
  have hONe' : Orthonormal ℝ e' := by
    rw [orthonormal_iff_ite]
    exact he'ON
  have he'span : Submodule.span ℝ (Set.range e') = ⊤ :=
    hONe'.linearIndependent.span_eq_top_of_card_eq_finrank' hcard'
  have heON' : ∀ i j, inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    rw [hinner]
    exact heON i j
  have he'ON' : ∀ o p, inner ℝ (e' o) (e' p) = if o = p then 1 else 0 := by
    intro o p
    rw [hinner]
    exact he'ON o p
  have hsum_eq : (∑ i, H (e i) (e i)) = ∑ o, H (e' o) (e' o) :=
    sum_apply_self_eq_of_orthonormal H e e' heON' he'ON' hespan he'span
  have hoption : (∑ o, H (e' o) (e' o)) =
      H e0 e0 + ∑ i, H (u i : V) (u i : V) := by
    rw [Fintype.sum_option]
  have hH0 : H e0 e0 = (b z z)⁻¹ * H z z := by
    have hc : ((Real.sqrt (b z z))⁻¹) ^ 2 * b z z = 1 := by
      rw [inv_pow, Real.sq_sqrt hbzz_pos.le]
      field_simp [hbzz_pos.ne']
    have hcc : ((Real.sqrt (b z z))⁻¹) ^ 2 = (b z z)⁻¹ := by
      field_simp [hbzz_pos.ne'] at hc ⊢
      linarith
    simp only [e0, map_smul]
    rw [LinearMap.smul_apply]
    simp only [smul_eq_mul]
    rw [show ((Real.sqrt (b z z))⁻¹ * ((Real.sqrt (b z z))⁻¹ * H z z)) =
        (((Real.sqrt (b z z))⁻¹) ^ 2) * H z z by ring, hcc]
  have hcardκ : Fintype.card κ = Module.finrank ℝ W := by
    rw [← finrank_span_eq_card hLI, hspan]
  let eqvW : κ ≃ Fin (Module.finrank ℝ W) :=
    Fintype.equivOfCardEq (by simpa using hcardκ)
  let u' : κ → V := fun k => (u (eqvW k) : V)
  have hu'ON : ∀ k l, b (u' k) (u' l) = if k = l then 1 else 0 := by
    intro k l
    rw [show u' k = (u (eqvW k) : V) from rfl,
      show u' l = (u (eqvW l) : V) from rfl, huON (eqvW k) (eqvW l)]
    simp [eqvW.injective.eq_iff]
  have hWsum' : (∑ k, H (u' k) (u' k)) =
      Matrix.trace ((Matrix.of fun a c => b (v a) (v c))⁻¹ *
        Matrix.of fun a c => H (v a) (v c)) := by
    have h := trace_inv_gram_mul_eq_sum_orthonormal
      (gb := b) (φ := H) v u'
      (by
        intro k
        rw [hspan]
        exact (u (eqvW k)).property)
      (by
        intro k l
        exact hu'ON k l)
    simpa using h.symm
  have hWsum : (∑ i, H (u i : V) (u i : V)) = ∑ k, H (u' k) (u' k) := by
    simpa [u'] using (eqvW.sum_comp (fun i => H (u i : V) (u i : V))).symm
  calc
    (∑ i, H (e i) (e i)) = ∑ o, H (e' o) (e' o) := hsum_eq
    _ = H e0 e0 + ∑ i, H (u i : V) (u i : V) := hoption
    _ = (b z z)⁻¹ * H z z +
        Matrix.trace ((Matrix.of fun a c => b (v a) (v c))⁻¹ *
          Matrix.of fun a c => H (v a) (v c)) := by
        rw [hH0, hWsum, hWsum']

theorem metricTrace_eq_line_add_orthogonalBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : V) (hz : z ≠ 0) (v : ι → V)
    (hLI : LinearIndependent ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (Submodule.span ℝ {z})ᗮ)
    (H : V →L[ℝ] V →L[ℝ] ℝ) :
    bilinTrace H = (inner ℝ z z)⁻¹ * H z z +
      Matrix.trace ((Matrix.of fun a b => inner ℝ (v a) (v b))⁻¹ *
        Matrix.of fun a b => H (v a) (v b)) := by
  classical
  have heON : ∀ i j,
      inner ℝ (stdOrthonormalBasis ℝ V i) (stdOrthonormalBasis ℝ V j) =
        if i = j then 1 else 0 := by
    intro i j
    exact (orthonormal_iff_ite.mp (stdOrthonormalBasis ℝ V).orthonormal) i j
  have h := sum_apply_self_eq_line_add_orthogonalBasis
    (b := innerₗ V) (fun x y => real_inner_comm y x)
    (fun x hx => real_inner_self_pos.mpr hx) (H := H.toBilinForm) (z := z) hz v hLI
    (by
      rw [hspan]
      ext x
      simp [Submodule.mem_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff,
        innerₗ_apply_apply])
    (stdOrthonormalBasis ℝ V) heON (stdOrthonormalBasis ℝ V).toBasis.span_eq
  simpa [bilinTrace, ContinuousLinearMap.toBilinForm_apply, innerₗ_apply_apply] using h

end DifferentialGeometry.Analysis.InnerProductSpace

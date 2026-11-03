module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace LinearMap.BilinForm

theorem det_gram_eq_sq_mul_det_toMatrix
    {R V i : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype i] [DecidableEq i] (B : LinearMap.BilinForm R V) (b : Module.Basis i R V)
    (v : i → V) :
    (Matrix.of fun i j => B (v i) (v j)).det = b.det v ^ 2 * (toMatrix b B).det := by
  let L := b.constr R v
  have hgram : Matrix.of (fun i j => B (v i) (v j)) = toMatrix b (B.comp L L) := by
    ext i j
    simp only [Matrix.of_apply, toMatrix_apply, LinearMap.BilinForm.comp_apply, L,
      Module.Basis.constr_basis]
  rw [hgram, B.toMatrix_comp b b, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hmat : LinearMap.toMatrix b b L = b.toMatrix v := by
    ext i j
    simp [L, LinearMap.toMatrix_apply, Module.Basis.toMatrix_apply]
  rw [hmat, Module.Basis.det_apply]
  ring

theorem det_toMatrix_basis_change
    {R E i : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Fintype i] [DecidableEq i] (B : LinearMap.BilinForm R E) (b c : Module.Basis i R E) :
    (toMatrix c B).det = b.det c ^ 2 * (toMatrix b B).det := by
  have h : toMatrix c B = Matrix.of (fun i j => B (c i) (c j)) := by
    ext i j
    exact toMatrix_apply c B i j
  rw [h]
  exact B.det_gram_eq_sq_mul_det_toMatrix b c

theorem det_gram_cons_eq_mul_of_orthogonal
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {n : Nat} (B : LinearMap.BilinForm R V) (e : V) (v : Fin n → V) (c : Fin n → R)
    (horth : ∀ i, B ((∑ j, c j • v j) - e) (v i) = 0) :
    (Matrix.of fun i j : Fin (n + 1) =>
      B (Fin.cons (α := fun _ => V) e v i) (Fin.cons (α := fun _ => V) e v j)).det =
      B ((∑ j, c j • v j) - e) ((∑ j, c j • v j) - e) *
        (Matrix.of fun i j => B (v i) (v j)).det := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => B (Fin.cons (α := fun _ => V) e v i) (Fin.cons (α := fun _ => V) e v j)
  let w := (∑ j, c j • v j) - e
  have hrow : (fun j => B w (Fin.cons (α := fun _ => V) e v j)) =
      fun j => ∑ i, Fin.cons (α := fun _ => R) (-1) c i • A i j := by
    funext j
    simp only [w, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, A, Matrix.of_apply,
      neg_smul, one_smul]
    rw [sub_eq_add_neg, add_comm]
  have hdet : (A.updateRow 0 (fun j => B w (Fin.cons (α := fun _ => V) e v j))).det = -A.det := by
    rw [hrow]
    convert Matrix.det_updateRow_sum A 0 (Fin.cons (α := fun _ => R) (-1) c) using 1
    · congr 2
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply]
    · simp
  have hwe : B w e = -B w w := by
    have hww : B w w = -B w e := by
      change B w ((∑ j, c j • v j) - e) = _
      rw [map_sub, map_sum]
      simp only [map_smul, smul_eq_mul, show ∀ i, B w (v i) = 0 from horth,
        mul_zero, Finset.sum_const_zero, zero_sub]
    rw [hww, neg_neg]
  have hexpand : (A.updateRow 0 (fun j => B w (Fin.cons (α := fun _ => V) e v j))).det =
      -B w w * (Matrix.of fun i j => B (v i) (v j)).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have htail : (A.updateRow 0 (fun j => B w (Fin.cons (α := fun _ => V) e v j))).submatrix
        Fin.succ (Fin.succAbove 0) = Matrix.of fun i j => B (v i) (v j) := by
      ext i j
      simp [A]
    simp only [Matrix.updateRow_self, Fin.cons_zero, Fin.cons_succ, hwe,
      show ∀ i, B w (v i) = 0 from horth,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rw [htail]
  rw [hdet] at hexpand
  exact neg_injective (by simpa only [neg_mul] using hexpand)


theorem abs_apply_le_of_quadratic_bound
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B h : LinearMap.BilinForm ℝ V) (hB : LinearMap.BilinForm.IsSymm B)
    (hh : LinearMap.BilinForm.IsSymm h)
    {c : ℝ} (hq : ∀ w, |B w w| ≤ c * h w w)
    {a b : V} (haa : h a a = 1) (hbb : h b b = 1) (hab : h a b = 0) :
    |B a b| ≤ c := by
  have hba : h b a = 0 := by rw [hh.eq b a, hab]
  have hp : h (a + b) (a + b) = 2 := by
    calc
      h (a + b) (a + b) = h a (a + b) + h b (a + b) := by
        rw [show h (a + b) = h a + h b from map_add h a b]
        change (h a) (a + b) + (h b) (a + b) = _
        rfl
      _ = (h a a + h a b) + (h b a + h b b) := by rw [map_add (h a), map_add (h b)]
      _ = 2 := by rw [hh.eq b a, haa, hbb, hab]; norm_num
  have hm : h (a - b) (a - b) = 2 := by
    calc
      h (a - b) (a - b) = h a (a - b) - h b (a - b) := by
        rw [show h (a - b) = h a - h b from map_sub h a b]
        change (h a) (a - b) - (h b) (a - b) = _
        rfl
      _ = (h a a - h a b) - (h b a - h b b) := by rw [map_sub (h a), map_sub (h b)]
      _ = 2 := by rw [hh.eq b a, haa, hbb, hab]; ring
  have bp : B (a + b) (a + b) = B a a + 2 * B a b + B b b := by
    calc
      B (a + b) (a + b) = B a (a + b) + B b (a + b) := by
        rw [show B (a + b) = B a + B b from map_add B a b]
        change (B a) (a + b) + (B b) (a + b) = _
        rfl
      _ = (B a a + B a b) + (B b a + B b b) := by rw [map_add (B a), map_add (B b)]
      _ = B a a + 2 * B a b + B b b := by rw [hB.eq b a]; ring
  have bm : B (a - b) (a - b) = B a a - 2 * B a b + B b b := by
    calc
      B (a - b) (a - b) = B a (a - b) - B b (a - b) := by
        rw [show B (a - b) = B a - B b from map_sub B a b]
        change (B a) (a - b) - (B b) (a - b) = _
        rfl
      _ = (B a a - B a b) - (B b a - B b b) := by rw [map_sub (B a), map_sub (B b)]
      _ = B a a - 2 * B a b + B b b := by rw [hB.eq b a]; ring
  have h1 := hq (a + b)
  have h2 := hq (a - b)
  have h3 := hq a
  have h4 := hq b
  rw [hp, bp] at h1
  rw [hm, bm] at h2
  rw [haa] at h3
  rw [hbb] at h4
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem sum_sq_le_card_sq_of_quadratic_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    {c : ℝ} (hc : 0 ≤ c) (hq : ∀ v, |B v v| ≤ c * inner ℝ v v)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) :
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) ≤
      ((Module.finrank ℝ E : ℝ) * c) ^ 2 := by
  have hc0 : 0 ≤ c := hc
  have hInner : LinearMap.BilinForm.IsSymm (innerₗ E) :=
    ⟨fun x y => by simp [real_inner_comm]⟩
  have hpair : ∀ i j, |B (b i) (b j)| ≤ c := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simpa using hq (b i)
    · refine abs_apply_le_of_quadratic_bound B (innerₗ E) hB hInner ?_ ?_ ?_ ?_
      · intro w
        simpa using hq w
      · simp
      · simp
      · simpa [innerₗ_apply_apply] using b.orthonormal.inner_eq_zero hij
  have hterm : ∀ i j, (B (b i) (b j)) ^ 2 ≤ c ^ 2 := by
    intro i j
    have h := hpair i j
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc
    (∑ i, ∑ j, (B (b i) (b j)) ^ 2) ≤ ∑ i, ∑ j, c ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ((Module.finrank ℝ E : ℝ) * c) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring


theorem abs_apply_le_of_quadratic_bound_of_add
    {V : Type*} [AddCommGroup V] [Module ℝ V] (B h : V → V → ℝ)
    (hBs : ∀ v w, B v w = B w v) (hhs : ∀ v w, h v w = h w v)
    (hBa : ∀ u v w, B (u + v) w = B u w + B v w)
    (hBa' : ∀ u v w, B u (v + w) = B u v + B u w)
    (hBn : ∀ u v w, B (u - v) w = B u w - B v w)
    (hBn' : ∀ u v w, B u (v - w) = B u v - B u w)
    (hha : ∀ u v w, h (u + v) w = h u w + h v w)
    (hha' : ∀ u v w, h u (v + w) = h u v + h u w)
    (hhn : ∀ u v w, h (u - v) w = h u w - h v w)
    (hhn' : ∀ u v w, h u (v - w) = h u v - h u w)
    {c : ℝ} (hq : ∀ w, |B w w| ≤ c * h w w) (a b : V)
    (haa : h a a = 1) (hbb : h b b = 1) (hab : h a b = 0) :
    |B a b| ≤ c := by
  have hba : h b a = 0 := by rw [hhs, hab]
  have gp : h (a + b) (a + b) = 2 := by
    rw [hha, hha', hha']; simp [haa, hbb, hab, hba]; norm_num
  have gm : h (a - b) (a - b) = 2 := by
    rw [hhn, hhn', hhn']; simp [haa, hbb, hab, hba]; norm_num
  have bp : B (a + b) (a + b) = B a a + 2 * B a b + B b b := by
    rw [hBa, hBa', hBa', hBs b a]; ring
  have bm : B (a - b) (a - b) = B a a - 2 * B a b + B b b := by
    rw [hBn, hBn', hBn', hBs b a]; ring
  have h1 := hq (a + b)
  have h2 := hq (a - b)
  have h3 := hq a
  have h4 := hq b
  rw [gp, bp] at h1
  rw [gm, bm] at h2
  rw [haa] at h3
  rw [hbb] at h4
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end LinearMap.BilinForm

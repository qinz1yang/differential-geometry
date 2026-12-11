module

public import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology
public import DifferentialGeometry.Analysis.InnerProductSpace.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.InnerProductSpace

open DifferentialGeometry.Geometry.Metric

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def metricFiberDataOfBilinear
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) :
    MetricFiberData V := by
  classical
  refine MetricFiberData.ofFlat
    { toFun := fun v => (g v).toLinearMap
      map_add' := ?_
      map_smul' := ?_ }
    ?_ hsymm ?_
  · intro v w
    ext z
    exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_add g v w)
  · intro c v
    ext z
    exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_smul g c v)
  · intro v w h
    have hsub : g (v - w) = 0 := by
      ext z
      rw [map_sub, sub_apply]
      exact sub_eq_zero.mpr (congrArg (fun L : Module.Dual ℝ V => L z) h)
    have hzero : g (v - w) (v - w) = 0 := by
      simpa using congrArg (fun L : V →L[ℝ] ℝ => L (v - w)) hsub
    by_contra hne
    exact (ne_of_gt (hpos (v - w) (sub_ne_zero.mpr hne))) hzero
  · intro v
    by_cases hv : v = 0
    · subst v
      simp
    · exact (hpos v hv).le

private theorem metricFiberDataOfBilinear_inner
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hsymm : ∀ v w, g v w = g w v)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v)
    (v w : V) :
    (metricFiberDataOfBilinear g hsymm hpos).inner v w = g v w := rfl

private theorem exists_diagonalizing_basis
    (g h : V →L[ℝ] V →L[ℝ] ℝ)
    (hg_symm : ∀ v w, g v w = g w v)
    (hg_pos : ∀ v, v ≠ 0 → 0 < g v v)
    (hh_symm : ∀ v w, h v w = h w v)
    {C : ℝ} (hC : 1 ≤ C)
    (hequiv : ∀ v, C⁻¹ * g v v ≤ h v v ∧ h v v ≤ C * g v v) :
    ∃ (lam : Fin (Module.finrank ℝ V) → ℝ)
      (c : Fin (Module.finrank ℝ V) → V),
      (∀ i j, g (c i) (c j) = if i = j then 1 else 0) ∧
      (∀ i j, h (c i) (c j) = if i = j then lam i else 0) ∧
      (∀ i, 0 < lam i) ∧ (∀ i, lam i ≤ C) := by
  classical
  let n := Module.finrank ℝ V
  let W := EuclideanSpace ℝ (Fin n)
  have hnW : Module.finrank ℝ W = n := by simp [W, n]
  let Dg := metricFiberDataOfBilinear g hg_symm hg_pos
  obtain ⟨e, he⟩ := Dg.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W, n])
  let hWlin : W →ₗ[ℝ] W →L[ℝ] ℝ :=
    { toFun := fun x => (h (e.symm x)).comp e.symm.toContinuousLinearMap
      map_add' := by
        intro x y
        ext z
        simp [map_add]
      map_smul' := by
        intro _ x
        ext z
        simp [map_smul] }
  let hW : W →L[ℝ] W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap hWlin
  have hW_apply (x y : W) : hW x y = h (e.symm x) (e.symm y) := rfl
  let T : W →ₗ[ℝ] W :=
    (InnerProductSpace.toDual ℝ W).symm.toLinearMap.comp hW.toLinearMap
  have hT_inner (x y : W) : inner ℝ (T x) y = hW x y := by
    exact InnerProductSpace.toDual_symm_apply
  have hT : T.IsSymmetric := by
    intro x y
    rw [hT_inner x y, real_inner_comm, hT_inner y x, hW_apply, hW_apply]
    exact hh_symm _ _
  let cW := hT.eigenvectorBasis hnW
  let lam := hT.eigenvalues hnW
  let c : Fin n → V := fun i => e.symm (cW i)
  have hc_e (i : Fin n) : e (c i) = cW i := by simp [c]
  have hg_diag (i j : Fin n) : g (c i) (c j) = if i = j then (1 : ℝ) else 0 := by
    calc
      g (c i) (c j) = Dg.inner (c i) (c j) := rfl
      _ = (MetricFiberData.ofInnerProductSpace (F := W)).inner (e (c i)) (e (c j)) :=
        (he (c i) (c j)).symm
      _ = inner ℝ (e (c i)) (e (c j)) := by
        rw [MetricFiberData.ofInnerProductSpace_inner]
      _ = inner ℝ (cW i) (cW j) := by rw [hc_e i, hc_e j]
      _ = if i = j then (1 : ℝ) else 0 := cW.inner_eq_ite i j
  have hh_diag (i j : Fin n) : h (c i) (c j) = if i = j then lam i else 0 := by
    have hTeig (i : Fin n) : T (cW i) = lam i • cW i :=
      hT.apply_eigenvectorBasis hnW i
    calc
      h (c i) (c j) = hW (cW i) (cW j) := by
        rw [hW_apply]
      _ = inner ℝ (T (cW i)) (cW j) := (hT_inner (cW i) (cW j)).symm
      _ = inner ℝ (lam i • cW i) (cW j) := by rw [hTeig i]
      _ = if i = j then lam i else 0 := by
        by_cases h : i = j
        · subst j
          rw [inner_smul_left, cW.inner_eq_one]
          simp
        · rw [inner_smul_left, cW.inner_eq_zero h]
          simp [h]
  refine ⟨lam, c, hg_diag, hh_diag, ?_, ?_⟩
  · intro i
    have hlow : C⁻¹ ≤ lam i := by
      simpa [hg_diag i i, hh_diag i i] using (hequiv (c i)).1
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    exact lt_of_lt_of_le (inv_pos.mpr hCpos) hlow
  · intro i
    simpa [hg_diag i i, hh_diag i i] using (hequiv (c i)).2

private def bilinearTraceOperator (D : MetricFiberData V)
    (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : V →ₗ[ℝ] V :=
  D.flat.symm.toLinearMap.comp A

omit [FiniteDimensional ℝ V] in
private theorem linearIndependent_of_metric_orthonormal
    (D : MetricFiberData V) {ι : Type*} [Finite ι] [DecidableEq ι]
    (b : ι → V)
    (hb : ∀ i j, D.inner (b i) (b j) = if i = j then (1 : ℝ) else 0) :
    LinearIndependent ℝ b := by
  classical
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hmap : (∑ i, g i * D.inner (b j) (b i)) = 0 := by
    calc
      (∑ i, g i * D.inner (b j) (b i)) = ∑ i, D.inner (b j) (g i • b i) := by
        apply Finset.sum_congr rfl
        intro i _
        change g i * D.flat (b j) (b i) = D.flat (b j) (g i • b i)
        rw [map_smul]
        rfl
      _ = D.inner (b j) (∑ i, g i • b i) := by
        change (∑ i, D.flat (b j) (g i • b i)) = D.flat (b j) (∑ i, g i • b i)
        rw [map_sum]
      _ = 0 := by
        rw [hg]
        exact map_zero (D.flat (b j))
  rw [Finset.sum_eq_single j] at hmap
  · rw [show D.inner (b j) (b j) = 1 by simpa using hb j j, mul_one] at hmap
    exact hmap
  · intro k _ hkj
    have hzero : D.inner (b j) (b k) = 0 := by
      rw [hb j k]
      exact ite_eq_right hkj.symm
    rw [hzero, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private noncomputable def basisOfMetricOrthonormal
    (D : MetricFiberData V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hne : Nonempty ι) (b : ι → V)
    (hb : ∀ i j, D.inner (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ V) : Module.Basis ι ℝ V := by
  classical
  letI : Nonempty ι := hne
  exact basisOfLinearIndependentOfCardEqFinrank (b := b)
    (linearIndependent_of_metric_orthonormal D b hb) hcard

omit [FiniteDimensional ℝ V] in
private theorem coe_basisOfMetricOrthonormal
    (D : MetricFiberData V) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hne : Nonempty ι) (b : ι → V)
    (hb : ∀ i j, D.inner (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ V) :
    ⇑(basisOfMetricOrthonormal D hne b hb hcard) = b := by
  classical
  unfold basisOfMetricOrthonormal
  exact coe_basisOfLinearIndependentOfCardEqFinrank
    (b := b) (linearIndependent_of_metric_orthonormal D b hb) hcard

omit [FiniteDimensional ℝ V] in
private theorem sum_bilinear_eq_trace
    (D : MetricFiberData V) (A : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hne : Nonempty ι) (b : ι → V)
    (hb : ∀ i j, D.inner (b i) (b j) = if i = j then (1 : ℝ) else 0)
    (hcard : Fintype.card ι = Module.finrank ℝ V) :
    (∑ i, A (b i) (b i)) = LinearMap.trace ℝ V (bilinearTraceOperator D A) := by
  classical
  let bBasis := basisOfMetricOrthonormal D hne b hb hcard
  have hbBasis_coe : ⇑bBasis = b :=
    coe_basisOfMetricOrthonormal D hne b hb hcard
  have hrepr (v : V) (j : ι) : bBasis.repr v j = D.inner (b j) v := by
    conv_rhs => rw [← bBasis.sum_repr v]
    change bBasis.repr v j = D.flat (b j) (∑ i, bBasis.repr v i • bBasis i)
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hbBasis_coe]
    rw [Finset.sum_eq_single j]
    · have hjj : D.flat (b j) (b j) = 1 := by
        change D.inner (b j) (b j) = 1
        simpa using hb j j
      rw [hjj, mul_one]
    · intro k _ hkj
      have hkk : D.flat (b j) (b k) = 0 := by
        change D.inner (b j) (b k) = 0
        rw [hb j k]
        exact ite_eq_right hkj.symm
      rw [hkk, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have hmatrix :
      LinearMap.toMatrix bBasis bBasis (bilinearTraceOperator D A) =
        Matrix.of (fun i j => A (b j) (b i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hrepr]
    simp only [hbBasis_coe]
    change D.inner (b i) (D.flat.symm (A (b j))) = A (b j) (b i)
    rw [D.inner_comm]
    change D.flat (D.flat.symm (A (b j))) (b i) = A (b j) (b i)
    rw [LinearEquiv.apply_symm_apply]
  rw [LinearMap.trace_eq_matrix_trace ℝ bBasis (bilinearTraceOperator D A), hmatrix]
  simp [Matrix.trace]

private noncomputable def pushforwardBilinear
    {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']
    (e : W ≃L[ℝ] W') (D : W →L[ℝ] W →L[ℝ] ℝ) : W' →L[ℝ] W' →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (D (e.symm x)).comp e.symm.toContinuousLinearMap
      map_add' := by
        intro x _
        ext z
        simp [map_add]
      map_smul' := by
        intro _ x
        ext z
        simp [map_smul] }

private theorem exists_metric_isometry_to_euclidean
    (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hg_symm : ∀ v w, g v w = g w v)
    (hg_pos : ∀ v, v ≠ 0 → 0 < g v v) :
    ∃ e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ v w, g v w = inner ℝ (e v) (e w) := by
  classical
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let Dg := metricFiberDataOfBilinear g hg_symm hg_pos
  obtain ⟨e, he⟩ := Dg.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  refine ⟨e, fun v w => ?_⟩
  change Dg.inner v w = (MetricFiberData.ofInnerProductSpace (F := W)).inner (e v) (e w)
  exact (he v w).symm

private def continuousBilinearToLinear (A : V →L[ℝ] V →L[ℝ] ℝ) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  { toFun := fun x => (A x).toLinearMap
    map_add' := by
      intro x y
      ext z
      exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_add A x y)
    map_smul' := by
      intro r x
      ext z
      exact congrArg (fun L : V →L[ℝ] ℝ => L z) (map_smul A r x) }

private def bilinearOperator
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W]
    (D : W →L[ℝ] W →L[ℝ] ℝ) : W →L[ℝ] W :=
  LinearMap.toContinuousLinearMap
    ((InnerProductSpace.toDual ℝ W).symm.toLinearMap.comp D.toLinearMap)

private theorem sum_sq_bilinear_eq_hilbert
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W]
    (D : W →L[ℝ] W →L[ℝ] ℝ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) :
    (∑ i, ∑ j, (D (b i) (b j)) ^ 2) =
      (bilinearOperator D).hilbertSchmidtInner (bilinearOperator D) := by
  classical
  let T := bilinearOperator D
  have hT (x y : W) : inner ℝ (T x) y = D x y := by
    change inner ℝ ((InnerProductSpace.toDual ℝ W).symm (D x)) y = D x y
    exact InnerProductSpace.toDual_symm_apply
  change (∑ i, ∑ j, (D (b i) (b j)) ^ 2) = T.hilbertSchmidtInner T
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum b T T]
  apply Finset.sum_congr rfl
  intro i _
  rw [← b.sum_inner_mul_inner (T (b i)) (T (b i))]
  apply Finset.sum_congr rfl
  intro j _
  have hji : inner ℝ (b j) (T (b i)) = D (b i) (b j) :=
    (real_inner_comm (b j) (T (b i))).symm.trans (hT (b i) (b j))
  rw [hT (b i) (b j), hji]
  ring

theorem abs_metricTrace_sub_le_of_equiv
    (g h : V →L[ℝ] V →L[ℝ] ℝ)
    (hg_symm : ∀ v w, g v w = g w v)
    (hh_symm : ∀ v w, h v w = h w v)
    (hg_pos : ∀ v, v ≠ 0 → 0 < g v v)
    (hh_pos : ∀ v, v ≠ 0 → 0 < h v v)
    {C : ℝ} (hC : 1 ≤ C)
    (hequiv : ∀ v, C⁻¹ * g v v ≤ h v v ∧ h v v ≤ C * g v v)
    (A : V →L[ℝ] V →L[ℝ] ℝ)
    (b e : Fin (Module.finrank ℝ V) → V)
    (hb : ∀ i j, g (b i) (b j) = if i = j then 1 else 0)
    (he : ∀ i j, h (e i) (e j) = if i = j then 1 else 0) :
    |∑ i, A (e i) (e i) - ∑ i, A (b i) (b i)| ≤
      (Module.finrank ℝ V : ℝ) * C *
        Real.sqrt (∑ i, ∑ j, ((h - g) (b i) (b j)) ^ 2) *
        Real.sqrt (∑ i, ∑ j, (A (b i) (b j)) ^ 2) := by
  classical
  by_cases hn0 : Module.finrank ℝ V = 0
  · simp [hn0]
  have hnpos : 0 < Module.finrank ℝ V := Nat.pos_of_ne_zero hn0
  let n := Module.finrank ℝ V
  obtain ⟨lam, c, hcG, hcH, hlampos, hlamC⟩ :=
    exists_diagonalizing_basis g h hg_symm hg_pos hh_symm hC hequiv
  let mu : Fin n → ℝ := fun i => (lam i)⁻¹
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hmu_nonneg (i : Fin n) : 0 ≤ mu i :=
    inv_nonneg.mpr (le_of_lt (hlampos i))
  have hmu_le (i : Fin n) : mu i ≤ C := by
    have hlow : C⁻¹ ≤ lam i := by
      simpa [hcG i i, hcH i i] using (hequiv (c i)).1
    have hClow : 1 ≤ C * lam i := by
      have := mul_le_mul_of_nonneg_left hlow hCpos.le
      simpa [mul_inv_cancel₀ (ne_of_gt hCpos)] using this
    dsimp [mu]
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (lt_of_lt_of_le (inv_pos.mpr hCpos) hlow)).2 (by
      simpa [mul_comm] using hClow)
  let Dg := metricFiberDataOfBilinear g hg_symm hg_pos
  let Dh := metricFiberDataOfBilinear h hh_symm hh_pos
  let Ab := continuousBilinearToLinear A
  have hcard : Fintype.card (Fin n) = Module.finrank ℝ V := by simp [n]
  have htrace_g : (∑ i, A (b i) (b i)) = ∑ i, A (c i) (c i) := by
    have hb' : ∑ i, Ab (b i) (b i) = LinearMap.trace ℝ V (bilinearTraceOperator Dg Ab) := by
      refine sum_bilinear_eq_trace Dg Ab ⟨⟨0, hnpos⟩⟩ b ?_ hcard
      intro i j
      rw [show Dg.inner (b i) (b j) = g (b i) (b j) from
        metricFiberDataOfBilinear_inner g hg_symm hg_pos (b i) (b j)]
      exact hb i j
    have hc' : ∑ i, Ab (c i) (c i) = LinearMap.trace ℝ V (bilinearTraceOperator Dg Ab) := by
      refine sum_bilinear_eq_trace Dg Ab ⟨⟨0, hnpos⟩⟩ c ?_ hcard
      intro i j
      rw [show Dg.inner (c i) (c j) = g (c i) (c j) from
        metricFiberDataOfBilinear_inner g hg_symm hg_pos (c i) (c j)]
      exact hcG i j
    simpa [Ab, continuousBilinearToLinear] using hb'.trans hc'.symm
  let ec : Fin n → V := fun i => (Real.sqrt (lam i))⁻¹ • c i
  have hsqrt_ne (i : Fin n) : Real.sqrt (lam i) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos (hlampos i))
  have hsqrt_sq (i : Fin n) : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
    Real.mul_self_sqrt (le_of_lt (hlampos i))
  have hec (i j : Fin n) : Dh.inner (ec i) (ec j) = if i = j then (1 : ℝ) else 0 := by
    change h ((Real.sqrt (lam i))⁻¹ • c i) ((Real.sqrt (lam j))⁻¹ • c j) =
      if i = j then (1 : ℝ) else 0
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show h (c i) (c j) = if i = j then lam i else 0 from hcH i j]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      field_simp [hsqrt_ne i]
      rw [show (Real.sqrt (lam i)) ^ 2 = lam i by
        simpa [pow_two] using hsqrt_sq i]
    · simp [hij]
  have htrace_h : (∑ i, A (e i) (e i)) = ∑ i, mu i * A (c i) (c i) := by
    have he' : ∑ i, Ab (e i) (e i) = LinearMap.trace ℝ V (bilinearTraceOperator Dh Ab) := by
      refine sum_bilinear_eq_trace Dh Ab ⟨⟨0, hnpos⟩⟩ e ?_ hcard
      intro i j
      rw [show Dh.inner (e i) (e j) = h (e i) (e j) from
        metricFiberDataOfBilinear_inner h hh_symm hh_pos (e i) (e j)]
      exact he i j
    have hec' : ∑ i, Ab (ec i) (ec i) = LinearMap.trace ℝ V (bilinearTraceOperator Dh Ab) := by
      refine sum_bilinear_eq_trace Dh Ab ⟨⟨0, hnpos⟩⟩ ec ?_ hcard
      intro i j
      rw [show Dh.inner (ec i) (ec j) = h (ec i) (ec j) from
        metricFiberDataOfBilinear_inner h hh_symm hh_pos (ec i) (ec j)]
      exact hec i j
    change (∑ i, Ab (e i) (e i)) = ∑ i, mu i * Ab (c i) (c i)
    rw [he', hec'.symm]
    apply Finset.sum_congr rfl
    intro i _
    have hscale : ((Real.sqrt (lam i))⁻¹ * (Real.sqrt (lam i))⁻¹) = mu i := by
      dsimp [mu]
      field_simp [hsqrt_ne i]
      rw [show (Real.sqrt (lam i)) ^ 2 = lam i by
        simpa [pow_two] using hsqrt_sq i]
      field_simp [ne_of_gt (hlampos i)]
    change A ((Real.sqrt (lam i))⁻¹ • c i) ((Real.sqrt (lam i))⁻¹ • c i) =
      mu i * A (c i) (c i)
    rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [← mul_assoc, hscale]
  let c0 : ℝ :=
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, ((h - g) (c i) (c j)) ^ 2)
  let a0 : ℝ :=
    Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A (c i) (c j)) ^ 2)
  have hcoeff (i : Fin n) : |mu i - 1| ≤ C * c0 := by
    have hdiag : (h - g) (c i) (c i) = lam i - 1 := by
      change h (c i) (c i) - g (c i) (c i) = lam i - 1
      rw [hcH i i, hcG i i]
      simp
    have hrow : ((h - g) (c i) (c i)) ^ 2 ≤
        ∑ j : Fin n, ((h - g) (c i) (c j)) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ((h - g) (c i) (c j)))
        (Finset.mem_univ i)
    have htotal : (∑ j : Fin n, ((h - g) (c i) (c j)) ^ 2) ≤
        ∑ j : Fin n, ∑ k : Fin n, ((h - g) (c j) (c k)) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg ((h - g) (c j) (c k)))
        (Finset.mem_univ i)
    have hcomp : |lam i - 1| ≤ c0 := by
      apply Real.abs_le_sqrt
      rw [← hdiag]
      exact hrow.trans htotal
    have hid : mu i - 1 = mu i * (1 - lam i) := by
      dsimp [mu]
      field_simp [ne_of_gt (hlampos i)]
    rw [hid, abs_mul, abs_of_nonneg (hmu_nonneg i), abs_sub_comm]
    exact mul_le_mul (hmu_le i) hcomp (abs_nonneg _) hCpos.le
  have hAc (i : Fin n) : |A (c i) (c i)| ≤ a0 := by
    have hrow : (A (c i) (c i)) ^ 2 ≤ ∑ j : Fin n, (A (c i) (c j)) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (A (c i) (c j)))
        (Finset.mem_univ i)
    have htotal : (∑ j : Fin n, (A (c i) (c j)) ^ 2) ≤
        ∑ j : Fin n, ∑ k : Fin n, (A (c j) (c k)) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg (A (c j) (c k)))
        (Finset.mem_univ i)
    exact Real.abs_le_sqrt (hrow.trans htotal)
  obtain ⟨eIso, heIso⟩ := exists_metric_isometry_to_euclidean g hg_symm hg_pos
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  let bW : Fin n → W := fun i => eIso (b i)
  let cW : Fin n → W := fun i => eIso (c i)
  have hbW : ∀ i j, inner ℝ (bW i) (bW j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← heIso (b i) (b j)]
    exact hb i j
  have hcW : ∀ i j, inner ℝ (cW i) (cW j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [← heIso (c i) (c j)]
    exact hcG i j
  let Dstd := MetricFiberData.ofInnerProductSpace (F := W)
  have hbWstd : ∀ i j, Dstd.inner (bW i) (bW j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [show Dstd.inner (bW i) (bW j) = inner ℝ (bW i) (bW j) from
      MetricFiberData.ofInnerProductSpace_inner (bW i) (bW j)]
    exact hbW i j
  have hcWstd : ∀ i j, Dstd.inner (cW i) (cW j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [show Dstd.inner (cW i) (cW j) = inner ℝ (cW i) (cW j) from
      MetricFiberData.ofInnerProductSpace_inner (cW i) (cW j)]
    exact hcW i j
  let hne : Nonempty (Fin n) := ⟨⟨0, hnpos⟩⟩
  have hcardW : Fintype.card (Fin n) = Module.finrank ℝ W := by simp [W, n]
  have horthb : Orthonormal ℝ bW := by
    rw [orthonormal_iff_ite]
    exact hbW
  have horthc : Orthonormal ℝ cW := by
    rw [orthonormal_iff_ite]
    exact hcW
  let bBasis := basisOfMetricOrthonormal Dstd hne bW hbWstd hcardW
  let cBasis := basisOfMetricOrthonormal Dstd hne cW hcWstd hcardW
  have hbBasis_coe : ⇑bBasis = bW :=
    coe_basisOfMetricOrthonormal Dstd hne bW hbWstd hcardW
  have hcBasis_coe : ⇑cBasis = cW :=
    coe_basisOfMetricOrthonormal Dstd hne cW hcWstd hcardW
  have horthbBasis : Orthonormal ℝ ⇑bBasis := by
    rw [hbBasis_coe]
    exact horthb
  have horthcBasis : Orthonormal ℝ ⇑cBasis := by
    rw [hcBasis_coe]
    exact horthc
  let bON := bBasis.toOrthonormalBasis horthbBasis
  let cON := cBasis.toOrthonormalBasis horthcBasis
  have hbON : ⇑bON = bW := by
    change ⇑(bBasis.toOrthonormalBasis horthbBasis) = bW
    rw [Module.Basis.coe_toOrthonormalBasis, hbBasis_coe]
  have hcON : ⇑cON = cW := by
    change ⇑(cBasis.toOrthonormalBasis horthcBasis) = cW
    rw [Module.Basis.coe_toOrthonormalBasis, hcBasis_coe]
  let DdiffW := pushforwardBilinear eIso (h - g)
  let AW := pushforwardBilinear eIso A
  have hDpush (x y : W) : DdiffW x y = (h - g) (eIso.symm x) (eIso.symm y) := rfl
  have hApush (x y : W) : AW x y = A (eIso.symm x) (eIso.symm y) := rfl
  have hDc : (∑ i : Fin n, ∑ j : Fin n, ((h - g) (c i) (c j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (DdiffW (cW i) (cW j)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hDpush]
    simp [cW]
  have hDb : (∑ i : Fin n, ∑ j : Fin n, ((h - g) (b i) (b j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (DdiffW (bW i) (bW j)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hDpush]
    simp [bW]
  have hAcSum : (∑ i : Fin n, ∑ j : Fin n, (A (c i) (c j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (AW (cW i) (cW j)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hApush]
    simp [cW]
  have hAbSum : (∑ i : Fin n, ∑ j : Fin n, (A (b i) (b j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (AW (bW i) (bW j)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hApush]
    simp [bW]
  have hDW : (∑ i : Fin n, ∑ j : Fin n, (DdiffW (cW i) (cW j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (DdiffW (bW i) (bW j)) ^ 2 := by
    have hcHS := sum_sq_bilinear_eq_hilbert DdiffW cON
    have hbHS := sum_sq_bilinear_eq_hilbert DdiffW bON
    rw [show (∑ i : Fin n, ∑ j : Fin n, (DdiffW (cW i) (cW j)) ^ 2) =
        (bilinearOperator DdiffW).hilbertSchmidtInner (bilinearOperator DdiffW) from by
      simpa [hcON] using hcHS]
    rw [show (∑ i : Fin n, ∑ j : Fin n, (DdiffW (bW i) (bW j)) ^ 2) =
        (bilinearOperator DdiffW).hilbertSchmidtInner (bilinearOperator DdiffW) from by
      simpa [hbON] using hbHS]
  have hAW : (∑ i : Fin n, ∑ j : Fin n, (AW (cW i) (cW j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (AW (bW i) (bW j)) ^ 2 := by
    have hcHS := sum_sq_bilinear_eq_hilbert AW cON
    have hbHS := sum_sq_bilinear_eq_hilbert AW bON
    rw [show (∑ i : Fin n, ∑ j : Fin n, (AW (cW i) (cW j)) ^ 2) =
        (bilinearOperator AW).hilbertSchmidtInner (bilinearOperator AW) from by
      simpa [hcON] using hcHS]
    rw [show (∑ i : Fin n, ∑ j : Fin n, (AW (bW i) (bW j)) ^ 2) =
        (bilinearOperator AW).hilbertSchmidtInner (bilinearOperator AW) from by
      simpa [hbON] using hbHS]
  have hDnorm : (∑ i : Fin n, ∑ j : Fin n, ((h - g) (c i) (c j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, ((h - g) (b i) (b j)) ^ 2 :=
    hDc.trans (hDW.trans hDb.symm)
  have hAnorm : (∑ i : Fin n, ∑ j : Fin n, (A (c i) (c j)) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (A (b i) (b j)) ^ 2 :=
    hAcSum.trans (hAW.trans hAbSum.symm)
  have hdiff : (∑ i, A (e i) (e i)) - (∑ i, A (b i) (b i)) =
      ∑ i, (mu i - 1) * A (c i) (c i) := by
    rw [htrace_h, htrace_g, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hdiff]
  calc
    |∑ i, (mu i - 1) * A (c i) (c i)| ≤
        ∑ i, |(mu i - 1) * A (c i) (c i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, C * c0 * a0 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hcoeff i) (hAc i) (abs_nonneg _)
        (mul_nonneg hCpos.le (Real.sqrt_nonneg _))
    _ = (Module.finrank ℝ V : ℝ) * C *
        Real.sqrt (∑ i, ∑ j, ((h - g) (b i) (b j)) ^ 2) *
        Real.sqrt (∑ i, ∑ j, (A (b i) (b j)) ^ 2) := by
      dsimp [c0, a0]
      rw [hDnorm, hAnorm]
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      simp only [n]
      ring

end DifferentialGeometry.Analysis.InnerProductSpace

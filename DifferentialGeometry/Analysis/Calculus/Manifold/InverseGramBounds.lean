module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.InnerBounds.InnerLowerBound
public import DifferentialGeometry.Analysis.Matrix.UniformQuadraticForm
public import DifferentialGeometry.Analysis.Schauder.Elliptic.CompactEllipticity

public section

section InverseLoewner

namespace Matrix

open scoped BigOperators

theorem quadraticForm_inv_le_of_quadraticForm_le
    {n : Type*} [Fintype n] [DecidableEq n]
    {G H : Matrix n n ℝ} (hG : G.PosDef) (hH : H.PosDef)
    {Lambda : ℝ} (hLambda : 1 ≤ Lambda)
    (h : ∀ v : n → ℝ,
      Lambda⁻¹ * (v ⬝ᵥ G *ᵥ v) ≤ v ⬝ᵥ H *ᵥ v) :
    ∀ ξ : n → ℝ,
      ξ ⬝ᵥ H⁻¹ *ᵥ ξ ≤ Lambda * (ξ ⬝ᵥ G⁻¹ *ᵥ ξ) := by
  classical
  intro ξ
  have hLambda_pos : 0 < Lambda := lt_of_lt_of_le zero_lt_one hLambda
  let y : n → ℝ := H⁻¹ *ᵥ ξ
  let z : n → ℝ := G⁻¹ *ᵥ ξ
  let QH : ℝ := ξ ⬝ᵥ H⁻¹ *ᵥ ξ
  let QG : ℝ := ξ ⬝ᵥ G⁻¹ *ᵥ ξ
  have hHH : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hGG : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit)
  have hHy : H *ᵥ y = ξ := by
    rw [show y = H⁻¹ *ᵥ ξ from rfl, Matrix.mulVec_mulVec, hHH, Matrix.one_mulVec]
  have hGz : G *ᵥ z = ξ := by
    rw [show z = G⁻¹ *ᵥ ξ from rfl, Matrix.mulVec_mulVec, hGG, Matrix.one_mulVec]
  have hyH : y ⬝ᵥ H *ᵥ y = QH := by
    calc y ⬝ᵥ H *ᵥ y = y ⬝ᵥ ξ := by rw [hHy]
      _ = ξ ⬝ᵥ y := dotProduct_comm _ _
      _ = QH := by rfl
  have hzG : z ⬝ᵥ G *ᵥ z = QG := by
    calc z ⬝ᵥ G *ᵥ z = z ⬝ᵥ ξ := by rw [hGz]
      _ = ξ ⬝ᵥ z := dotProduct_comm _ _
      _ = QG := by rfl
  have hQG_nonneg : 0 ≤ QG := by
    exact hG.inv.posSemidef.dotProduct_mulVec_nonneg ξ
  have hGy_le : y ⬝ᵥ G *ᵥ y ≤ Lambda * QH := by
    have hscale := mul_le_mul_of_nonneg_left (h y) hLambda_pos.le
    have hscale' : y ⬝ᵥ G *ᵥ y ≤ Lambda * (y ⬝ᵥ H *ᵥ y) := by
      rw [← mul_assoc, mul_inv_cancel₀ hLambda_pos.ne', one_mul] at hscale
      exact hscale
    simpa [hyH] using hscale'
  have hcauchy : QH * QH ≤ (y ⬝ᵥ G *ᵥ y) * QG := by
    have hc := hG.star_dotProduct_mulVec_mul_le y z
    have hyGz : y ⬝ᵥ G *ᵥ z = QH := by
      calc y ⬝ᵥ G *ᵥ z = y ⬝ᵥ ξ := by rw [hGz]
        _ = y ⬝ᵥ H *ᵥ y := by rw [hHy]
        _ = QH := hyH
    simpa [hyGz, hyH, hzG] using hc
  by_cases hξ : ξ = 0
  · rw [hξ]
    simp
  have hQH_pos : 0 < QH := by
    exact hH.inv.dotProduct_mulVec_pos hξ
  have hsq : QH * QH ≤ (Lambda * QG) * QH := by
    calc QH * QH ≤ (y ⬝ᵥ G *ᵥ y) * QG := hcauchy
      _ ≤ (Lambda * QH) * QG :=
          mul_le_mul_of_nonneg_right hGy_le hQG_nonneg
      _ = (Lambda * QG) * QH := by ring
  exact le_of_mul_le_mul_right hsq hQH_pos

end Matrix

end InverseLoewner

section QuadraticFormBounds

namespace Matrix

open scoped BigOperators

theorem abs_entry_le_of_posSemidef_quadraticForm_le
    {n : Type*} [Fintype n]
    {A : Matrix n n ℝ} {C : ℝ} (hA : A.PosSemidef)
    (hquad : ∀ ξ : n → ℝ,
      (∑ i, ∑ j, A i j * ξ i * ξ j) ≤ C * ∑ i, ξ i ^ 2) :
    ∀ i j, |A i j| ≤ C := by
  classical
  have hdiag_nonneg (k : n) : 0 ≤ A k k := hA.diag_nonneg
  have hdiag_le (k : n) : A k k ≤ C := by
    simpa [Pi.single_apply] using hquad (Pi.single k (1 : ℝ))
  intro i j
  by_cases hij : i = j
  · subst j
    rw [abs_of_nonneg (hdiag_nonneg i)]
    exact hdiag_le i
  have hsymm : A j i = A i j := by
    simpa using hA.isHermitian.apply i j
  let ei : n → ℝ := Pi.single i (1 : ℝ)
  let ej : n → ℝ := Pi.single j (1 : ℝ)
  have hei_sq : ∑ p : n, ei p ^ 2 = 1 := by
    simp [ei, Pi.single_apply]
  have hej_sq : ∑ p : n, ej p ^ 2 = 1 := by
    simp [ej, Pi.single_apply]
  have hcross : ∑ p : n, ei p * ej p = 0 := by
    rw [Finset.sum_eq_single i]
    · simp [ei, ej, hij]
    · intro p _ hpi
      simp [ei, hpi]
    · simp
  have hcross_two : ∑ p : n, 2 * ei p * ej p = 0 := by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hcross, mul_zero]
  have hplus_norm : ∑ p : n, (ei p + ej p) ^ 2 = 2 := by
    simp_rw [add_sq]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hei_sq, hej_sq]
    rw [hcross_two]
    ring
  have hminus_norm : ∑ p : n, (ei p - ej p) ^ 2 = 2 := by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hei_sq, hej_sq]
    rw [hcross_two]
    ring
  have hplus_eval :
      (∑ p : n, ∑ q : n, A p q * (ei p + ej p) * (ei q + ej q)) =
        A i i + A i j + A j i + A j j := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    simp [ei, ej, Pi.single_apply]
    ring
  have hminus_eval :
      (∑ p : n, ∑ q : n, A p q * (ei p - ej p) * (ei q - ej q)) =
        A i i - A i j - A j i + A j j := by
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    simp [ei, ej, Pi.single_apply]
    ring
  by_cases hentry : 0 ≤ A i j
  · have hplus := hquad (ei + ej)
    change (∑ p : n, ∑ q : n, A p q * (ei p + ej p) * (ei q + ej q)) ≤
      C * ∑ p : n, (ei p + ej p) ^ 2 at hplus
    rw [hplus_eval, hplus_norm, hsymm] at hplus
    rw [abs_of_nonneg hentry]
    nlinarith [hdiag_nonneg i, hdiag_nonneg j]
  · have hminus := hquad (ei - ej)
    change (∑ p : n, ∑ q : n, A p q * (ei p - ej p) * (ei q - ej q)) ≤
      C * ∑ p : n, (ei p - ej p) ^ 2 at hminus
    rw [hminus_eval, hminus_norm, hsymm] at hminus
    rw [abs_of_neg (lt_of_not_ge hentry)]
    nlinarith [hdiag_nonneg i, hdiag_nonneg j]

end Matrix

end QuadraticFormBounds

open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap Metric Function
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Calculus.Manifold




open DifferentialGeometry.Analysis.Integration.Measure.Family


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma chartGramMatrix_inv_dotProduct_mulVec
    (g : SmoothRiemannianMetric I M) (α b : M)
    (ξ : Fin (Module.finrank ℝ E) → ℝ) :
    ξ ⬝ᵥ (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ *ᵥ ξ =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b)⁻¹ i j *
            ξ i * ξ j := by
  classical
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem exists_chartInvGramMatrix_quadForm_lower_bound_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {Kα : Set M} (hKα_compact : IsCompact Kα)
    (hKα_sub_baseSet :
      Kα ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : M, b ∈ Kα →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g α b i j * ξ i * ξ j := by
  classical
  let A : M → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun b => chartInvGramMatrix (I := I) g α b
  have hcont : ∀ i j, ContinuousOn (fun b : M => A b i j) Kα := by
    intro i j
    exact (chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j).continuousOn.mono
      hKα_sub_baseSet
  have hpos : ∀ b ∈ Kα, (A b).PosDef := by
    intro b hb
    change (chartInvGramMatrix (I := I) g α b).PosDef
    unfold chartInvGramMatrix
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) g α
      (hKα_sub_baseSet hb)).inv
  obtain ⟨c, hc, hbound⟩ :=
    DifferentialGeometry.Analysis.Schauder.exists_uniform_matrix_quadratic_lower_bound
      hKα_compact A hcont hpos
  refine ⟨c, hc, ?_⟩
  intro b hb ξ
  let v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (EuclideanSpace.equiv (Fin (Module.finrank ℝ E)) ℝ).symm ξ
  have hv : v.ofLp = ξ := by
    simp [v]
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [hv]
  have hquad : star v ⬝ᵥ (A b).mulVec v.ofLp =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α b i j * ξ i * ξ j := by
    rw [hv]
    simp only [A, dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h := hbound b hb v
  rw [hnorm, hquad] at h
  exact h

theorem chartInvGram_quad_ub
    (g : SmoothRiemannianMetric I M) (α : M)
    {Kα : Set M} (hKα_compact : IsCompact Kα)
    (hKα_sub_baseSet :
      Kα ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    ∃ C : ℝ, 0 < C ∧
      ∀ b : M, b ∈ Kα →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g α b i j * ξ i * ξ j) ≤
            C * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) := by
  classical
  obtain ⟨C, hC, hbound⟩ :=
    Matrix.exists_quadraticForm_upper_bound_on_compact
      (X := M) (n := Fin (Module.finrank ℝ E)) hKα_compact
      (fun b => chartInvGramMatrix (I := I) g α b)
      (fun i j =>
        (chartInvGramMatrix_entry_contMDiffOn (I := I) g α i j).continuousOn.mono
          hKα_sub_baseSet)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro b hb ξ
  have hsum_nonneg : 0 ≤ ∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  exact (hbound b hb ξ).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) hsum_nonneg)

theorem chartInvGram_quad_le
    (g h : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (C : ℝ) (hC : 1 ≤ C)
    (hequiv : ∀ v : TangentSpace I b,
      C⁻¹ * g.inner b v v ≤ h.inner b v v ∧
        h.inner b v v ≤ C * g.inner b v v)
    (ξ : Fin (Module.finrank ℝ E) → ℝ) :
    (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) h α b i j * ξ i * ξ j) ≤
      C * (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g α b i j * ξ i * ξ j) := by
  classical
  have hG : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b).PosDef :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) g α hb
  have hH : (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) h α b).PosDef :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) h α hb
  have hpoint : ∀ v : Fin (Module.finrank ℝ E) → ℝ,
      C⁻¹ * (v ⬝ᵥ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b *ᵥ v) ≤
        v ⬝ᵥ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) h α b *ᵥ v := by
    intro v
    let V : TangentSpace I b :=
      ∑ i : Fin (Module.finrank ℝ E),
        v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b
    have hg := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec
      (I := I) g α b v
    have hh := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec
      (I := I) h α b v
    have hg' : v ⬝ᵥ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b *ᵥ v =
        ((g.inner b) V) V := by
      simpa only [Pi.star_apply, star_trivial] using hg
    have hh' : v ⬝ᵥ DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) h α b *ᵥ v =
        ((h.inner b) V) V := by
      simpa only [Pi.star_apply, star_trivial] using hh
    have hv := (hequiv V).1
    rw [hg', hh']
    exact hv
  have hcore := Matrix.quadraticForm_inv_le_of_quadraticForm_le hG hH hC hpoint
  simpa only [chartInvGramMatrix, chartGramMatrix_inv_dotProduct_mulVec] using hcore ξ

theorem chartInvGram_ent_le
    (g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {C : ℝ}
    (hquad : ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
      (∑ p : Fin (Module.finrank ℝ E),
          ∑ q : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) g α b p q * ξ p * ξ q) ≤
        C * (∑ p : Fin (Module.finrank ℝ E), ξ p ^ 2))
    (i j : Fin (Module.finrank ℝ E)) :
    |chartInvGramMatrix (I := I) g α b i j| ≤ C := by
  classical
  have hpos : (chartInvGramMatrix (I := I) g α b).PosSemidef := by
    unfold chartInvGramMatrix
    exact (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) g α hb).inv.posSemidef
  exact Matrix.abs_entry_le_of_posSemidef_quadraticForm_le hpos hquad i j

theorem chartInvGram_uniform_ub
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (α : M)
    {Kα : Set M} (hKα_compact : IsCompact Kα)
    (hKα_sub_baseSet :
      Kα ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b ∈ Kα, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ k : ι, ∀ b ∈ Kα,
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j) ≤
            C * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) := by
  obtain ⟨CBase, hCBase, hbase⟩ :=
    chartInvGram_quad_ub (I := I) (M := M) gBase α
      hKα_compact hKα_sub_baseSet
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  refine ⟨Λ * CBase, mul_pos hΛpos hCBase, ?_⟩
  intro k b hb ξ
  calc
    (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j) ≤
        Λ * (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) gBase α b i j * ξ i * ξ j) :=
      chartInvGram_quad_le (I := I) gBase (gSeq k) α
        (hKα_sub_baseSet hb) Λ hΛ (hequiv k b hb) ξ
    _ ≤ Λ * (CBase * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2)) :=
      mul_le_mul_of_nonneg_left (hbase b hb ξ) hΛpos.le
    _ = (Λ * CBase) * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) := by ring

theorem chartInvGram_uniform_lb
    {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (α : M)
    {Kα : Set M} (hKα_compact : IsCompact Kα)
    (hKα_sub_baseSet :
      Kα ⊆ (trivializationAt E (TangentSpace I) α).baseSet)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b ∈ Kα, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ c : ℝ, 0 < c ∧
      ∀ k : ι, ∀ b ∈ Kα,
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j := by
  classical
  obtain ⟨cBase, hcBase, hbase⟩ :=
    exists_chartInvGramMatrix_quadForm_lower_bound_on_compact
      (I := I) (M := M) gBase α hKα_compact hKα_sub_baseSet
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  refine ⟨cBase / Λ, div_pos hcBase hΛpos, ?_⟩
  intro k b hb ξ
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    hKα_sub_baseSet hb
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k) α b
  let H : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) gBase α b
  have hGpos : G.PosDef :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) (gSeq k) α hb_base
  have hHpos : H.PosDef :=
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_posDef (I := I) gBase α hb_base
  have hpoint : ∀ v : Fin (Module.finrank ℝ E) → ℝ,
      Λ⁻¹ * (v ⬝ᵥ G *ᵥ v) ≤ v ⬝ᵥ H *ᵥ v := by
    intro v
    let V : TangentSpace I b :=
      ∑ i : Fin (Module.finrank ℝ E),
        v i • DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i b
    have hg := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec
      (I := I) (gSeq k) α b v
    have hh := DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_dotProduct_mulVec
      (I := I) gBase α b v
    have hg' : v ⬝ᵥ G *ᵥ v = (((gSeq k).inner b) V) V := by
      simpa only [G, Pi.star_apply, star_trivial] using hg
    have hh' : v ⬝ᵥ H *ᵥ v = ((gBase.inner b) V) V := by
      simpa only [H, Pi.star_apply, star_trivial] using hh
    have hup := (hequiv k b hb V).2
    have hscale := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hΛpos.le)
    rw [hg', hh']
    calc Λ⁻¹ * (((gSeq k).inner b) V) V ≤
          Λ⁻¹ * (Λ * ((gBase.inner b) V) V) := hscale
      _ = ((gBase.inner b) V) V := by
          rw [← mul_assoc, inv_mul_cancel₀ hΛpos.ne', one_mul]
  have hcore := Matrix.quadraticForm_inv_le_of_quadraticForm_le hGpos hHpos hΛ hpoint ξ
  have hcore_sum :
      (∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E), H⁻¹ i j * ξ i * ξ j) ≤
        Λ * (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), G⁻¹ i j * ξ i * ξ j) := by
    simpa only [G, H, chartGramMatrix_inv_dotProduct_mulVec] using hcore
  have hbase_sum :
      cBase * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
        ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), H⁻¹ i j * ξ i * ξ j := by
    simpa only [H, chartInvGramMatrix] using hbase b hb ξ
  unfold chartInvGramMatrix
  calc cBase / Λ * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) =
      Λ⁻¹ * (cBase * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2)) := by
        rw [div_eq_mul_inv]
        ring
    _ ≤ Λ⁻¹ * (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), H⁻¹ i j * ξ i * ξ j) :=
        mul_le_mul_of_nonneg_left hbase_sum (inv_nonneg.mpr hΛpos.le)
    _ ≤ Λ⁻¹ * (Λ * (∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E), G⁻¹ i j * ξ i * ξ j)) :=
        mul_le_mul_of_nonneg_left hcore_sum (inv_nonneg.mpr hΛpos.le)
    _ = ∑ i : Fin (Module.finrank ℝ E),
          ∑ j : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (gSeq k) α b)⁻¹ i j *
              ξ i * ξ j := by
        rw [← mul_assoc, inv_mul_cancel₀ hΛpos.ne', one_mul]

theorem chartInvGram_pou_lb
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ c : ℝ, 0 < c ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
            c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
              ∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j := by
  classical
  have hper : ∀ α : M, ∃ c : ℝ, 0 < c ∧
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j := by
    intro α
    exact chartInvGram_uniform_lb (I := I) (M := M) gBase gSeq α
      (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) (M := M) α)
      (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α) Λ hΛ
      (fun k b _hb v => hequiv k b v)
  choose cα hcα hbound using hper
  by_cases hM : Nonempty M
  · let : Nonempty M := hM
    let b₀ : M := Classical.arbitrary M
    obtain ⟨α₀, hα₀_pos⟩ :
        ∃ α : M, 0 < (Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b₀ :=
      (Integration.Measure.Riemannian.chartAtlasPOU I M).exists_pos_of_mem (Set.mem_univ b₀)
    have hα₀_mem : α₀ ∈ chartAtlasPOUFinset (I := I) (M := M) := by
      rw [chartAtlasPOU_finset_mem]
      exact ⟨b₀, ne_of_gt hα₀_pos⟩
    have hS_ne : (chartAtlasPOUFinset (I := I) (M := M)).Nonempty :=
      ⟨α₀, hα₀_mem⟩
    let c : ℝ :=
      (chartAtlasPOUFinset (I := I) (M := M)).image cα |>.min' (by
        rw [Finset.image_nonempty]
        exact hS_ne)
    have hc_pos : 0 < c := by
      have hc_mem : c ∈ (chartAtlasPOUFinset (I := I) (M := M)).image cα :=
        Finset.min'_mem _ _
      obtain ⟨α, _hα, hαc⟩ := Finset.mem_image.mp hc_mem
      rw [← hαc]
      exact hcα α
    have hc_le : ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M), c ≤ cα α := by
      intro α hα
      apply Finset.min'_le
      exact Finset.mem_image.mpr ⟨α, hα, rfl⟩
    refine ⟨c, hc_pos, ?_⟩
    intro α hα k b hb ξ
    calc
      c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
          cα α * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) :=
        mul_le_mul_of_nonneg_right (hc_le α hα)
          (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i))
      _ ≤ _ := hbound α k b hb ξ
  · refine ⟨1, one_pos, ?_⟩
    intro α _hα
    exact (hM ⟨α⟩).elim

theorem chartInvGram_pou_ub
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
            (∑ i : Fin (Module.finrank ℝ E),
                ∑ j : Fin (Module.finrank ℝ E),
                  chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j) ≤
              C * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) := by
  classical
  have hper : ∀ α : M, ∃ C : ℝ, 0 < C ∧
      ∀ k : ι, ∀ b ∈ tsupport
        ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          (∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j) ≤
            C * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) := by
    intro α
    exact chartInvGram_uniform_ub (I := I) (M := M) gBase gSeq α
      (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) (M := M) α)
      (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α) Λ hΛ
      (fun k b _hb v => hequiv k b v)
  choose Cα hCα hbound using hper
  let C : ℝ := 1 + ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Cα α
  have hsum_nonneg : 0 ≤ ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M), Cα α :=
    Finset.sum_nonneg fun α _ => (hCα α).le
  have hC_pos : 0 < C := by
    dsimp [C]
    linarith
  refine ⟨C, hC_pos, ?_⟩
  intro α hα k b hb ξ
  have hCα_le : Cα α ≤ C := by
    have hsingle : Cα α ≤
        ∑ β ∈ chartAtlasPOUFinset (I := I) (M := M), Cα β :=
      Finset.single_le_sum (fun β _ => (hCα β).le) hα
    dsimp [C]
    linarith
  exact (hbound α k b hb ξ).trans
    (mul_le_mul_of_nonneg_right hCα_le
      (Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)))

theorem chartInvGram_pou_bnd
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ i j : Fin (Module.finrank ℝ E),
            |chartInvGramMatrix (I := I) (gSeq k) α b i j| ≤ C := by
  obtain ⟨C, hC, hupper⟩ :=
    chartInvGram_pou_ub (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  refine ⟨C, hC, ?_⟩
  intro α hα k b hb i j
  exact chartInvGram_ent_le (I := I) (gSeq k) α
    (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α hb)
    (hupper α hα k b hb) i j

theorem chartInvGram_pou_eqv
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] {ι : Type*} (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M)
    (Λ : ℝ) (hΛ : 1 ≤ Λ)
    (hequiv : ∀ k : ι, ∀ b : M, ∀ v : TangentSpace I b,
      Λ⁻¹ * gBase.inner b v v ≤ (gSeq k).inner b v v ∧
        (gSeq k).inner b v v ≤ Λ * gBase.inner b v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k : ι, ∀ b ∈ tsupport
          ((Integration.Measure.Riemannian.chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
            c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
                ∑ i : Fin (Module.finrank ℝ E),
                  ∑ j : Fin (Module.finrank ℝ E),
                    chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j ∧
              (∑ i : Fin (Module.finrank ℝ E),
                  ∑ j : Fin (Module.finrank ℝ E),
                    chartInvGramMatrix (I := I) (gSeq k) α b i j * ξ i * ξ j) ≤
                C * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) := by
  obtain ⟨c, hc, hlower⟩ :=
    chartInvGram_pou_lb (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  obtain ⟨C, hC, hupper⟩ :=
    chartInvGram_pou_ub (I := I) (M := M) gBase gSeq Λ hΛ hequiv
  refine ⟨c, C, hc, hC, ?_⟩
  intro α hα k b hb ξ
  exact ⟨hlower α hα k b hb ξ, hupper α hα k b hb ξ⟩

theorem exists_chartInvGramMatrix_quadForm_lower_bound_on_pouTsupport
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M] (g : SmoothRiemannianMetric I M) (α : M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ b : M, b ∈ tsupport
          ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU I M α
            : C^∞⟮I, M; ℝ⟯) : M → ℝ) →
        ∀ ξ : Fin (Module.finrank ℝ E) → ℝ,
          c * (∑ i : Fin (Module.finrank ℝ E), ξ i ^ 2) ≤
            ∑ i : Fin (Module.finrank ℝ E),
              ∑ j : Fin (Module.finrank ℝ E),
                chartInvGramMatrix (I := I) g α b i j * ξ i * ξ j :=
  exists_chartInvGramMatrix_quadForm_lower_bound_on_compact
    (I := I) (M := M) g α
    (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_isCompact (I := I) (M := M) α)
    (Spectral.Tensor.ChartTensor.InnerBounds.pouTsupport_subset_baseSet (I := I) (M := M) α)




end DifferentialGeometry.Analysis.Calculus.Manifold

end

module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Tower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Derivation.Trace
public import DifferentialGeometry.Geometry.Metric.Coordinates.FrameBounds

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set _root_.Matrix
open DifferentialGeometry.Geometry.Coordinates DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.Bounds
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] [CompleteSpace E] in
private theorem coordInv_eq_gramInv
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (x₀ : M) (t : ℝ) {x : M} (hx : x ∈ coordinateFrameSet (I := I) x₀) :
    coordInv S x₀ t x =
      (Geometry.Metric.Convergence.gramE (coordinateTrivializationAt (I := I) x₀) (S.metric t)
        (Module.finBasis ℝ E) x)⁻¹ := by
  classical
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x₀
  have hinv := metricInverseInBasis_of_local S (coordInv S x₀)
    (coordinateFrameAt (I := I) x₀) hframe (coordInvLocal S x₀) t hx
  let A : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    coordInv S x₀ t x
  have hmul : A * Geometry.Metric.Convergence.gramE (coordinateTrivializationAt (I := I) x₀)
      (S.metric t) (Module.finBasis ℝ E) x = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa only [A, Geometry.Metric.Convergence.gramE, Matrix.of_apply, hframe, coordinateFrameAt,
      IsLocalFrameOn.toBasisAt_coe] using (hinv i j).1
  exact (Matrix.inv_eq_left_inv hmul).symm

private theorem nablaRicComp_eq_ricCovTower
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (frame : Fin (Module.finrank ℝ E) → (x : M) → TangentSpace I x)
    (t : ℝ) (x : M) (i j k : Fin (Module.finrank ℝ E)) :
    nablaRicComp S frame t x i j k =
      ricCovTower (S.metric t) (S.metric t) 1 x
        (vec3 (frame i x) (frame j x) (frame k x)) := by
  rfl

theorem exists_bound_christoffel_evolution_rhs_by_nablaRic_on_compact
    (R : SmoothRiemannianMetric I M) (x₀ : M)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) x₀)
    (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
      ∀ t : ℝ, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R (S.metric t) B →
      ∀ x ∈ K, ∀ i j k : CoordinateIdx (𝕜 := ℝ) E,
        ‖-(∑ l : CoordinateIdx (𝕜 := ℝ) E,
          coordInv S x₀ t x k l *
            (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l +
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l -
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j))‖ ≤
          C * Real.sqrt (normSq0S (S.metric t) x 3
            (ricCovTower (S.metric t) (S.metric t) 1 x)) := by
  classical
  by_cases hB : 0 < B
  · obtain ⟨Rf, hRf, hframe⟩ := DifferentialGeometry.Geometry.Metric.Coordinates.exists_pos_bound_localFrame_on_compact
      (coordinateTrivializationAt (I := I) x₀) R (Module.finBasis ℝ E) hK hchart
    obtain ⟨Ci, hCi, hinv⟩ := DifferentialGeometry.Geometry.Metric.Coordinates.exists_abs_gramInv_le_of_lower_bound
      (coordinateTrivializationAt (I := I) x₀) R (Module.finBasis ℝ E) hK hchart
      B⁻¹ (inv_pos.mpr hB)
    let V := Real.sqrt B * Rf
    have hV : 0 ≤ V := mul_nonneg (Real.sqrt_nonneg _) hRf.le
    refine ⟨(Module.finrank ℝ E : ℝ) * (Ci * (3 * V ^ 3)), by positivity, ?_⟩
    intro S t hmetric x hx i j k
    let N := Real.sqrt (normSq0S (S.metric t) x 3
      (ricCovTower (S.metric t) (S.metric t) 1 x))
    let A := N * V ^ 3
    have hNnonneg : 0 ≤ N := Real.sqrt_nonneg _
    have hF (r : CoordinateIdx (𝕜 := ℝ) E) :
        Real.sqrt ((S.metric t).inner x (coordinateFrameAt (I := I) x₀ r x)
          (coordinateFrameAt (I := I) x₀ r x)) ≤ V := by
      calc
        _ ≤ Real.sqrt (B * R.inner x (coordinateFrameAt (I := I) x₀ r x)
            (coordinateFrameAt (I := I) x₀ r x)) :=
          Real.sqrt_le_sqrt (hmetric.2 x hx _).2
        _ = Real.sqrt B * Real.sqrt (R.inner x (coordinateFrameAt (I := I) x₀ r x)
            (coordinateFrameAt (I := I) x₀ r x)) := Real.sqrt_mul hB.le _
        _ ≤ Real.sqrt B * Rf :=
          mul_le_mul_of_nonneg_left (hframe x hx r) (Real.sqrt_nonneg _)
    have hN (r s u : CoordinateIdx (𝕜 := ℝ) E) :
        |nablaRicComp S (coordinateFrameAt (I := I) x₀) t x r s u| ≤ A := by
      rw [nablaRicComp_eq_ricCovTower]
      refine (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.abs_apply_le_sqrt_normSq_mul_prod (S.metric t) x 3
        (ricCovTower (S.metric t) (S.metric t) 1 x)
        (vec3 (coordinateFrameAt (I := I) x₀ r x) (coordinateFrameAt (I := I) x₀ s x)
          (coordinateFrameAt (I := I) x₀ u x))).trans ?_
      have hprod : (∏ q : Fin 3, Real.sqrt ((S.metric t).inner x
          (vec3 (coordinateFrameAt (I := I) x₀ r x) (coordinateFrameAt (I := I) x₀ s x)
            (coordinateFrameAt (I := I) x₀ u x) q)
          (vec3 (coordinateFrameAt (I := I) x₀ r x) (coordinateFrameAt (I := I) x₀ s x)
            (coordinateFrameAt (I := I) x₀ u x) q))) ≤ V ^ 3 := by
        calc
          _ ≤ ∏ _q : Fin 3, V := by
            apply Finset.prod_le_prod₀
            · intro q _; exact Real.sqrt_nonneg _
            · intro q _; fin_cases q <;> exact hF _
          _ = V ^ 3 := by simp
      exact mul_le_mul_of_nonneg_left hprod hNnonneg
    have hI (l : CoordinateIdx (𝕜 := ℝ) E) : |coordInv S x₀ t x k l| ≤ Ci := by
      rw [coordInv_eq_gramInv S x₀ t (hchart hx)]
      exact hinv x hx (S.metric t) (fun v => (hmetric.2 x hx v).1) k l
    rw [norm_neg, Real.norm_eq_abs]
    calc
      _ ≤ ∑ l : CoordinateIdx (𝕜 := ℝ) E,
          |coordInv S x₀ t x k l *
            (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l +
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l -
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : CoordinateIdx (𝕜 := ℝ) E, Ci * (3 * A) := by
        apply Finset.sum_le_sum
        intro l _
        rw [abs_mul]
        apply mul_le_mul (hI l) _ (abs_nonneg _) hCi
        calc
          _ ≤ |nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l +
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l| +
              |nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j| := abs_sub _ _
          _ ≤ (|nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l| +
              |nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l|) +
              |nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j| :=
            by
              linarith [abs_add_le
                (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l)
                (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l)]
          _ ≤ 3 * A := by linarith [hN i j l, hN j i l, hN l i j]
      _ = _ := by simp [CoordinateIdx, A, N]; ring
  · refine ⟨0, le_rfl, ?_⟩
    intro S t hmetric x _ i j k
    exact False.elim (hB (zero_lt_one.trans_le hmetric.1))

theorem exists_bound_christoffel_evolution_rhs_on_compact
    (R : SmoothRiemannianMetric I M) (x₀ : M)
    {K : Set M} (hK : IsCompact K) (hchart : K ⊆ coordinateFrameSet (I := I) x₀)
    (a b B KShi : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
      (∀ t ∈ Icc a b, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.MetricUniformEquivalentOn K R (S.metric t) B) →
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn K a b (fun _ t => S.metric t) 1 KShi →
      ∀ t ∈ Icc a b, ∀ x ∈ K, ∀ i j k : CoordinateIdx (𝕜 := ℝ) E,
        ‖-(∑ l : CoordinateIdx (𝕜 := ℝ) E,
          coordInv S x₀ t x k l *
            (nablaRicComp S (coordinateFrameAt (I := I) x₀) t x i j l +
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x j i l -
              nablaRicComp S (coordinateFrameAt (I := I) x₀) t x l i j))‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_bound_christoffel_evolution_rhs_by_nablaRic_on_compact R x₀ hK hchart B
  refine ⟨C * max KShi 0, mul_nonneg hC (le_max_right _ _), ?_⟩
  intro S hmetric hShi t ht x hx i j k
  exact (hbound S t (hmetric t ht) x hx i j k).trans
    (mul_le_mul_of_nonneg_left ((hShi 1 le_rfl 0 t ht x hx).trans
      (le_max_left _ _)) hC)

end DifferentialGeometry.RicciFlow

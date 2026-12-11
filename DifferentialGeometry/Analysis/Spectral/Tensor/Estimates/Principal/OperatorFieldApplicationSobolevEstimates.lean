module

public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.OperatorField.LpProduct
public import DifferentialGeometry.Analysis.Sobolev.OperatorField.ApplicationTame

public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Sobolev

namespace DifferentialGeometry.Analysis.Spectral

open scoped ContDiff _root_.Manifold _root_.Topology BigOperators
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private theorem grad_iteratedCovGrad2_norm
    (g : SmoothRiemannianMetric I M) (s : ℕ) (U : SmoothCcTensor g 0 s) :
    ‖iteratedCovGrad (I := I) g 0 (s + 2) 1
        (iteratedCovGrad (I := I) g 0 s 2 U)‖ =
      ‖iteratedCovGrad (I := I) g 0 s 3 U‖ := by
  have hsq :
      ‖iteratedCovGrad (I := I) g 0 (s + 2) 1
          (iteratedCovGrad (I := I) g 0 s 2 U)‖ ^ 2 =
        ‖iteratedCovGrad (I := I) g 0 s 3 U‖ ^ 2 := by
    rw [← DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g
        (iteratedCovGrad (I := I) g 0 (s + 2) 1
          (iteratedCovGrad (I := I) g 0 s 2 U)),
      ← DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm
        (I := I) (M := M) g (iteratedCovGrad (I := I) g 0 s 3 U),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
        (I := I) (M := M) g ((s + 2) + 1)
        (iteratedCovGrad (I := I) g 0 (s + 2) 1
          (iteratedCovGrad (I := I) g 0 s 2 U)),
      Integration.L2.Tensor.tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq
        (I := I) (M := M) g (s + 3)
        (iteratedCovGrad (I := I) g 0 s 3 U)]
    refine MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall (fun x => ?_))
    simpa only [Nat.add_assoc, Nat.reduceAdd] using
      Calculus.CovariantDerivative.riemannianFiberNormSq_iteratedCovGrad_comp (I := I) (M := M) g 0 s 2 1 U x
  nlinarith [norm_nonneg
    (iteratedCovGrad (I := I) g 0 (s + 2) 1
      (iteratedCovGrad (I := I) g 0 s 2 U)),
    norm_nonneg (iteratedCovGrad (I := I) g 0 s 3 U)]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem operatorFieldApplication_grad_of_grid
    (g : SmoothRiemannianMetric I M) (s c : ℕ) (Cg : ℝ) (hCg : 0 ≤ Cg)
    (Φ : SmoothCcTensor g (s + 2) c) (V : SmoothCcTensor g 0 (s + 1))
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgridInt : MeasureTheory.Integrable
      (fun x => ∑ i ∈ Finset.range 3,
        riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
            ((iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x) *
          ∑ l ∈ Finset.range (3 - i),
            riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
              ((iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x))
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := I) (M := M) g))
    (hgridBd :
      (∫ x, (∑ i ∈ Finset.range 3,
          riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
              ((iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x) *
            ∑ l ∈ Finset.range (3 - i),
              riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
                ((iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x))
        ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
          (I := I) (M := M) g)) ≤
        Cg * A ^ 2 * B ^ 2) :
    ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
        (covGrad (I := I) (M := M) g (s + 2) c Φ)
        (covGrad (I := I) (M := M) g 0 (s + 1) V)‖ ≤
      Real.sqrt Cg * A * B := by
  classical
  let grid : M → ℝ := fun x =>
    ∑ i ∈ Finset.range 3,
      riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
          ((iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x) *
        ∑ l ∈ Finset.range (3 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
            ((iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x)
  have hgrid_int' : MeasureTheory.Integrable grid
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := I) (M := M) g) := by
    simpa [grid] using hgridInt
  have hgrid_bound' :
      (∫ x, grid x ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := I) (M := M) g)) ≤ Cg * A ^ 2 * B ^ 2 := by
    simpa [grid] using hgridBd
  have hcross : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + 1) x
          ((covGrad (I := I) (M := M) g (s + 2) c Φ).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 2) x
          ((covGrad (I := I) (M := M) g 0 (s + 1) V).toSection x) ≤
        grid x := by
    intro x
    let f : ℕ → ℝ := fun i =>
      riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
        ((iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x)
    let q : ℕ → ℝ := fun l =>
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
        ((iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x)
    have hf : ∀ i, 0 ≤ f i := fun i =>
      riemannianFiberNormSq_nonneg
        (I := I) (M := M) g (s + 2) (c + i) x _
    have hq : ∀ l, 0 ≤ q l := fun l =>
      riemannianFiberNormSq_nonneg
        (I := I) (M := M) g 0 ((s + 1) + l) x _
    have hinner : q 1 ≤ ∑ l ∈ Finset.range (3 - 1), q l :=
      Finset.single_le_sum (fun l _ => hq l) (by norm_num)
    have houter :
        f 1 * (∑ l ∈ Finset.range (3 - 1), q l) ≤
          ∑ i ∈ Finset.range 3,
            f i * ∑ l ∈ Finset.range (3 - i), q l :=
      Finset.single_le_sum
        (f := fun i => f i * ∑ l ∈ Finset.range (3 - i), q l)
        (fun i _ => mul_nonneg (hf i) (Finset.sum_nonneg (fun l _ => hq l)))
        (by norm_num)
    have hpick : f 1 * q 1 ≤
        ∑ i ∈ Finset.range 3,
          f i * ∑ l ∈ Finset.range (3 - i), q l :=
      (mul_le_mul_of_nonneg_left hinner (hf 1)).trans houter
    simpa [grid, f, q, iteratedCovGrad_succ] using hpick
  let Z : SmoothCcTensor g 0 (c + 1) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
      (covGrad (I := I) (M := M) g (s + 2) c Φ)
      (covGrad (I := I) (M := M) g 0 (s + 1) V)
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + 1) x
          (Z.toSection x) ≤ grid x := by
    intro x
    dsimp [Z]
    exact (DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 0 (s + 2) (c + 1) x _ _).trans (hcross x)
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + 1) Z grid hgrid_int' hpt
  have hsq' : ‖Z‖ ^ 2 ≤ Cg * A ^ 2 * B ^ 2 := hsq.trans hgrid_bound'
  change ‖Z‖ ≤ Real.sqrt Cg * A * B
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hCg]
  simpa [mul_assoc] using hsq'

theorem operatorFieldApplication_grad_l2
    (g : SmoothRiemannianMetric I M) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + 2) c)
        (V : SmoothCcTensor g 0 (s + 1)) (A B : ℝ),
        0 ≤ A → 0 ≤ B →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (s + 2) c x
              (Φ.toSection x) ≤ A ^ 2) →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
              (V.toSection x) ≤ B ^ 2) →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 (s + 1) j V‖ ^ 2) ≤ B ^ 2 →
        ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
            (covGrad (I := I) (M := M) g (s + 2) c Φ)
            (covGrad (I := I) (M := M) g 0 (s + 1) V)‖ ≤
          C * A * B := by
  classical
  obtain ⟨Cg, hCg, hgrid⟩ :=
    exists_integrated_iteratedCovGrad_diagonalProductGrid_twoTerm_rs_le
      (I := I) (M := M) g (s + 2) 0 c (s + 1) 2
  refine ⟨Real.sqrt (2 * Cg), Real.sqrt_nonneg _, ?_⟩
  intro Φ V A B hA hB hΦsup hVsup hΦjet hVjet
  let grid : M → ℝ := fun x =>
    ∑ i ∈ Finset.range 3,
      riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
          ((iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x) *
        ∑ l ∈ Finset.range (3 - i),
          riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
            ((iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x)
  obtain ⟨hgrid_int, hgrid_bound⟩ :=
    hgrid Φ V A B hA hB hΦsup hVsup
  have hgrid_int' : MeasureTheory.Integrable grid
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := I) (M := M) g) := by
    simpa [grid] using hgrid_int
  have hgrid_bound' :
      (∫ x, grid x ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
        (I := I) (M := M) g)) ≤
        Cg * (B ^ 2 * ∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g (s + 2) c i Φ‖ ^ 2 +
            A ^ 2 * ∑ l ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 0 (s + 1) l V‖ ^ 2) := by
    simpa [grid] using hgrid_bound
  have hcross : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + 1) x
          ((covGrad (I := I) (M := M) g (s + 2) c Φ).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g 0 (s + 2) x
          ((covGrad (I := I) (M := M) g 0 (s + 1) V).toSection x) ≤
        grid x := by
    intro x
    let f : ℕ → ℝ := fun i =>
      riemannianFiberNormSq (I := I) (M := M) g (s + 2) (c + i) x
        ((iteratedCovGrad (I := I) g (s + 2) c i Φ).toSection x)
    let q : ℕ → ℝ := fun l =>
      riemannianFiberNormSq (I := I) (M := M) g 0 ((s + 1) + l) x
        ((iteratedCovGrad (I := I) g 0 (s + 1) l V).toSection x)
    have hf : ∀ i, 0 ≤ f i := fun i =>
      riemannianFiberNormSq_nonneg
        (I := I) (M := M) g (s + 2) (c + i) x _
    have hq : ∀ l, 0 ≤ q l := fun l =>
      riemannianFiberNormSq_nonneg
        (I := I) (M := M) g 0 ((s + 1) + l) x _
    have hinner : q 1 ≤ ∑ l ∈ Finset.range (3 - 1), q l :=
      Finset.single_le_sum (fun l _ => hq l) (by norm_num)
    have houter :
        f 1 * (∑ l ∈ Finset.range (3 - 1), q l) ≤
          ∑ i ∈ Finset.range 3,
            f i * ∑ l ∈ Finset.range (3 - i), q l :=
      Finset.single_le_sum
        (f := fun i => f i * ∑ l ∈ Finset.range (3 - i), q l)
        (fun i _ => mul_nonneg (hf i) (Finset.sum_nonneg (fun l _ => hq l)))
        (by norm_num)
    have hpick : f 1 * q 1 ≤
        ∑ i ∈ Finset.range 3,
          f i * ∑ l ∈ Finset.range (3 - i), q l :=
      (mul_le_mul_of_nonneg_left hinner (hf 1)).trans houter
    simpa [grid, f, q, iteratedCovGrad_succ] using hpick
  let Z : SmoothCcTensor g 0 (c + 1) :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
      (covGrad (I := I) (M := M) g (s + 2) c Φ)
      (covGrad (I := I) (M := M) g 0 (s + 1) V)
  have hpt : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (c + 1) x
          (Z.toSection x) ≤ grid x := by
    intro x
    dsimp [Z]
    exact (DifferentialGeometry.Geometry.Connection.OperatorField.riemannianFiberNormSq_compRS_le_mul
      (I := I) (M := M) g 0 (s + 2) (c + 1) x _ _).trans (hcross x)
  have hsq := Integration.L2.Tensor.normSq_le_integral_of_pointwise_fiberNormSq_le_rs
    (I := I) (M := M) g 0 (c + 1) Z grid hgrid_int' hpt
  have hleft :
      B ^ 2 * (∑ i ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g (s + 2) c i Φ‖ ^ 2) ≤
        B ^ 2 * A ^ 2 :=
    mul_le_mul_of_nonneg_left hΦjet (sq_nonneg B)
  have hright :
      A ^ 2 * (∑ l ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 (s + 1) l V‖ ^ 2) ≤
        A ^ 2 * B ^ 2 :=
    mul_le_mul_of_nonneg_left hVjet (sq_nonneg A)
  have hsq' : ‖Z‖ ^ 2 ≤ 2 * Cg * A ^ 2 * B ^ 2 := by
    calc
      ‖Z‖ ^ 2 ≤ ∫ x, grid x
          ∂(DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure
            (I := I) (M := M) g) := hsq
      _ ≤ Cg * (B ^ 2 * ∑ i ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g (s + 2) c i Φ‖ ^ 2 +
            A ^ 2 * ∑ l ∈ Finset.range 3,
              ‖iteratedCovGrad (I := I) g 0 (s + 1) l V‖ ^ 2) := hgrid_bound'
      _ ≤ Cg * (2 * A ^ 2 * B ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hCg
        nlinarith [hleft, hright]
      _ = 2 * Cg * A ^ 2 * B ^ 2 := by ring
  change ‖Z‖ ≤ Real.sqrt (2 * Cg) * A * B
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Cg)]
  simpa [mul_assoc] using hsq'

theorem operatorFieldApplication_c1_h2_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (U : SmoothCcTensor g 0 r) (B0 B1 : ℝ),
        0 ≤ B0 → 0 ≤ B1 →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r c x
              (Φ.toSection x) ≤ B0 ^ 2) →
        ‖covGrad (I := I) (M := M) g r c Φ‖ ≤ B1 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r c Φ U)‖ ≤
          C * (B0 + B1) *
            ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g r (2 : ℝ) U‖ := by
  classical
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g c 1
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g r 2
  obtain ⟨Cpt, hCpt, hpt⟩ := hs2_fiber_sq (I := I) (M := M) hDim g r
  let d : ℝ := Module.finrank ℝ E
  let sd : ℝ := Real.sqrt d
  let K : ℝ := Cin + Cpt + sd * Cin
  refine ⟨Csp * K, by
    dsimp [K, sd, d]
    positivity, ?_⟩
  intro Φ U B0 B1 hB0 hB1 hΦsup hΦ1
  let B : ℝ := B0 + B1
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g r (2 : ℝ) U‖
  let Y : SmoothCcTensor g 0 c := DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r c Φ U
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hN : 0 ≤ N := norm_nonneg _
  have hB0sq : B0 ^ 2 ≤ B ^ 2 := by
    apply pow_le_pow_left₀ hB0 _ 2
    dsimp [B]
    linarith
  have hΦsupB : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g r c x
          (Φ.toSection x) ≤ B ^ 2 := fun x => (hΦsup x).trans hB0sq
  have hΦ1B : ‖covGrad (I := I) (M := M) g r c Φ‖ ≤ B := by
    apply hΦ1.trans
    dsimp [B]
    linarith
  have hJ :
      ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g 0 r j U‖ ≤ Cin * N := by
    simpa [N] using hin U
  have hU0 : ‖U‖ ≤ Cin * N := by
    have hpick : ‖iteratedCovGrad (I := I) g 0 r 0 U‖ ≤ Cin * N :=
      (Finset.single_le_sum
        (f := fun j => ‖iteratedCovGrad (I := I) g 0 r j U‖)
        (fun j _ => norm_nonneg _) (by norm_num)).trans hJ
    simpa only [iteratedCovGrad_zero] using hpick
  have hU1 : ‖covGrad (I := I) (M := M) g 0 r U‖ ≤ Cin * N := by
    have hpick : ‖iteratedCovGrad (I := I) g 0 r 1 U‖ ≤ Cin * N :=
      (Finset.single_le_sum
        (f := fun j => ‖iteratedCovGrad (I := I) g 0 r j U‖)
        (fun j _ => norm_nonneg _) (by norm_num)).trans hJ
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.zero_add,
      Nat.add_zero] using hpick
  have hUsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 r x (U.toSection x) ≤
        (Cpt * N) ^ 2 := by
    intro x
    simpa only [N, mul_pow] using hpt U x
  have hcross :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (c + 1)
          (covGrad (I := I) (M := M) g r c Φ) U‖ ≤ Cpt * B * N := by
    have hc := operatorFieldApplication_l2_right
      (I := I) (M := M) g r (c + 1)
      (covGrad (I := I) (M := M) g r c Φ) U
      (Cpt * N) (mul_nonneg hCpt hN) hUsup
    calc
      _ ≤ ‖covGrad (I := I) (M := M) g r c Φ‖ * (Cpt * N) := hc
      _ ≤ B * (Cpt * N) := mul_le_mul_of_nonneg_right hΦ1B (mul_nonneg hCpt hN)
      _ = Cpt * B * N := by ring
  have hslotSup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g (r + 1) (c + 1) x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ).toSection x) ≤
        (sd * B) ^ 2 := by
    intro x
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g r c Φ x]
    calc
      (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g r c x (Φ.toSection x)
          ≤ (Module.finrank ℝ E : ℝ) * B ^ 2 :=
        mul_le_mul_of_nonneg_left (hΦsupB x) (Nat.cast_nonneg _)
      _ = (sd * B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by dsimp [d]; positivity : 0 ≤ d)]
  have hY0 : ‖Y‖ ≤ Cin * B * N := by
    have h0 := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g r c Φ U B hB hΦsupB
    dsimp [Y]
    calc
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r c Φ U‖ ≤ B * ‖U‖ := h0
      _ ≤ B * (Cin * N) := mul_le_mul_of_nonneg_left hU0 hB
      _ = Cin * B * N := by ring
  have hslot :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (c + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ)
          (covGrad (I := I) (M := M) g 0 r U)‖ ≤ sd * Cin * B * N := by
    have hs := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g (r + 1) (c + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ)
      (covGrad (I := I) (M := M) g 0 r U)
      (sd * B) (mul_nonneg (Real.sqrt_nonneg _) hB) hslotSup
    calc
      _ ≤ (sd * B) * ‖covGrad (I := I) (M := M) g 0 r U‖ := hs
      _ ≤ (sd * B) * (Cin * N) :=
        mul_le_mul_of_nonneg_left hU1 (mul_nonneg (Real.sqrt_nonneg _) hB)
      _ = sd * Cin * B * N := by ring
  have hY1 :
      ‖covGrad (I := I) (M := M) g 0 c Y‖ ≤
        (Cpt + sd * Cin) * B * N := by
    rw [show covGrad (I := I) (M := M) g 0 c Y =
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (c + 1)
            (covGrad (I := I) (M := M) g r c Φ) U +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (c + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ)
            (covGrad (I := I) (M := M) g 0 r U) by
      dsimp [Y]
      exact DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g r c Φ U]
    calc
      _ ≤ ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r (c + 1)
              (covGrad (I := I) (M := M) g r c Φ) U‖ +
            ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (r + 1) (c + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g r c Φ)
              (covGrad (I := I) (M := M) g 0 r U)‖ := norm_add_le _ _
      _ ≤ Cpt * B * N + sd * Cin * B * N := add_le_add hcross hslot
      _ = (Cpt + sd * Cin) * B * N := by ring
  have hspec :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ) Y‖ ≤
        Csp * (‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖) := by
    rw [← show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num]
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero] using hsp Y
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ) Y‖ ≤ _
  calc
    _ ≤ Csp * (‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖) := hspec
    _ ≤ Csp * ((Cin + (Cpt + sd * Cin)) * B * N) :=
      mul_le_mul_of_nonneg_left (by
        calc
          ‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖
              ≤ Cin * B * N + (Cpt + sd * Cin) * B * N := add_le_add hY0 hY1
          _ = (Cin + (Cpt + sd * Cin)) * B * N := by ring) hCsp
    _ = (Csp * K) * (B0 + B1) * N := by dsimp [B, K]; ring

theorem operatorFieldApplication_h2_h2_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (r c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g r c) (U : SmoothCcTensor g 0 r) (A : ℝ),
        0 ≤ A →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g r c x
              (Φ.toSection x) ≤ A ^ 2) →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r c Φ U)‖ ≤
          C * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g r (2 : ℝ) U‖ := by
  obtain ⟨C, hC, hbound⟩ := operatorFieldApplication_c1_h2_h1 (I := I) (M := M) hDim g r c
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro Φ U A hA hΦsup hΦjet
  have hΦ1sq :
      ‖covGrad (I := I) (M := M) g r c Φ‖ ^ 2 ≤ A ^ 2 := by
    have hpick : ‖iteratedCovGrad (I := I) g r c 1 Φ‖ ^ 2 ≤
        ∑ j ∈ Finset.range 3, ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun j => ‖iteratedCovGrad (I := I) g r c j Φ‖ ^ 2)
        (fun j _ => sq_nonneg _) (by norm_num)
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.zero_add,
      Nat.add_zero] using
      hpick.trans hΦjet
  have hΦ1 : ‖covGrad (I := I) (M := M) g r c Φ‖ ≤ A := by
    nlinarith [norm_nonneg (covGrad (I := I) (M := M) g r c Φ)]
  calc
    _ ≤ C * (A + A) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g r (2 : ℝ) U‖ :=
      hbound Φ U A A hA hA hΦsup hΦ1
    _ = (2 * C) * A *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g r (2 : ℝ) U‖ := by ring

theorem operatorFieldApplication_h2_cov_h1
    (hDim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric I M) (s c : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Φ : SmoothCcTensor g (s + 2) c) (U : SmoothCcTensor g 0 (s + 1))
        (A : ℝ),
        0 ≤ A →
        (∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g (s + 2) c x
              (Φ.toSection x) ≤ A ^ 2) →
        (∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g (s + 2) c j Φ‖ ^ 2) ≤ A ^ 2 →
        ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ
              (covGrad (I := I) (M := M) g 0 (s + 1) U))‖ ≤
          C * A * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g (s + 1) (2 : ℝ) U‖ := by
  classical
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) g c 1
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) g (s + 1) 2
  obtain ⟨Cpt, hCpt, hpt⟩ := hs2_fiber_sq (I := I) (M := M) hDim g (s + 1)
  obtain ⟨Cjet, hCjet, hjet⟩ := hs2_low2 (I := I) (M := M) g (s + 1)
  obtain ⟨Ccr, hCcr, hcr⟩ := operatorFieldApplication_grad_l2 (I := I) (M := M) g s c
  let Cu : ℝ := Cpt + Cjet
  let d : ℝ := Module.finrank ℝ E
  let sd : ℝ := Real.sqrt d
  let K : ℝ := Cin + Ccr * Cu + sd * Cin
  refine ⟨Csp * K, by
    dsimp [K, sd, d, Cu]
    positivity, ?_⟩
  intro Φ U A hA hΦsup hΦjet
  let N : ℝ := ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g (s + 1) (2 : ℝ) U‖
  let W : SmoothCcTensor g 0 (s + 2) :=
    covGrad (I := I) (M := M) g 0 (s + 1) U
  let Y : SmoothCcTensor g 0 c :=
    DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ W
  have hN : 0 ≤ N := norm_nonneg _
  have hCu : 0 ≤ Cu := by dsimp [Cu]; positivity
  have hCpt_le : Cpt ≤ Cu := by dsimp [Cu]; linarith
  have hCjet_le : Cjet ≤ Cu := by dsimp [Cu]; linarith
  have hJ :
      ∑ j ∈ Finset.range 3,
          ‖iteratedCovGrad (I := I) g 0 (s + 1) j U‖ ≤ Cin * N := by
    simpa [N] using hin U
  have hW0 : ‖W‖ ≤ Cin * N := by
    have hpick : ‖iteratedCovGrad (I := I) g 0 (s + 1) 1 U‖ ≤ Cin * N :=
      (Finset.single_le_sum
        (f := fun j => ‖iteratedCovGrad (I := I) g 0 (s + 1) j U‖)
        (fun j _ => norm_nonneg _) (by norm_num)).trans hJ
    simpa [W, iteratedCovGrad_succ] using hpick
  have hW1 :
      ‖covGrad (I := I) (M := M) g 0 (s + 2) W‖ ≤ Cin * N := by
    have hpick : ‖iteratedCovGrad (I := I) g 0 (s + 1) 2 U‖ ≤ Cin * N :=
      (Finset.single_le_sum
        (f := fun j => ‖iteratedCovGrad (I := I) g 0 (s + 1) j U‖)
        (fun j _ => norm_nonneg _) (by norm_num)).trans hJ
    calc
      ‖covGrad (I := I) (M := M) g 0 (s + 2) W‖ =
          ‖iteratedCovGrad (I := I) g 0 ((s + 1) + 1) 1
            (iteratedCovGrad (I := I) g 0 (s + 1) 1 U)‖ := by
              simp only [W, iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero]
      _ = ‖iteratedCovGrad (I := I) g 0 (s + 1) (1 + 1) U‖ :=
        iteratedCovGrad_comp_norm (I := I) (M := M) g (s + 1) 1 1 U
      _ ≤ Cin * N := by norm_num at hpick ⊢; exact hpick
  have hUsup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          (U.toSection x) ≤ (Cu * N) ^ 2 := by
    intro x
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 (s + 1) x
          (U.toSection x) ≤ Cpt ^ 2 * N ^ 2 := by simpa [N] using hpt U x
      _ = (Cpt * N) ^ 2 := by ring
      _ ≤ (Cu * N) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCpt hN)
          (mul_le_mul_of_nonneg_right hCpt_le hN) 2
  have hUjet :
      (∑ j ∈ Finset.range 3,
        ‖iteratedCovGrad (I := I) g 0 (s + 1) j U‖ ^ 2) ≤
          (Cu * N) ^ 2 := by
    calc
      _ ≤ (Cjet * N) ^ 2 := by simpa [N] using hjet U
      _ ≤ (Cu * N) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hCjet hN)
          (mul_le_mul_of_nonneg_right hCjet_le hN) 2
  have hcross :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
          (covGrad (I := I) (M := M) g (s + 2) c Φ) W‖ ≤
        Ccr * A * (Cu * N) := by
    simpa [W] using hcr Φ U A (Cu * N) hA (mul_nonneg hCu hN)
      hΦsup hUsup hΦjet hUjet
  have hslotSup : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g
          ((s + 2) + 1) (c + 1) x
          ((DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 2) c Φ).toSection x) ≤
        (sd * A) ^ 2 := by
    intro x
    rw [riemannianFiberNormSq_slotExtend_eq (I := I) (M := M) g (s + 2) c Φ x]
    calc
      (Module.finrank ℝ E : ℝ) *
          riemannianFiberNormSq (I := I) (M := M) g (s + 2) c x
            (Φ.toSection x)
          ≤ (Module.finrank ℝ E : ℝ) * A ^ 2 :=
        mul_le_mul_of_nonneg_left (hΦsup x) (Nat.cast_nonneg _)
      _ = (sd * A) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by dsimp [d]; positivity : 0 ≤ d)]
  have hY0 : ‖Y‖ ≤ Cin * A * N := by
    have h0 := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g (s + 2) c Φ W A hA hΦsup
    dsimp [Y]
    calc
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) c Φ W‖ ≤ A * ‖W‖ := h0
      _ ≤ A * (Cin * N) := mul_le_mul_of_nonneg_left hW0 hA
      _ = Cin * A * N := by ring
  have hslot :
      ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g ((s + 2) + 1) (c + 1)
          (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 2) c Φ)
          (covGrad (I := I) (M := M) g 0 (s + 2) W)‖ ≤
        sd * Cin * A * N := by
    have hs := operatorFieldApply_l2_le_of_pointwise_fiberNormSq_bound_left
      (I := I) (M := M) g ((s + 2) + 1) (c + 1)
      (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 2) c Φ)
      (covGrad (I := I) (M := M) g 0 (s + 2) W)
      (sd * A) (mul_nonneg (Real.sqrt_nonneg _) hA) hslotSup
    calc
      _ ≤ (sd * A) *
          ‖covGrad (I := I) (M := M) g 0 (s + 2) W‖ := hs
      _ ≤ (sd * A) * (Cin * N) :=
        mul_le_mul_of_nonneg_left hW1
          (mul_nonneg (Real.sqrt_nonneg _) hA)
      _ = sd * Cin * A * N := by ring
  have hY1 :
      ‖covGrad (I := I) (M := M) g 0 c Y‖ ≤
        (Ccr * Cu + sd * Cin) * A * N := by
    rw [show covGrad (I := I) (M := M) g 0 c Y =
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
            (covGrad (I := I) (M := M) g (s + 2) c Φ) W +
          DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g ((s + 2) + 1) (c + 1)
            (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 2) c Φ)
            (covGrad (I := I) (M := M) g 0 (s + 2) W) by
      dsimp [Y]
      exact DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.covGrad_operatorFieldApply_eq (I := I) (M := M) g (s + 2) c Φ W]
    calc
      _ ≤ ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g (s + 2) (c + 1)
              (covGrad (I := I) (M := M) g (s + 2) c Φ) W‖ +
            ‖DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g ((s + 2) + 1) (c + 1)
              (DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.slotExtend (I := I) (M := M) g (s + 2) c Φ)
              (covGrad (I := I) (M := M) g 0 (s + 2) W)‖ := norm_add_le _ _
      _ ≤ Ccr * A * (Cu * N) + sd * Cin * A * N := add_le_add hcross hslot
      _ = (Ccr * Cu + sd * Cin) * A * N := by ring
  have hspec :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ) Y‖ ≤
        Csp * (‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖) := by
    rw [← show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num]
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, iteratedCovGrad_zero, iteratedCovGrad_succ, Nat.add_zero] using hsp Y
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g c (1 : ℝ) Y‖ ≤ _
  calc
    _ ≤ Csp * (‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖) := hspec
    _ ≤ Csp * ((Cin + (Ccr * Cu + sd * Cin)) * A * N) :=
      mul_le_mul_of_nonneg_left (by
        calc
          ‖Y‖ + ‖covGrad (I := I) (M := M) g 0 c Y‖
              ≤ Cin * A * N + (Ccr * Cu + sd * Cin) * A * N :=
            add_le_add hY0 hY1
          _ = (Cin + (Ccr * Cu + sd * Cin)) * A * N := by ring) hCsp
    _ = (Csp * K) * A * N := by dsimp [K]; ring

theorem Tensor.Estimates.Principal._proof_1_2 : ¬2 < 4 → False := by
  omega

theorem Tensor.Estimates.Principal._proof_1_3 : ¬3 < 4 → False := by
  omega

theorem Tensor.Estimates.Principal._proof_1_4 : ∀ i ≤ 0, ¬i ≤ 1 → False := by
  intro i hi h
  omega

end DifferentialGeometry.Analysis.Spectral

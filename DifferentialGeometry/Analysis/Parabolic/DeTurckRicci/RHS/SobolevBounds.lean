module

public import DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Metric.IntrinsicThirdJet
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
public import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2.TensorSection
public import DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.RawComponentBound
public import DifferentialGeometry.Geometry.Metric.Convergence.Basic

@[expose] public section

section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_nonneg)
open DifferentialGeometry.Analysis.Elliptic

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem exists_uniform_l2_bound_of_raw_component_bound {ι : Type*}
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : ι → SmoothCcTensor g r s) (B : ℝ) (hB : 0 ≤ B)
    (hraw : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
              g r s (S k) α Idx Jdx b| ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι, ‖S k‖ ≤ C := by
  classical
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let R : ℝ≥0∞ := μ Set.univ ^ ((2 : ℝ≥0∞).toReal⁻¹) * ENNReal.ofReal B
  let A : ℝ := R.toReal
  have : IsFiniteMeasure μ := by
    dsimp [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hR_ne : R ≠ (⊤ : ℝ≥0∞) := by
    dsimp [R]
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
      ENNReal.ofReal_ne_top
  have hscalar : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b : M,
        ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
        ‖Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx b‖ ≤ B := by
    intro α hα k b Idx Jdx
    rw [Real.norm_eq_abs]
    by_cases hb : b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)
    · rw [Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_def]
      unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou
      rw [abs_mul, abs_of_nonneg ((chartAtlasPOU I M).nonneg α b)]
      calc
        (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b *
              |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                g r s (S k) α Idx Jdx b|
            ≤ 1 * B := mul_le_mul ((chartAtlasPOU I M).le_one α b)
              (hraw α hα k b hb Idx Jdx) (abs_nonneg _) zero_le_one
        _ = B := one_mul B
    · have hρ : (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) b = 0 :=
        image_eq_zero_of_notMem_tsupport hb
      simp [Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_def, DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou, hρ, hB]
  have hcomponent : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι,
        ∀ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin s → Fin (Module.finrank ℝ E),
            ((eLpNorm (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
              g r s (S k) α Idx Jdx) 2 μ).toReal) ^ 2 ≤ A ^ 2 := by
    intro α hα k Idx Jdx
    have hpt : ∀ b : M,
        ‖Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx b‖ ≤ B := by
      intro b
      exact hscalar α hα k b Idx Jdx
    have hlp : eLpNorm (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx) 2 μ ≤ R := by
      dsimp [R]
      have hmeas : Measurable (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx) :=
        (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar_contMDiff (I := I) (M := M) g r s (S k) α Idx Jdx).continuous.measurable
      exact MeasureTheory.eLpNorm_le_of_ae_bound
        hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall hpt)
    have hreal : (eLpNorm (Spectral.Tensor.Estimates.ChartComponent.tensorChartComponentScalar (I := I) (M := M)
          g r s (S k) α Idx Jdx) 2 μ).toReal ≤ A := by
      dsimp [A]
      exact ENNReal.toReal_mono hR_ne hlp
    exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 hreal
  obtain ⟨C₀, hC₀, hglobal⟩ :=
    Spectral.Tensor.Estimates.ComponentL2.tensorL2Norm_sq_le_const_mul_sum_componentL2Norm_sq
      (I := I) (M := M) g r s
  let Q : ℝ :=
    ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∑ _Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ _Jdx : Fin s → Fin (Module.finrank ℝ E), A ^ 2
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg A
  refine ⟨Real.sqrt (C₀ * Q), Real.sqrt_nonneg _, fun k => ?_⟩
  rw [SmoothCcTensor.norm_def]
  have hnorm : 0 ≤ Integration.L2.Pairing.tensorL2Norm (I := I) (M := M) g r s (S k).toFun := by
    unfold Integration.L2.Pairing.tensorL2Norm
    exact Real.sqrt_nonneg _
  apply (Real.le_sqrt hnorm (mul_nonneg hC₀ hQ)).2
  refine (hglobal (S k)).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  dsimp [Q]
  refine Finset.sum_le_sum fun α hα => ?_
  refine Finset.sum_le_sum fun Idx _ => ?_
  exact Finset.sum_le_sum fun Jdx _ => hcomponent α hα k Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem l2_le_of_raw_sum
    (g : SmoothRiemannianMetric I M) (c N : ℕ) (v : ℕ → ℕ)
    (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : ∀ i, SmoothCcTensor g 0 (v i)) (S : SmoothCcTensor g 0 c),
        (∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          ∀ b ∈ tsupport
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Jdx : Fin c → Fin (Module.finrank ℝ E),
              |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                  g 0 c S α Idx Jdx b| ≤
                B * ∑ i ∈ Finset.range N,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    g 0 (v i) b ((T i).toSection b))) →
        ‖S‖ ≤ C * ∑ i ∈ Finset.range N, ‖T i‖ := by
  classical
  let Sf : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  choose Cα hCα_nn hCα_bound using fun α (_ : α ∈ Sf) =>
    Spectral.Tensor.UniformChartBounds.FiberNorm.riemannianFiberNormSq_le_raw_components_on_pouTsupport
      (I := I) (M := M) g 0 c α
  let Cmax : ℝ := ∑ α ∈ Sf.attach, Cα α.val α.property
  have hCmax : 0 ≤ Cmax := by
    dsimp [Cmax]
    exact Finset.sum_nonneg fun α _ => hCα_nn α.val α.property
  let Q : ℝ :=
    ∑ _Idx : Fin 0 → Fin (Module.finrank ℝ E),
      ∑ _Jdx : Fin c → Fin (Module.finrank ℝ E), (1 : ℝ)
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => zero_le_one
  let K : ℝ := Cmax * Q * B ^ 2 * (N : ℝ)
  have hK : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCmax hQ) (sq_nonneg B))
      (Nat.cast_nonneg N)
  let C : ℝ := Real.sqrt K
  refine ⟨C, Real.sqrt_nonneg _, ?_⟩
  intro T S hraw
  apply Integration.L2.Tensor.tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum
    (I := I) (M := M) g N v T S C (Real.sqrt_nonneg _)
  intro x
  have hsum := Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hexists : ∃ α ∈ Sf,
      0 < ((chartAtlasPOU I M) α : C^∞⟮I, M; ℝ⟯) x := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ α ∈ Sf, ((chartAtlasPOU I M) α : M → ℝ) x = 0 := by
      intro α hα
      have hle := hcon α hα
      have hnn := (chartAtlasPOU I M).nonneg α x
      exact le_antisymm hle hnn
    change ∑ α ∈ Sf, ((chartAtlasPOU I M) α : C^∞⟮I, M; ℝ⟯) x = 1 at hsum
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero] at hsum
    exact zero_ne_one hsum
  obtain ⟨α, hα, hαpos⟩ := hexists
  have hx_tsupp : x ∈ tsupport
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) :=
    subset_tsupport _ (Function.mem_support.mpr (ne_of_gt hαpos))
  set A : ℝ := ∑ i ∈ Finset.range N,
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
      g 0 (v i) x ((T i).toSection x)) with hA_def
  have hA : 0 ≤ A := by
    rw [hA_def]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hCα_le : Cα α hα ≤ Cmax := by
    dsimp [Cmax]
    simpa using Finset.single_le_sum
      (fun β _ => hCα_nn β.val β.property)
      (Finset.mem_attach Sf ⟨α, hα⟩)
  have hraw_sq :
      (∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin c → Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
            g 0 c S α Idx Jdx x) ^ 2) ≤ Q * (B * A) ^ 2 := by
    calc
      (∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin c → Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
              g 0 c S α Idx Jdx x) ^ 2)
          ≤ ∑ _Idx : Fin 0 → Fin (Module.finrank ℝ E),
              ∑ _Jdx : Fin c → Fin (Module.finrank ℝ E), (B * A) ^ 2 := by
        refine Finset.sum_le_sum fun Idx _ => ?_
        refine Finset.sum_le_sum fun Jdx _ => ?_
        have habs := hraw α hα x hx_tsupp Idx Jdx
        rw [← hA_def] at habs
        have hsquare :
            |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                g 0 c S α Idx Jdx x| ^ 2 ≤ (B * A) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hB hA)).2 habs
        simpa only [sq_abs] using hsquare
      _ = Q * (B * A) ^ 2 := by
        dsimp [Q]
        simp only [Finset.sum_mul, one_mul]
  have hpoint :
      riemannianFiberNormSq (I := I) (M := M) g 0 c x (S.toSection x) ≤
        Cmax * Q * (B * A) ^ 2 := by
    calc
      riemannianFiberNormSq (I := I) (M := M) g 0 c x (S.toSection x)
          ≤ Cα α hα *
              (∑ Idx : Fin 0 → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin c → Fin (Module.finrank ℝ E),
                  (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
                    g 0 c S α Idx Jdx x) ^ 2) :=
        hCα_bound α hα S hx_tsupp
      _ ≤ Cα α hα * (Q * (B * A) ^ 2) :=
        mul_le_mul_of_nonneg_left hraw_sq (hCα_nn α hα)
      _ ≤ Cmax * (Q * (B * A) ^ 2) :=
        mul_le_mul_of_nonneg_right hCα_le (mul_nonneg hQ (sq_nonneg _))
      _ = Cmax * Q * (B * A) ^ 2 :=
        (mul_assoc Cmax Q ((B * A) ^ 2)).symm
  have hA_sq : A ^ 2 ≤ (N : ℝ) *
      ∑ i ∈ Finset.range N,
        riemannianFiberNormSq (I := I) (M := M)
          g 0 (v i) x ((T i).toSection x) := by
    rw [hA_def]
    have hcheb := Finset.norm_sum_sq_le_card_mul_sum_norm_sq
      (s := Finset.range N)
      (x := fun i => Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
        g 0 (v i) x ((T i).toSection x)))
    rw [Finset.card_range] at hcheb
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
          g 0 (v i) x ((T i).toSection x)) :=
      Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)
    have hcheb' : (∑ i ∈ Finset.range N,
        Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
          g 0 (v i) x ((T i).toSection x))) ^ 2 ≤
        (N : ℝ) * ∑ i ∈ Finset.range N,
          (Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
            g 0 (v i) x ((T i).toSection x))) ^ 2 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hsum_nn,
        abs_of_nonneg (Real.sqrt_nonneg _)] using hcheb
    refine hcheb'.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 (v i) x _)
  have hcoef : 0 ≤ Cmax * Q * B ^ 2 :=
    mul_nonneg (mul_nonneg hCmax hQ) (sq_nonneg B)
  calc
    riemannianFiberNormSq (I := I) (M := M) g 0 c x (S.toSection x)
        ≤ Cmax * Q * (B * A) ^ 2 := hpoint
    _ = (Cmax * Q * B ^ 2) * A ^ 2 := by
      rw [mul_pow, ← mul_assoc]
    _ ≤ (Cmax * Q * B ^ 2) * ((N : ℝ) *
          ∑ i ∈ Finset.range N,
            riemannianFiberNormSq (I := I) (M := M)
              g 0 (v i) x ((T i).toSection x)) :=
      mul_le_mul_of_nonneg_left hA_sq hcoef
    _ = K * ∑ i ∈ Finset.range N,
          riemannianFiberNormSq (I := I) (M := M)
            g 0 (v i) x ((T i).toSection x) := by
      dsimp [K]
      simp only [mul_assoc]
    _ = C ^ 2 * ∑ i ∈ Finset.range N,
          riemannianFiberNormSq (I := I) (M := M)
            g 0 (v i) x ((T i).toSection x) := by
      rw [show C ^ 2 = K by exact Real.sq_sqrt hK]

end DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS
end
end

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Metric
    DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.MetricJets
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Metric
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.MetricJets

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponentRaw_deTurckRHSSectionBackground
    (gBase g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g) α Idx Jdx b =
      chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1)
        (extChartAt I α b) := by
  simpa only [chartDeTurckRHSComp_def] using
    Intrinsic.DeTurckCoefficients.RHS.tensorChartComponentRaw_deTurckRHSSectionBackground_eq_chartRicciLie
      (I := I) (M := M) gBase g α hb Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponentRaw_deTurckRHSSectionBackground_sub
    (gBase g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g₁ -
          DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g₂) α Idx Jdx b =
      chartDeTurckRHSComp (I := I) gBase g₁ α (Jdx 0) (Jdx 1)
          (extChartAt I α b) -
        chartDeTurckRHSComp (I := I) gBase g₂ α (Jdx 0) (Jdx 1)
          (extChartAt I α b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ
      (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g₂),
    DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_add, DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_smul,
    tensorChartComponentRaw_deTurckRHSSectionBackground (I := I) (M := M) gBase g₁ α hb,
    tensorChartComponentRaw_deTurckRHSSectionBackground (I := I) (M := M) gBase g₂ α hb]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]

theorem chartPushedRaw_deTurckRHSSectionBackground
    (gBase g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (Integration.Measure.Chart.chartPushedRaw I α
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
          (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx))
      (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1) ∘
        (toEuclidean (E := E)).symm)
      (Chart.chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [Integration.Measure.Chart.chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  let b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    DifferentialGeometry.Analysis.Elliptic.toEuclidean_symm_mem_target
      (I := I) hy
  have hb_source : b ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_target
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
      (I := I) α b).2 hb_source
  have hφ : extChartAt I α b = (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  rw [tensorChartComponentRaw_deTurckRHSSectionBackground (I := I) (M := M) gBase g α hb_good]
  simp only [Function.comp_apply, hφ]

theorem euclidPartial_chartPushedRaw_deTurckRHSSectionBackground
    (gBase g : SmoothRiemannianMetric I M) (α : M)
    (d : Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α) :
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) d
        (Integration.Measure.Chart.chartPushedRaw I α
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
            (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx)) y =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
        (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))
        ((toEuclidean (E := E)).symm y) := by
  have hderiv := euclidPartial_congr_of_eqOn_isOpen (E := E) d
    (Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)
    (chartPushedRaw_deTurckRHSSectionBackground (I := I) (M := M) gBase g α Jdx) hy
  calc
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) d
        (Integration.Measure.Chart.chartPushedRaw I α
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
            (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx)) y
        = DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) d
            (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1) ∘
              (toEuclidean (E := E)).symm) y := hderiv
    _ = ((DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))) ∘
            (toEuclidean (E := E)).symm) y :=
      (congrFun (partialDeriv_comp_toEuclidean_symm_eq_euclidPartial
        (E := E) d
        (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))) y).symm
    _ = _ := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
theorem tensorChartComponentRaw_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s (S₁ - S₂) α Idx Jdx b =
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S₁ α Idx Jdx b -
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S₂ α Idx Jdx b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ S₂,
    DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_add, DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_smul]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] in
theorem covDerivLowerOrderTerm_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (y : EuclN) :
    covDerivLowerOrderTerm (I := I) (M := M) g r s (S₁ - S₂) α m Idx Jdx y =
      covDerivLowerOrderTerm (I := I) (M := M) g r s S₁ α m Idx Jdx y -
        covDerivLowerOrderTerm (I := I) (M := M) g r s S₂ α m Idx Jdx y := by
  classical
  rw [covDerivLowerOrderTerm_def, covDerivLowerOrderTerm_def,
    covDerivLowerOrderTerm_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [tensorChartComponentRaw_sub (I := I) (M := M)]
  ring

theorem tensorChartComponentRaw_covGrad_deTurckRHSSectionBackground
    (gBase g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb_source : b ∈ (extChartAt I α).source)
    (Kdx : Fin 3 → Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
        (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2
          (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g)) α
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) (Kdx 0)
          (chartDeTurckRHSComp (I := I) gBase g α
            ((Matrix.vecTail Kdx) 0) ((Matrix.vecTail Kdx) 1))
          (extChartAt I α b) +
        covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
          (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g) α (Kdx 0)
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)))
          (Matrix.vecTail Kdx) (toEuclidean (E := E) (extChartAt I α b)) := by
  let d : Fin (Module.finrank ℝ E) := Kdx 0
  let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
  let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
  have hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α :=
    ⟨extChartAt I α b, (extChartAt I α).map_source hb_source, rfl⟩
  have hround :
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    dsimp [y]
    simpa using (extChartAt I α).left_inv hb_source
  have hcons : (Fin.cons d Jdx : Fin 3 → Fin (Module.finrank ℝ E)) = Kdx :=
    Fin.cons_self_tail Kdx
  have hinv := euclidPartial_chartPushedRaw_eq_covGrad_sub_lowerOrder
    (I := I) (M := M) gBase 2
      (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase g) α d Jdx hy
  rw [hcons, hround] at hinv
  have hderiv := euclidPartial_chartPushedRaw_deTurckRHSSectionBackground (I := I) (M := M) gBase g α d Jdx hy
  have hyround : (toEuclidean (E := E)).symm y = extChartAt I α b := by
    dsimp [y]
    simp
  rw [hyround] at hderiv
  rw [hderiv] at hinv
  simpa only [d, Jdx, y] using (eq_sub_iff_add_eq.mp hinv).symm

theorem deTurckRHS_raw_lipschitz {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
              |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
                (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                  DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))
                α Idx Jdx b| ≤
                B * ∑ i ∈ Finset.range 3,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    gBase 0 (2 + i) b
                    ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
                      (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                        metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
  classical
  choose Cjet hCjet hjet using fun α : M =>
    metricJet2_intrinsic (I := I) (M := M) gBase α
  let CjetAll : ℝ :=
    ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Cjet α
  have hCjetAll : 0 ≤ CjetAll := by
    dsimp [CjetAll]
    exact Finset.sum_nonneg fun α _ => hCjet α
  have hCjet_le : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      Cjet α ≤ CjetAll := by
    intro α hα
    dsimp [CjetAll]
    exact Finset.single_le_sum (fun β _ => hCjet β) hα
  let B : ℝ := D.rhsLip * CjetAll
  have hB : 0 ≤ B := mul_nonneg hD.rhsLip_pos.le hCjetAll
  refine ⟨B, hB, ?_⟩
  intro α hα k₁ k₂ b hb Idx Jdx
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact chartAtlasPOU_isSubordinate I M α hb
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
      (I := I) α b).2 hb_source
  set A : ℝ := ∑ i ∈ Finset.range 3,
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
      gBase 0 (2 + i) b
      ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
        (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
          metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) with hA_def
  have hA : 0 ≤ A := by
    rw [hA_def]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hjet' := hjet α (gSeq k₁) (gSeq k₂) hb
  have hjetAll : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤ CjetAll * A := by
    rw [hA_def]
    exact hjet'.trans (mul_le_mul_of_nonneg_right (hCjet_le α hα)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  rw [tensorChartComponentRaw_deTurckRHSSectionBackground_sub (I := I) (M := M) gBase (gSeq k₁) (gSeq k₂) α hb_good]
  calc
    |chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1)
          (extChartAt I α b) -
        chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1)
          (extChartAt I α b)|
        ≤ D.rhsLip * DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M)
            (gSeq k₁) (gSeq k₂) α (extChartAt I α b) :=
      hD.rhs_lipschitz α hα k₁ k₂ b hb (Jdx 0) (Jdx 1)
    _ ≤ D.rhsLip * (CjetAll * A) :=
      mul_le_mul_of_nonneg_left hjetAll hD.rhsLip_pos.le
    _ = B * ∑ i ∈ Finset.range 3,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
            gBase 0 (2 + i) b
            ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
              (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
      rw [hA_def]
      dsimp [B]
      ring

theorem deTurckRHS_cov_lipschitz {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Kdx : Fin 3 → Fin (Module.finrank ℝ E),
              |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
                (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2
                  (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                    DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)))
                α Idx Kdx b| ≤
                B * ∑ i ∈ Finset.range 4,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    gBase 0 (2 + i) b
                    ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
                      (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                        metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
  classical
  obtain ⟨B₀, hB₀, hraw₀⟩ := DifferentialGeometry.Analysis.Parabolic.deTurckRHS_raw_lipschitz (I := I) (M := M) gBase gSeq D hD
  choose Cjet hCjet hjet using fun α : M =>
    metricJet3_intrinsic (I := I) (M := M) gBase α
  let CjetAll : ℝ :=
    ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Cjet α
  have hCjetAll : 0 ≤ CjetAll := by
    dsimp [CjetAll]
    exact Finset.sum_nonneg fun α _ => hCjet α
  have hCjet_le : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      Cjet α ≤ CjetAll := by
    intro α hα
    dsimp [CjetAll]
    exact Finset.single_le_sum (fun β _ => hCjet β) hα
  choose Cα hCα hCα_bd using fun α : M =>
    exists_lowerOrderCoeff_uniform_boundR
      (I := I) (M := M) gBase 0 2 α 0
  let CΓ : ℝ := ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Cα α
  have hCΓ : 0 ≤ CΓ := by
    dsimp [CΓ]
    exact Finset.sum_nonneg fun α _ => hCα α
  have hcoeff : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ m : Fin (Module.finrank ℝ E),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            ∀ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
                (Fin 2 → Fin (Module.finrank ℝ E)),
              ∀ y ∈ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α,
                |covDerivLowerOrderCoeff (I := I) (M := M)
                  gBase 0 2 α m Idx p.1 Jdx p.2 y| ≤ CΓ := by
    intro α hα m Idx Jdx p y hy
    have h := hCα_bd α m Idx Jdx p 0 (by omega) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (Finset.single_le_sum (f := Cα)
      (fun β _ => hCα β) hα)
  let L : ℝ :=
    ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
      (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * B₀
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg hCΓ hB₀
  let B : ℝ := D.rhsD1Lip * CjetAll + L
  have hB : 0 ≤ B :=
    add_nonneg (mul_nonneg hD.rhsD1Lip_pos.le hCjetAll) hL
  refine ⟨B, hB, ?_⟩
  intro α hα k₁ k₂ b hb Idx Kdx
  have hIdx : Idx = fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)) :=
    Subsingleton.elim _ _
  subst Idx
  let d : Fin (Module.finrank ℝ E) := Kdx 0
  let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
  let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
  set A : ℝ := ∑ i ∈ Finset.range 4,
    Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
      gBase 0 (2 + i) b
      ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
        (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
          metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) with hA_def
  have hA : 0 ≤ A := by
    rw [hA_def]
    exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hA3 : (∑ i ∈ Finset.range 3,
      Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
        gBase 0 (2 + i) b
        ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b))) ≤ A := by
    rw [hA_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) ?_
    intro i _ _
    exact Real.sqrt_nonneg _
  have hb_source : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact chartAtlasPOU_isSubordinate I M α hb
  have hround :
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    dsimp [y]
    simpa using (extChartAt I α).left_inv hb_source
  have hyK : y ∈ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α := by
    dsimp [y]
    exact ⟨extChartAt I α b, ⟨b, hb, rfl⟩, rfl⟩
  have hjet' := hjet α (gSeq k₁) (gSeq k₂) hb
  have hjetAll : DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet3DiffSum (I := I) (M := M)
      (gSeq k₁) (gSeq k₂) α (extChartAt I α b) ≤ CjetAll * A := by
    rw [hA_def]
    exact hjet'.trans (mul_le_mul_of_nonneg_right (hCjet_le α hα)
      (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
  have hlower :
      |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y| ≤ L * A := by
    rw [covDerivLowerOrderTerm_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      (∑ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
          (Fin 2 → Fin (Module.finrank ℝ E)),
          |covDerivLowerOrderCoeff (I := I) (M := M) gBase 0 2 α d
              (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) p.1 Jdx p.2 y *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2
              (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α p.1 p.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))|)
          ≤ ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
              (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * (B₀ * A) :=
        Finset.sum_le_sum fun p _ => by
          rw [abs_mul, hround]
          exact mul_le_mul (hcoeff α hα d _ Jdx p y hyK)
            ((hraw₀ α hα k₁ k₂ b hb p.1 p.2).trans
              (mul_le_mul_of_nonneg_left hA3 hB₀))
            (abs_nonneg _) hCΓ
      _ = L * A := by
        dsimp [L]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hrawcov :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
          (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2
            (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
              DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
            (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2
              (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁))) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b -
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
            (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2
              (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b := by
    rw [covGrad_sub (I := I) (M := M) gBase 0 2]
    exact tensorChartComponentRaw_sub (I := I) (M := M) gBase 0 3 _ _ α _ _ b
  have hcov₁ := tensorChartComponentRaw_covGrad_deTurckRHSSectionBackground (I := I) (M := M)
    gBase (gSeq k₁) α hb_source Kdx
  have hcov₂ := tensorChartComponentRaw_covGrad_deTurckRHSSectionBackground (I := I) (M := M)
    gBase (gSeq k₂) α hb_source Kdx
  have hlower_eq := covDerivLowerOrderTerm_sub (I := I) (M := M) gBase 0 2
    (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁))
    (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
    (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y
  have hcov :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
          (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2
            (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
              DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
              (extChartAt I α b) -
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
              (extChartAt I α b)) +
        covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
          (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
            DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y := by
    rw [hrawcov, hcov₁, hcov₂, hlower_eq]
    dsimp [d, Jdx, y]
    ring
  have hderiv :
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
            (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
            (extChartAt I α b)| ≤ D.rhsD1Lip * (CjetAll * A) :=
    (hD.rhs_d1_lipschitz α hα k₁ k₂ b hb d (Jdx 0) (Jdx 1)).trans
      (mul_le_mul_of_nonneg_left hjetAll hD.rhsD1Lip_pos.le)
  rw [hcov]
  calc
    |(DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
            (extChartAt I α b) -
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
            (extChartAt I α b)) +
      covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y|
        ≤ |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k₁) α (Jdx 0) (Jdx 1))
                (extChartAt I α b) -
            DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k₂) α (Jdx 0) (Jdx 1))
                (extChartAt I α b)| +
          |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
            (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
              DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)) α d
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y| :=
      abs_add_le _ _
    _ ≤ D.rhsD1Lip * (CjetAll * A) + L * A := add_le_add hderiv hlower
    _ = B * ∑ i ∈ Finset.range 4,
          Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
            gBase 0 (2 + i) b
            ((CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i
              (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)) := by
      rw [hA_def]
      dsimp [B]
      ring

theorem deTurckRHS_lipschitz_sobolev_zero {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  classical
  obtain ⟨B₀, hB₀, hraw₀⟩ := DifferentialGeometry.Analysis.Parabolic.deTurckRHS_raw_lipschitz (I := I) (M := M) gBase gSeq D hD
  obtain ⟨C₀, hC₀, hL2₀⟩ := DeTurckRicci.RHS.l2_le_of_raw_sum
    (I := I) (M := M) gBase 2 3 (fun i => 2 + i) B₀ hB₀
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) gBase 2 0
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) gBase 2 2
  refine ⟨Csp * C₀ * Cin, mul_nonneg (mul_nonneg hCsp hC₀) hCin, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  let T : ∀ i : ℕ, SmoothCcTensor gBase 0 (2 + i) := fun i =>
    CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i U
  have hS : ‖S‖ ≤ C₀ * ∑ i ∈ Finset.range 3, ‖T i‖ := by
    apply hL2₀ T S
    intro α hα b hb Idx Jdx
    simpa only [S, U, T] using hraw₀ α hα k₁ k₂ b hb Idx Jdx
  have hout : ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
      Csp * ‖S‖ := by
    have hsp' := hsp S
    have hcast : ((0 : ℕ) : ℝ) = (0 : ℝ) := by norm_num
    rw [hcast] at hsp'
    simpa only [Finset.sum_range_one, CovariantGradient.iteratedCovGrad_zero, Nat.zero_add] using hsp'
  have hinput : ∑ i ∈ Finset.range 3, ‖T i‖ ≤
      Cin * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by
    have hinput' := hin U
    norm_num at hinput' ⊢
    exact hinput'
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖ ≤
    (Csp * C₀ * Cin) *
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ) S‖
        ≤ Csp * ‖S‖ := hout
    _ ≤ Csp * (C₀ * ∑ i ∈ Finset.range 3, ‖T i‖) :=
      mul_le_mul_of_nonneg_left hS hCsp
    _ ≤ Csp * (C₀ *
          (Cin * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinput hC₀) hCsp
    _ = (Csp * C₀ * Cin) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ) U‖ := by ring

theorem deTurckRHS_uniform_H1_bound {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ)
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k))‖ ≤ C := by
  classical
  let S : ι → SmoothCcTensor gBase 0 2 := fun k =>
    DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k)
  have hraw0 : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M)
              gBase 0 2 (S k) α Idx Jdx b| ≤ D.rhsBound := by
    intro α hα k b hb Idx Jdx
    have hb_source : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α hb
    have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
      (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
        (I := I) α b).2 hb_source
    rw [show S k = DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k) from rfl,
      tensorChartComponentRaw_deTurckRHSSectionBackground (I := I) (M := M) gBase (gSeq k) α hb_good]
    exact hD.rhs_bound α hα k b hb (Jdx 0) (Jdx 1)
  obtain ⟨C₀, hC₀, hL2₀⟩ := DeTurckRicci.RHS.exists_uniform_l2_bound_of_raw_component_bound
    (I := I) (M := M) gBase 0 2 S D.rhsBound hD.rhsBound_pos.le hraw0
  choose Cα hCα hCα_bd using fun α : M =>
    exists_lowerOrderCoeff_uniform_boundR
      (I := I) (M := M) gBase 0 2 α 0
  let CΓ : ℝ := ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M), Cα α
  have hCΓ : 0 ≤ CΓ := by
    dsimp [CΓ]
    exact Finset.sum_nonneg fun α _ => hCα α
  have hcoeff : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ m : Fin (Module.finrank ℝ E),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            ∀ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
                (Fin 2 → Fin (Module.finrank ℝ E)),
              ∀ y ∈ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α,
                |covDerivLowerOrderCoeff (I := I) (M := M)
                  gBase 0 2 α m Idx p.1 Jdx p.2 y| ≤ CΓ := by
    intro α hα m Idx Jdx p y hy
    have h := hCα_bd α m Idx Jdx p 0 (by omega) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    refine h.trans ?_
    exact Finset.single_le_sum (f := Cα)
      (fun β _ => hCα β) hα
  let L : ℝ :=
    ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
        (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * D.rhsBound
  have hL : 0 ≤ L := by
    dsimp [L]
    exact Finset.sum_nonneg fun _ _ =>
      mul_nonneg hCΓ hD.rhsBound_pos.le
  let B₁ : ℝ := D.rhsD1Bound + L
  have hB₁ : 0 ≤ B₁ := by
    dsimp [B₁]
    exact add_nonneg hD.rhsD1Bound_pos.le hL
  have hlower : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ m : Fin (Module.finrank ℝ E),
          ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
            |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
              (S k) α m (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx
              (toEuclidean (E := E) (extChartAt I α b))| ≤ L := by
    intro α hα k b hb m Jdx
    have hb_source : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α hb
    have hround :
        (extChartAt I α).symm
          ((toEuclidean (E := E)).symm
            (toEuclidean (E := E) (extChartAt I α b))) = b := by
      simpa using (extChartAt I α).left_inv hb_source
    have hyK : toEuclidean (E := E) (extChartAt I α b) ∈
        Approximation.Density.chartImagePOUTsupport (I := I) (M := M) α :=
      ⟨extChartAt I α b, ⟨b, hb, rfl⟩, rfl⟩
    have hsum :
        (∑ p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
            (Fin 2 → Fin (Module.finrank ℝ E)),
          |covDerivLowerOrderCoeff (I := I) (M := M) gBase 0 2 α m
              (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) p.1 Jdx p.2
              (toEuclidean (E := E) (extChartAt I α b)) *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 2 (S k) α p.1 p.2
              ((extChartAt I α).symm
                ((toEuclidean (E := E)).symm
                  (toEuclidean (E := E) (extChartAt I α b))))|) ≤
          ∑ _p : (Fin 0 → Fin (Module.finrank ℝ E)) ×
            (Fin 2 → Fin (Module.finrank ℝ E)), CΓ * D.rhsBound := by
      exact Finset.sum_le_sum fun p _ => by
        rw [abs_mul, hround]
        exact mul_le_mul (hcoeff α hα m _ Jdx p _ hyK)
          (hraw0 α hα k b hb p.1 p.2) (abs_nonneg _) hCΓ
    rw [covDerivLowerOrderTerm_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans_eq rfl)
  have hraw1 : ∀ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
      ∀ k : ι, ∀ b ∈ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
        ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
          ∀ Kdx : Fin 3 → Fin (Module.finrank ℝ E),
            |DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
              (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 (S k))
              α Idx Kdx b| ≤ B₁ := by
    intro α hα k b hb Idx Kdx
    have hIdx : Idx = fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)) :=
      Subsingleton.elim _ _
    subst Idx
    let d : Fin (Module.finrank ℝ E) := Kdx 0
    let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
    let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
    have hb_source : b ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact chartAtlasPOU_isSubordinate I M α hb
    have hy : y ∈ Chart.chartTargetEuclid (I := I) (M := M) α :=
      ⟨extChartAt I α b, (extChartAt I α).map_source hb_source, rfl⟩
    have hround :
        (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
      dsimp [y]
      simpa using (extChartAt I α).left_inv hb_source
    have hcons : (Fin.cons d Jdx : Fin 3 → Fin (Module.finrank ℝ E)) = Kdx := by
      exact Fin.cons_self_tail Kdx
    have hinv := euclidPartial_chartPushedRaw_eq_covGrad_sub_lowerOrder
      (I := I) (M := M) gBase 2 (S k) α d Jdx hy
    rw [hcons, hround] at hinv
    have hderiv := euclidPartial_chartPushedRaw_deTurckRHSSectionBackground
      (I := I) (M := M) gBase (gSeq k) α d Jdx hy
    have hyround : (toEuclidean (E := E)).symm y = extChartAt I α b := by
      dsimp [y]
      simp
    rw [hyround] at hderiv
    rw [hderiv] at hinv
    have hcov :
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) gBase 0 3
            (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 (S k)) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
          DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k) α
                (Jdx 0) (Jdx 1)) (extChartAt I α b) +
            covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
              (S k) α d (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y := by
      linarith
    rw [hcov]
    calc
      |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
            (chartDeTurckRHSComp (I := I) gBase (gSeq k) α
              (Jdx 0) (Jdx 1)) (extChartAt I α b) +
          covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
            (S k) α d (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y|
          ≤ |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d
              (chartDeTurckRHSComp (I := I) gBase (gSeq k) α
                (Jdx 0) (Jdx 1)) (extChartAt I α b)| +
            |covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
              (S k) α d (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx y| :=
            abs_add_le _ _
      _ ≤ D.rhsD1Bound + L := add_le_add
        (hD.rhs_d1_bound α hα k b hb d (Jdx 0) (Jdx 1))
        (by simpa [y] using hlower α hα k b hb d Jdx)
      _ = B₁ := rfl
  obtain ⟨C₁, hC₁, hL2₁⟩ := DeTurckRicci.RHS.exists_uniform_l2_bound_of_raw_component_bound
    (I := I) (M := M) gBase 0 3
    (fun k => CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 (S k))
    B₁ hB₁ hraw1
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) gBase 2 1
  refine ⟨Csp * (C₀ + C₁), mul_nonneg hCsp (add_nonneg hC₀ hC₁), fun k => ?_⟩
  have hsum : ∑ j ∈ Finset.range (1 + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 j (S k)‖ =
      ‖S k‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 (S k)‖ := by
    rw [show (1 + 1) = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.add_zero]
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) (S k)‖
        ≤ Csp * ∑ j ∈ Finset.range (1 + 1),
            ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 j (S k)‖ := by
              have hcast : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
              rw [hcast]
              exact hsp (S k)
    _ = Csp * (‖S k‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 (S k)‖) := by
      rw [hsum]
    _ ≤ Csp * (C₀ + C₁) :=
      mul_le_mul_of_nonneg_left (add_le_add (hL2₀ k) (hL2₁ k)) hCsp

theorem deTurckRHS_lipschitz_sobolev_one {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ)
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  classical
  obtain ⟨B₀, hB₀, hraw₀⟩ := DifferentialGeometry.Analysis.Parabolic.deTurckRHS_raw_lipschitz (I := I) (M := M) gBase gSeq D hD
  obtain ⟨B₁, hB₁, hraw₁⟩ := DifferentialGeometry.Analysis.Parabolic.deTurckRHS_cov_lipschitz (I := I) (M := M) gBase gSeq D hD
  obtain ⟨C₀, hC₀, hL2₀⟩ := DeTurckRicci.RHS.l2_le_of_raw_sum
    (I := I) (M := M) gBase 2 3 (fun i => 2 + i) B₀ hB₀
  obtain ⟨C₁, hC₁, hL2₁⟩ := DeTurckRicci.RHS.l2_le_of_raw_sum
    (I := I) (M := M) gBase 3 4 (fun i => 2 + i) B₁ hB₁
  obtain ⟨Csp, hCsp, hsp⟩ := TensorHilbert.CovariantJet.spectralNorm_le_iteratedCovGrad_sum (I := I) (M := M) gBase 2 1
  obtain ⟨Cin, hCin, hin⟩ := TensorHilbert.CovariantJet.iteratedCovGrad_sum_le_spectralNorm (I := I) (M := M) gBase 2 3
  refine ⟨Csp * (C₀ + C₁) * Cin,
    mul_nonneg (mul_nonneg hCsp (add_nonneg hC₀ hC₁)) hCin, ?_⟩
  intro k₁ k₂
  let U : SmoothCcTensor gBase 0 2 :=
    metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
      metricCcTensor (I := I) (M := M) gBase (gSeq k₂)
  let S : SmoothCcTensor gBase 0 2 :=
    DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
      DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)
  let T : ∀ i : ℕ, SmoothCcTensor gBase 0 (2 + i) := fun i =>
    CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 i U
  have hS₀ : ‖S‖ ≤ C₀ * ∑ i ∈ Finset.range 3, ‖T i‖ := by
    apply hL2₀ T S
    intro α hα b hb Idx Jdx
    simpa only [S, U, T] using hraw₀ α hα k₁ k₂ b hb Idx Jdx
  have hS₁ : ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖ ≤
      C₁ * ∑ i ∈ Finset.range 4, ‖T i‖ := by
    apply hL2₁ T (CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S)
    intro α hα b hb Idx Kdx
    simpa only [S, U, T] using hraw₁ α hα k₁ k₂ b hb Idx Kdx
  have hsum : ∑ j ∈ Finset.range (1 + 1),
        ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 j S‖ =
      ‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖ := by
    rw [show (1 + 1) = 2 by omega, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [CovariantGradient.iteratedCovGrad_zero, CovariantGradient.iteratedCovGrad_succ, Nat.add_zero]
  have hT34 : (∑ i ∈ Finset.range 3, ‖T i‖) ≤
      ∑ i ∈ Finset.range 4, ‖T i‖ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (by omega)) ?_
    intro i _ _
    exact norm_nonneg (T i)
  have hS₀' : ‖S‖ ≤ C₀ * ∑ i ∈ Finset.range 4, ‖T i‖ :=
    hS₀.trans (mul_le_mul_of_nonneg_left hT34 hC₀)
  have hout :
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖ ≤
        Csp * (‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖) := by
    calc
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖
          ≤ Csp * ∑ j ∈ Finset.range (1 + 1),
              ‖CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 j S‖ := by
        have hcast : (1 : ℝ) = ((1 : ℕ) : ℝ) := by norm_num
        rw [hcast]
        exact hsp S
      _ = Csp * (‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖) := by
        rw [hsum]
  have hpair :
      ‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖ ≤
        (C₀ + C₁) * ∑ i ∈ Finset.range 4, ‖T i‖ := by
    calc
      ‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖
          ≤ C₀ * ∑ i ∈ Finset.range 4, ‖T i‖ +
              C₁ * ∑ i ∈ Finset.range 4, ‖T i‖ := add_le_add hS₀' hS₁
      _ = (C₀ + C₁) * ∑ i ∈ Finset.range 4, ‖T i‖ := by ring
  have hinput : ∑ i ∈ Finset.range 4, ‖T i‖ ≤
      Cin * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖ := by
    have hinput' := hin U
    norm_num at hinput' ⊢
    exact hinput'
  change ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖ ≤
    (Csp * (C₀ + C₁) * Cin) *
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖
  calc
    ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ) S‖
        ≤ Csp * (‖S‖ + ‖CovariantGradient.covGrad (I := I) (M := M) gBase 0 2 S‖) := hout
    _ ≤ Csp * ((C₀ + C₁) * ∑ i ∈ Finset.range 4, ‖T i‖) :=
      mul_le_mul_of_nonneg_left hpair hCsp
    _ ≤ Csp * ((C₀ + C₁) *
          (Cin * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinput (add_nonneg hC₀ hC₁)) hCsp
    _ = (Csp * (C₀ + C₁) * Cin) *
          ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ) U‖ := by ring

theorem deTurckRHS_lipschitz_Hs {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : DifferentialGeometry.Geometry.Metric.Convergence.LowRegularityCoefficientBounds)
    (hD : DifferentialGeometry.Geometry.Metric.Convergence.HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (s : ℝ) (hs : s = 0 ∨ s = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 s
        (DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          DeTurckRicci.RHS.deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) gBase 2 (s + 2)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖ := by
  rcases hs with rfl | rfl
  · rw [show (0 : ℝ) + 2 = (2 : ℝ) by norm_num]
    exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_lipschitz_sobolev_zero (I := I) (M := M) gBase gSeq D hD
  · rw [show (1 : ℝ) + 2 = (3 : ℝ) by norm_num]
    exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_lipschitz_sobolev_one (I := I) (M := M) gBase gSeq D hD

end DifferentialGeometry.Analysis.Parabolic

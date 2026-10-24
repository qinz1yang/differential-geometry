import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Metric.IntrinsicThirdJet
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
import DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ComponentL2.UniformFromRaw
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import DifferentialGeometry.Geometry.Metric.Convergence.Basic
import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.SobolevBounds

open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
    DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
    DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators Matrix

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M]

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] in
private theorem rhs_raw_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (deTurckRHSSectionBackground (I := I) gBase g) α Idx Jdx b =
      chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1)
        (extChartAt I α b) := by
  simpa only [chartDeTurckRHSComp_def] using
    tensorChartComponentRaw_deTurckRHSSectionBackground_eq_chartRicciLie
      (I := I) (M := M) gBase g α hb Idx Jdx

omit [NeZero (Module.finrank ℝ E)] in
private theorem rhs_raw_sub_eq
    (gBase g₁ g₂ : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (Idx : Fin 0 → Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 2
        (deTurckRHSSectionBackground (I := I) gBase g₁ -
          deTurckRHSSectionBackground (I := I) gBase g₂) α Idx Jdx b =
      chartDeTurckRHSComp (I := I) gBase g₁ α (Jdx 0) (Jdx 1)
          (extChartAt I α b) -
        chartDeTurckRHSComp (I := I) gBase g₂ α (Jdx 0) (Jdx 1)
          (extChartAt I α b) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ
      (deTurckRHSSectionBackground (I := I) gBase g₂),
    tensorChartComponentRaw_add, tensorChartComponentRaw_smul,
    rhs_raw_eq (I := I) (M := M) gBase g₁ α hb,
    rhs_raw_eq (I := I) (M := M) gBase g₂ α hb]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]

private theorem rhs_pull_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M)
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) :
    Set.EqOn
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase g) α
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx))
      (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1) ∘
        (toEuclidean (E := E)).symm)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  let b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have hy_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target :=
    DifferentialGeometry.Analysis.Laplacian.MetricExtension.toEuclidean_symm_mem_target
      (I := I) hy
  have hb_source : b ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy_target
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α :=
    (mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
      (I := I) α b).2 hb_source
  have hφ : extChartAt I α b = (toEuclidean (E := E)).symm y :=
    (extChartAt I α).right_inv hy_target
  rw [rhs_raw_eq (I := I) (M := M) gBase g α hb_good]
  simp only [Function.comp_apply, hφ]

private theorem rhs_partial_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M)
    (d : Fin (Module.finrank ℝ E))
    (Jdx : Fin 2 → Fin (Module.finrank ℝ E)) {y : EuclN}
    (hy : y ∈ chartTargetEuclid (I := I) (M := M) α) :
    euclidPartial (E := E) d
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase g) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx)) y =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
        (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))
        ((toEuclidean (E := E)).symm y) := by
  have hderiv := euclidPartial_congr_of_eqOn_isOpen (E := E) d
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (rhs_pull_eq (I := I) (M := M) gBase g α Jdx) hy
  calc
    euclidPartial (E := E) d
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) gBase 0 2
            (deTurckRHSSectionBackground (I := I) gBase g) α
            (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Jdx)) y
        = euclidPartial (E := E) d
            (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1) ∘
              (toEuclidean (E := E)).symm) y := hderiv
    _ = ((DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) d
          (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))) ∘
            (toEuclidean (E := E)).symm) y :=
      (congrFun (partialDeriv_comp_toEuclidean_symm_eq_euclidPartial
        (E := E) d
        (chartDeTurckRHSComp (I := I) gBase g α (Jdx 0) (Jdx 1))) y).symm
    _ = _ := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem rawComp_sub
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) (b : M) :
    tensorChartComponentRaw (I := I) (M := M) g r s (S₁ - S₂) α Idx Jdx b =
      tensorChartComponentRaw (I := I) (M := M) g r s S₁ α Idx Jdx b -
        tensorChartComponentRaw (I := I) (M := M) g r s S₂ α Idx Jdx b := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ S₂,
    tensorChartComponentRaw_add, tensorChartComponentRaw_smul]
  simp only [smul_eq_mul, neg_one_mul, sub_eq_add_neg]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [T2Space M] in
private theorem lowerTerm_sub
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
  rw [rawComp_sub (I := I) (M := M)]
  ring

private theorem rhs_cov_raw_eq
    (gBase g : SmoothRiemannianMetric I M) (α : M) {b : M}
    (hb_source : b ∈ (extChartAt I α).source)
    (Kdx : Fin 3 → Fin (Module.finrank ℝ E)) :
    tensorChartComponentRaw (I := I) (M := M) gBase 0 3
        (covGrad (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase g)) α
        (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E))) Kdx b =
      DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) (Kdx 0)
          (chartDeTurckRHSComp (I := I) gBase g α
            ((Matrix.vecTail Kdx) 0) ((Matrix.vecTail Kdx) 1))
          (extChartAt I α b) +
        covDerivLowerOrderTerm (I := I) (M := M) gBase 0 2
          (deTurckRHSSectionBackground (I := I) gBase g) α (Kdx 0)
          (fun _ : Fin 0 => (0 : Fin (Module.finrank ℝ E)))
          (Matrix.vecTail Kdx) (toEuclidean (E := E) (extChartAt I α b)) := by
  let d : Fin (Module.finrank ℝ E) := Kdx 0
  let Jdx : Fin 2 → Fin (Module.finrank ℝ E) := Matrix.vecTail Kdx
  let y : EuclN := toEuclidean (E := E) (extChartAt I α b)
  have hy : y ∈ chartTargetEuclid (I := I) (M := M) α :=
    ⟨extChartAt I α b, (extChartAt I α).map_source hb_source, rfl⟩
  have hround :
      (extChartAt I α).symm ((toEuclidean (E := E)).symm y) = b := by
    dsimp [y]
    simpa using (extChartAt I α).left_inv hb_source
  have hcons : (Fin.cons d Jdx : Fin 3 → Fin (Module.finrank ℝ E)) = Kdx :=
    Fin.cons_self_tail Kdx
  have hinv := euclidPartial_chartPushedRaw_eq_covGrad_sub_lowerOrder
    (I := I) (M := M) gBase 2
      (deTurckRHSSectionBackground (I := I) gBase g) α d Jdx hy
  rw [hcons, hround] at hinv
  have hderiv := rhs_partial_eq (I := I) (M := M) gBase g α d Jdx hy
  have hyround : (toEuclidean (E := E)).symm y = extChartAt I α b := by
    dsimp [y]
    simp
  rw [hyround] at hderiv
  rw [hderiv] at hinv
  simpa only [d, Jdx, y] using (eq_sub_iff_add_eq.mp hinv).symm

theorem rhs_raw_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Jdx : Fin 2 → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M) gBase 0 2
                (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                  deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))
                α Idx Jdx b| ≤
                B * ∑ i ∈ Finset.range 3,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    gBase 0 (2 + i) b
                    ((iteratedCovGrad (I := I) gBase 0 2 i
                      (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                        metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)):= by
  exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_raw_lipschitz (I := I) (M := M) (ι := ι) gBase gSeq D hD

theorem rhs_cov_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        ∀ k₁ k₂ : ι, ∀ b ∈ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ),
          ∀ Idx : Fin 0 → Fin (Module.finrank ℝ E),
            ∀ Kdx : Fin 3 → Fin (Module.finrank ℝ E),
              |tensorChartComponentRaw (I := I) (M := M) gBase 0 3
                (covGrad (I := I) (M := M) gBase 0 2
                  (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
                    deTurckRHSSectionBackground (I := I) gBase (gSeq k₂)))
                α Idx Kdx b| ≤
                B * ∑ i ∈ Finset.range 4,
                  Real.sqrt (riemannianFiberNormSq (I := I) (M := M)
                    gBase 0 (2 + i) b
                    ((iteratedCovGrad (I := I) gBase 0 2 i
                      (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
                        metricCcTensor (I := I) (M := M) gBase (gSeq k₂))).toSection b)):= by
  exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_cov_lipschitz (I := I) (M := M) (ι := ι) gBase gSeq D hD

theorem rhs_h0_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (0 : ℝ)
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (2 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖:= by
  exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_lipschitz_H0 (I := I) (M := M) (ι := ι) gBase gSeq D hD

theorem deTurck_rhs_sobolev_one_uniform_bound {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ)
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k))‖ ≤ C:= by
  exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_uniform_H1_bound (I := I) (M := M) (ι := ι) gBase gSeq D hD

theorem rhs_h1_lip {ι : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : ι → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k₁ k₂ : ι,
      ‖ccTensorToHs (I := I) (M := M) gBase 2 (1 : ℝ)
        (deTurckRHSSectionBackground (I := I) gBase (gSeq k₁) -
          deTurckRHSSectionBackground (I := I) gBase (gSeq k₂))‖ ≤
        C * ‖ccTensorToHs (I := I) (M := M) gBase 2 (3 : ℝ)
          (metricCcTensor (I := I) (M := M) gBase (gSeq k₁) -
            metricCcTensor (I := I) (M := M) gBase (gSeq k₂))‖:= by
  exact DifferentialGeometry.Analysis.Parabolic.deTurckRHS_lipschitz_H1 (I := I) (M := M) (ι := ι) gBase gSeq D hD

end DifferentialGeometry.RicciFlow

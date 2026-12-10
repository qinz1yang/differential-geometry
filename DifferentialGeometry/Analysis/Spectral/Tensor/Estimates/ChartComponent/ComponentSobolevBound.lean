module

public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.Basic
public import DifferentialGeometry.Geometry.Coordinates.Tensor.Components
public import DifferentialGeometry.Analysis.Spectral.Tensor.Variational.PreHilbert

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def tensorChartComponentScalar
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    M → ℝ :=
  DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
@[simp] lemma tensorChartComponentScalar_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx =
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s S α Idx Jdx := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentScalar_contMDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContMDiff I (𝓘(ℝ, ℝ)) ∞
      (tensorChartComponentScalar (I := I) (M := M) g r s S α Idx Jdx) :=
  DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentPou_contMDiff (I := I) (M := M) g r s S α Idx Jdx

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentScalar_add
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S₁ S₂ : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentScalar (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx =
      (fun x => tensorChartComponentScalar (I := I) (M := M)
          g r s S₁ α Idx Jdx x +
        tensorChartComponentScalar (I := I) (M := M)
          g r s S₂ α Idx Jdx x) := by
  funext x
  unfold tensorChartComponentScalar DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou
  have hraw_add :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s (S₁ + S₂) α Idx Jdx x =
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S₁ α Idx Jdx x +
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S₂ α Idx Jdx x := by
    unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw
    rw [show DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s (S₁ + S₂) α x =
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S₁ α x +
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S₂ α x from by
      unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj
      rw [show (S₁ + S₂).toSection x = S₁.toSection x + S₂.toSection x from
        by rw [SmoothCcTensor.toSection_add]; rfl]
      exact ContinuousLinearMap.map_add _ _ _]
    exact ContinuousLinearMap.map_add _ _ _
  rw [hraw_add]; ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem tensorChartComponentScalar_smul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (c : ℝ) (S : SmoothCcTensor g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    tensorChartComponentScalar (I := I) (M := M) g r s (c • S) α Idx Jdx =
      (fun x => c * tensorChartComponentScalar (I := I) (M := M)
        g r s S α Idx Jdx x) := by
  funext x
  unfold tensorChartComponentScalar DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou
  have hraw_smul :
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s (c • S) α Idx Jdx x =
        c * DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α Idx Jdx x := by
    unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw
    rw [show DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s (c • S) α x =
          c • DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α x from by
      unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj
      rw [show (c • S).toSection x = c • S.toSection x from
        by rw [SmoothCcTensor.toSection_smul]; rfl]
      exact ContinuousLinearMap.map_smul _ _ _]
    rw [ContinuousLinearMap.map_smul]
    rfl
  rw [hraw_smul]; ring

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponent_memWkpChart_one_two
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    MemWkpChart (I := I) (M := M) 1 2
      (tensorChartComponentScalar (I := I) (M := M)
        g r s S.toCcTensor α Idx Jdx) := by
  have hsmooth :=
    tensorChartComponentScalar_contMDiff (I := I) (M := M)
      g r s S.toCcTensor α Idx Jdx
  exact DifferentialGeometry.Analysis.Sobolev.Equivalence.MemWkpChart_of_contMDiff
    (I := I) (M := M) hsmooth

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponentScalar_wkpNormChart_lt_top
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    wkpNormChart (I := I) (M := M) 1 2
      (tensorChartComponentScalar (I := I) (M := M)
        g r s S.toCcTensor α Idx Jdx) < ⊤ := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  exact wkpNormChart_lt_top_of_memWkpChart (I := I) (M := M) hp
    (tensorChartComponent_memWkpChart_one_two
      (I := I) (M := M) g r s S α Idx Jdx)

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponent_wkpNormChart_le_per_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : Variational.SmoothCcTensorH1 g r s) (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧
      wkpNormChart (I := I) (M := M) 1 2
        (tensorChartComponentScalar (I := I) (M := M)
          g r s S.toCcTensor α Idx Jdx) ≤
        ENNReal.ofReal C * (‖S‖₊ + 1) := by
  classical
  have h_lhs_lt_top := tensorChartComponentScalar_wkpNormChart_lt_top
    (I := I) (M := M) g r s S α Idx Jdx
  have h_lhs_ne_top : wkpNormChart (I := I) (M := M) 1 2
      (tensorChartComponentScalar (I := I) (M := M)
        g r s S.toCcTensor α Idx Jdx) ≠ ⊤ := h_lhs_lt_top.ne
  set a : ℝ := (wkpNormChart (I := I) (M := M) 1 2
      (tensorChartComponentScalar (I := I) (M := M)
        g r s S.toCcTensor α Idx Jdx)).toReal with ha_def
  have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
  refine ⟨a + 1, by linarith, ?_⟩
  have h_lhs_eq : wkpNormChart (I := I) (M := M) 1 2
      (tensorChartComponentScalar (I := I) (M := M)
        g r s S.toCcTensor α Idx Jdx) = ENNReal.ofReal a := by
    rw [ha_def]
    exact (ENNReal.ofReal_toReal h_lhs_ne_top).symm
  rw [h_lhs_eq]
  have h1 : ENNReal.ofReal a ≤ ENNReal.ofReal (a + 1) := by
    apply ENNReal.ofReal_le_ofReal; linarith
  have h2 : ENNReal.ofReal (a + 1) ≤ ENNReal.ofReal (a + 1) * (‖S‖₊ + 1) := by
    have h_one_le : (1 : ℝ≥0∞) ≤ ((‖S‖₊ : ℝ≥0∞) + 1) := by
      exact le_add_self
    calc ENNReal.ofReal (a + 1)
        = ENNReal.ofReal (a + 1) * 1 := by rw [mul_one]
      _ ≤ ENNReal.ofReal (a + 1) * (‖S‖₊ + 1) :=
          mul_le_mul_of_nonneg_left h_one_le (by exact zero_le)
  exact h1.trans h2

omit [NeZero (Module.finrank ℝ E)] in
theorem tensorChartComponent_wkpNormChart_le_per_section_forall
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∀ S : Variational.SmoothCcTensorH1 g r s,
      ∃ C : ℝ, 0 ≤ C ∧
        wkpNormChart (I := I) (M := M) 1 2
          (tensorChartComponentScalar (I := I) (M := M)
            g r s S.toCcTensor α Idx Jdx) ≤
          ENNReal.ofReal C * (‖S‖₊ + 1) := fun S =>
  tensorChartComponent_wkpNormChart_le_per_section
    (I := I) (M := M) g r s S α Idx Jdx




end DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChartComponent

end

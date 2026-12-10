module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Matrix

namespace DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

def chartAlphaCoBchange (α : M) (x : M) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of fun i k =>
    (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
      (I := I) x).repr
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
        (I := I) α i x : TangentSpace I x) k

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartAlphaCoBchange_apply
    (α : M) (x : M) (i k : Fin (Module.finrank ℝ E)) :
    chartAlphaCoBchange (I := I) α x i k =
      (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
        (I := I) x).repr
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
          (I := I) α i x : TangentSpace I x) k := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartBasisVecFiber_decompose
    (α : M) (x : M) (i : Fin (Module.finrank ℝ E)) :
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
        (I := I) α i x : TangentSpace I x) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartAlphaCoBchange (I := I) α x i k •
          DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
            (I := I) x k := by
  classical
  have h := (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
    (I := I) x).sum_repr
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
      (I := I) α i x : TangentSpace I x)
  exact h.symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma bilinear_expand_two_sums
    {x : M} (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (n : ℕ) (c d : Fin n → ℝ)
    (u w : Fin n → TangentSpace I x) :
    B (∑ i : Fin n, c i • u i) (∑ j : Fin n, d j • w j) =
      ∑ i : Fin n, ∑ j : Fin n,
        c i * d j * B (u i) (w j) := by
  classical
  have h_outer : B (∑ i : Fin n, c i • u i) =
      ∑ i : Fin n, c i • B (u i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [B.map_smul]
  rw [h_outer]
  rw [sum_apply]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [smul_apply, smul_eq_mul]
  have h_inner : B (u i) (∑ j : Fin n, d j • w j) =
      ∑ j : Fin n, d j * B (u i) (w j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [(B (u i)).map_smul]
    rw [smul_eq_mul]
  rw [h_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

omit [NeZero (Module.finrank ℝ E)] in
theorem chartHessianTensor_eq_changeOfBasis
    [T2Space M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {α x : M}
    (hx : x ∈ (chartAt H α).source)
    (i j : Fin (Module.finrank ℝ E)) :
    chartHessianTensor (I := I) g α f i j x =
      ∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          chartAlphaCoBchange (I := I) α x i a *
            chartAlphaCoBchange (I := I) α x j b *
            chartHessianTensor (I := I) g x f a b x := by
  classical
  have hM_alpha :
      DifferentialGeometry.Geometry.Connection.abstractHessian (I := I) g f x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
          (I := I) α i x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
          (I := I) α j x) =
      chartHessianTensor (I := I) g α f i j x :=
    DifferentialGeometry.Geometry.Connection.chartAlphaMatrixIdentity_holds
      (I := I) g α hf hx i j
  rw [← hM_alpha]
  have hi := chartBasisVecFiber_decompose (I := I) α x i
  have hj := chartBasisVecFiber_decompose (I := I) α x j
  have hM_x :
      DifferentialGeometry.Geometry.Connection.chartHessianMatrixIdentity
        (I := I) g f x :=
    DifferentialGeometry.Geometry.Connection.chartHessianMatrixIdentity_holds
      (I := I) g hf x
  have hExpand :
      DifferentialGeometry.Geometry.Connection.abstractHessian (I := I) g f x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
          (I := I) α i x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber
          (I := I) α j x) =
      ∑ a : Fin (Module.finrank ℝ E),
        ∑ b : Fin (Module.finrank ℝ E),
          chartAlphaCoBchange (I := I) α x i a *
            chartAlphaCoBchange (I := I) α x j b *
            DifferentialGeometry.Geometry.Connection.abstractHessian
              (I := I) g f x
              (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
                (I := I) x a)
              (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
                (I := I) x b) := by
    conv_lhs => rw [hi, hj]
    exact bilinear_expand_two_sums (I := I)
      (DifferentialGeometry.Geometry.Connection.abstractHessian (I := I) g f x)
      (Module.finrank ℝ E)
      (fun a => chartAlphaCoBchange (I := I) α x i a)
      (fun b => chartAlphaCoBchange (I := I) α x j b)
      (fun a => DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
        (I := I) x a)
      (fun b => DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis
        (I := I) x b)
  rw [hExpand]
  refine Finset.sum_congr rfl ?_
  intro a _
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [hM_x a b]


end DifferentialGeometry.Geometry.Operator

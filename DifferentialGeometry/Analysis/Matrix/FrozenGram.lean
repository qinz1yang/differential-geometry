module

public import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.PositiveDefinite.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Basic
public import DifferentialGeometry.Analysis.Matrix.UniformEllipticInverse

@[expose] public section



open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

namespace DifferentialGeometry.Analysis.Matrix

open DifferentialGeometry.RicciFlow

open scoped ContDiff Manifold _root_.Topology BigOperators RealInnerProductSpace
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.Euclidean

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [T2Space M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
  in
private lemma frozenGram_quad
    (g : SmoothRiemannianMetric I M) (alpha b : M)
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (chartInvGramMatrix (I := I) g alpha b) x⟫ =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g alpha b i j * x i * x j := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem frozenGram_posDef {index : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : index → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (alpha : M) (hAlpha : alpha ∈ chartAtlasPOUFinset (I := I) (M := M))
    (k : index) (b : M)
    (hb : b ∈ tsupport
      ((chartAtlasPOU I M alpha : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    (chartInvGramMatrix (I := I) (gSeq k) alpha b).PosDef := by
  have hHerm : ∀ (_ : Unit) (_ : Unit),
      (chartInvGramMatrix (I := I) (gSeq k) alpha b).IsHermitian := by
    intro _ _
    simpa only [chartInvGramMatrix] using
      (DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_isHermitian
        (I := I) (gSeq k) alpha b).inv
  have hEll : ∀ (_ : Unit) (_ : Unit)
      (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      D.ellMin * ‖v‖ ^ 2 ≤ inner ℝ v
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (chartInvGramMatrix (I := I) (gSeq k) alpha b) v) := by
    intro _ _ v
    have h := (hD.elliptic alpha hAlpha k b hb (fun i => v i)).1
    rw [frozenGram_quad (I := I) (gSeq k) alpha b v]
    simpa only [EuclideanSpace.real_norm_sq_eq] using h
  exact DifferentialGeometry.Analysis.posDef_of_uniformlyElliptic
    (κ := Unit) (E := Unit)
    (A := fun _ _ => chartInvGramMatrix (I := I) (gSeq k) alpha b)
    hD.ellMin_pos hHerm hEll () ()

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem frozenGram_bounds {index : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : index → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (alpha : M) (hAlpha : alpha ∈ chartAtlasPOUFinset (I := I) (M := M))
    (k : index) (b : M)
    (hb : b ∈ tsupport
      ((chartAtlasPOU I M alpha : C^∞⟮I, M; ℝ⟯) : M → ℝ))
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    D.ellMin * ‖x‖ ^ 2 ≤
        ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (chartInvGramMatrix (I := I) (gSeq k) alpha b) x⟫ ∧
      ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ)
          (chartInvGramMatrix (I := I) (gSeq k) alpha b) x⟫ ≤
        D.ellMax * ‖x‖ ^ 2 := by
  have hEll := hD.elliptic alpha hAlpha k b hb (fun i => x i)
  constructor
  · rw [EuclideanSpace.real_norm_sq_eq,
      frozenGram_quad (I := I) (gSeq k) alpha b x]
    exact hEll.1
  · rw [EuclideanSpace.real_norm_sq_eq,
      frozenGram_quad (I := I) (gSeq k) alpha b x]
    exact hEll.2

def frozenGramEquiv {index : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : index → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (alpha : M) (hAlpha : alpha ∈ chartAtlasPOUFinset (I := I) (M := M))
    (k : index) (b : M)
    (hb : b ∈ tsupport
      ((chartAtlasPOU I M alpha : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  spdSqrtEquiv (chartInvGramMatrix (I := I) (gSeq k) alpha b)
    (frozenGram_posDef (I := I) gBase gSeq D hD alpha hAlpha k b hb)

omit [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
theorem frozenGram_comp {index : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : index → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (alpha : M) (hAlpha : alpha ∈ chartAtlasPOUFinset (I := I) (M := M))
    (k : index) (b : M)
    (hb : b ∈ tsupport
      ((chartAtlasPOU I M alpha : C^∞⟮I, M; ℝ⟯) : M → ℝ))
    (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    frozenGramEquiv (I := I) gBase gSeq D hD alpha hAlpha k b hb
        (frozenGramEquiv (I := I) gBase gSeq D hD alpha hAlpha k b hb x) =
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (chartInvGramMatrix (I := I) (gSeq k) alpha b) x := by
  exact spdSqrt_comp _ _ x

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem frozenGram_norm_le {index : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : index → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (alpha : M) (hAlpha : alpha ∈ chartAtlasPOUFinset (I := I) (M := M))
    (k : index) (b : M)
    (hb : b ∈ tsupport
      ((chartAtlasPOU I M alpha : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    ‖(frozenGramEquiv (I := I) gBase gSeq D hD alpha hAlpha k b hb :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ ≤ √D.ellMax := by
  apply spdSqrt_norm_le _ _ hD.ellMax_pos.le
  intro x
  exact (frozenGram_bounds (I := I) gBase gSeq D hD alpha hAlpha k b hb x).2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem frozenGram_inv_le {index : Type*}
    (gBase : SmoothRiemannianMetric I M)
    (gSeq : index → SmoothRiemannianMetric I M) (D : LowRegularityCoefficientBounds)
    (hD : HasLowRegularityCoefficientBounds (I := I) gBase gSeq D)
    (alpha : M) (hAlpha : alpha ∈ chartAtlasPOUFinset (I := I) (M := M))
    (k : index) (b : M)
    (hb : b ∈ tsupport
      ((chartAtlasPOU I M alpha : C^∞⟮I, M; ℝ⟯) : M → ℝ)) :
    ‖((frozenGramEquiv (I := I) gBase gSeq D hD alpha hAlpha k b hb).symm :
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ]
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))‖ ≤ (√D.ellMin)⁻¹ := by
  apply spdSqrt_inv_le _ _ hD.ellMin_pos
  intro x
  exact (frozenGram_bounds (I := I) gBase gSeq D hD alpha hAlpha k b hb x).1

end DifferentialGeometry.Analysis.Matrix

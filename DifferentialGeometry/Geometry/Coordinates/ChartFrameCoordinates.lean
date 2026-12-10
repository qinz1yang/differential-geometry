module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.Gram

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Coordinates



open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

noncomputable def chartFrameNormGlobalSmoothCoordMatrix
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) (b : M) : ℝ := by
  classical
  exact
    if h : b ∈ (trivializationAt E (TangentSpace I) α).baseSet then
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α h).repr
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b) k
    else 0

omit [I.Boundaryless] in
private lemma chartFrameNormGlobalSmoothCoordMatrix_of_mem
    (g : SmoothRiemannianMetric I M) (α : M)
    (i k : Fin (Module.finrank ℝ E)) {b : M}
    (hb : b ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b =
      (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hb).repr
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b) k := by
  classical
  unfold chartFrameNormGlobalSmoothCoordMatrix
  rw [dite_eq_left hb]

omit [I.Boundaryless] in
theorem chartFrameNormGlobalSmooth_eq_coordMatrix_sum
    (g : SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E))
    {b : M}
    (hb : b ∈ Connection.chartLeviCivitaGoodSet (I := I) α) :
    ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i :
        Π b : M, TangentSpace I b) b) =
      ∑ k : Fin (Module.finrank ℝ E),
        chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    Connection.chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hsum := (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily (I := I) α hb_base).sum_repr
      ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)
  have hcoerce : ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i :
        Π b : M, TangentSpace I b) b)
      = (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b := rfl
  rw [hcoerce]
  rw [← hsum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [chartFrameNormGlobalSmoothCoordMatrix_of_mem (I := I) (M := M) g α i k hb_base]
  rw [DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisFamily_apply (I := I) α hb_base k]

section LinearAlgebra

variable (g : SmoothRiemannianMetric I M) (α : M) {b : M}

private noncomputable def coordMatrixOf (i k : Fin (Module.finrank ℝ E)) : ℝ :=
  chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b

private noncomputable def coordMatrix :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  Matrix.of (fun i k => coordMatrixOf (I := I) (M := M) g α (b := b) i k)

omit [I.Boundaryless] in
@[simp] private lemma coordMatrix_apply (i k : Fin (Module.finrank ℝ E)) :
    coordMatrix (I := I) (M := M) g α (b := b) i k =
      chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b := rfl

omit [I.Boundaryless] in
private lemma chartFrameNormGlobalSmooth_eq_coord_sum_of_mem
    (i : Fin (Module.finrank ℝ E))
    (hb : b ∈ Connection.chartLeviCivitaGoodSet (I := I) α) :
    (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b =
      ∑ k : Fin (Module.finrank ℝ E),
        coordMatrix (I := I) (M := M) g α (b := b) i k •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b := by
  classical
  have h :=
    chartFrameNormGlobalSmooth_eq_coordMatrix_sum
      (I := I) (M := M) g α i (b := b) hb
  have hcoerce : ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i :
        Π b : M, TangentSpace I b) b)
      = (chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b := rfl
  rw [hcoerce] at h
  rw [h]
  rfl

omit [I.Boundaryless] in
private lemma gram_expand_coordBasis
    (hb : b ∈ Connection.chartLeviCivitaGoodSet (I := I) α)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner b
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α i).toFun b)
        ((chartFrameNormGlobalSmooth (I := I) (M := M) g α j).toFun b) =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        coordMatrix (I := I) (M := M) g α (b := b) i k *
          coordMatrix (I := I) (M := M) g α (b := b) j l *
            DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b k l := by
  classical
  rw [chartFrameNormGlobalSmooth_eq_coord_sum_of_mem (I := I) (M := M) g α i hb]
  rw [chartFrameNormGlobalSmooth_eq_coord_sum_of_mem (I := I) (M := M) g α j hb]
  set v : Fin (Module.finrank ℝ E) → TangentSpace I b :=
    fun k => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b with hv_def
  set a : Fin (Module.finrank ℝ E) → ℝ :=
    fun k => coordMatrix (I := I) (M := M) g α (b := b) i k with ha_def
  set c : Fin (Module.finrank ℝ E) → ℝ :=
    fun l => coordMatrix (I := I) (M := M) g α (b := b) j l with hc_def
  have hL :
      g.inner b (∑ k, a k • v k) =
        ∑ k, a k • g.inner b (v k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [map_smul]
  rw [hL]
  rw [sum_apply]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [smul_apply, smul_eq_mul]
  have hR :
      g.inner b (v k) (∑ l, c l • v l) =
        ∑ l, c l * g.inner b (v k) (v l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [map_smul]; rfl
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply]
  exact (mul_assoc _ _ _).symm

omit [I.Boundaryless] in
private lemma orthonormal_matrix_form_at
    (hb_pou : b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (hb : b ∈ Connection.chartLeviCivitaGoodSet (I := I) α) :
    coordMatrix (I := I) (M := M) g α (b := b) *
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g α b *
          (coordMatrix (I := I) (M := M) g α (b := b)).transpose =
      (1 : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ) := by
  classical
  rw [Matrix.mul_assoc]
  ext i j
  have hexp := gram_expand_coordBasis (I := I) (M := M) g α (b := b) hb i j
  rw [chartFrameNormGlobalSmooth_orthonormal_on_pouTsupportGoodSet
    (I := I) (M := M) g α (b := b) ⟨hb_pou, hb⟩ i j] at hexp
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Eq.trans ?_ hexp.symm
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro l _
  exact (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)

end LinearAlgebra

omit [I.Boundaryless] in
theorem chartFrameNormGlobalSmoothCoordMatrix_orthonormality
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M}
    (hb_pou : b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x))
    (hb : b ∈ Connection.chartLeviCivitaGoodSet (I := I) α)
    (k l : Fin (Module.finrank ℝ E)) :
    (∑ i : Fin (Module.finrank ℝ E),
        chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i k b *
          chartFrameNormGlobalSmoothCoordMatrix (I := I) (M := M) g α i l b) =
      chartInvGramMatrix (I := I) g α b k l := by
  exact congrArg (fun A => A k l)
    (Matrix.transpose_mul_self_eq_inv_of_mul_transpose_mul_eq_one
      (orthonormal_matrix_form_at (I := I) (M := M) g α (b := b) hb_pou hb))



end DifferentialGeometry.Geometry.Coordinates

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Defs
public import DifferentialGeometry.Analysis.Matrix.LoewnerDeterminant

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Matrix
open scoped Manifold ContDiff Matrix MatrixOrder

namespace DifferentialGeometry.Integral.Measure

section MatrixDet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma eigenvalues_le_of_rayleigh
    {A : Matrix ι ι Real} {a : Real} (hA : A.IsHermitian)
    (hray : ∀ v : EuclideanSpace Real ι, ‖v‖ = 1 →
      RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec A ⇑v)) ≤ a) :
    ∀ i, hA.eigenvalues i ≤ a := by
  intro i
  rw [hA.eigenvalues_eq i]
  exact hray (hA.eigenvectorBasis i) (hA.eigenvectorBasis.norm_eq_one i)

lemma det_le_one_of_rayleigh
    {A : Matrix ι ι Real} (hA : A.PosSemidef)
    (hray : ∀ v : EuclideanSpace Real ι, ‖v‖ = 1 →
      RCLike.re (dotProduct (star ⇑v) (Matrix.mulVec A ⇑v)) ≤ 1) :
    A.det ≤ 1 := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · exact_mod_cast hA.eigenvalues_nonneg i
  · exact_mod_cast eigenvalues_le_of_rayleigh hA.isHermitian hray i

private lemma det_le_one_of_dotProduct
    {A : Matrix ι ι Real} (hA : A.PosSemidef)
    (hray : ∀ x : ι → Real, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ x) :
    A.det ≤ 1 := by
  exact Matrix.det_le_one_of_posSemidef_of_dotProduct_le_self hA hray

private lemma det_le_of_quad_le
    {A B : Matrix ι ι Real} (hA : A.PosSemidef) (hB : B.PosDef)
    (hAB : ∀ x : ι → Real, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) :
    A.det ≤ B.det := by
  exact Matrix.det_le_det_of_posDef_of_dotProduct_le hA hB hAB

end MatrixDet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem paramGramMatrix_isHermitian_of_map
    (g : SmoothRiemannianMetric I M) (u : E → M) (x : E) :
    (paramGramMatrix g u x).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro i j
  simp only [paramGramMatrix_apply, star_trivial]
  exact g.symm _ _ _

private theorem paramGramMatrix_quad_of_map
    (g : SmoothRiemannianMetric I M) (u : E → M) (x : E)
    (c : Fin (Module.finrank ℝ E) → ℝ) :
    c ⬝ᵥ ((paramGramMatrix g u x) *ᵥ c) =
      g.inner (u x)
        (mfderiv 𝓘(ℝ, E) I u x ((Tensor.Coordinates.chartModelBasis E).equivFun.symm c))
        (mfderiv 𝓘(ℝ, E) I u x ((Tensor.Coordinates.chartModelBasis E).equivFun.symm c)) := by
  let b := Tensor.Coordinates.chartModelBasis E
  let D := mfderiv 𝓘(ℝ, E) I u x
  let B := (g.inner (u x)).toBilinForm.comp D.toLinearMap D.toLinearMap
  have hgram : paramGramMatrix g u x = LinearMap.BilinForm.toMatrix b B := by
    ext i j
    calc
      paramGramMatrix g u x i j = g.inner (u x) (D (b i)) (D (b j)) :=
        paramGramMatrix_apply g u x i j
      _ = B (b i) (b j) := rfl
      _ = LinearMap.BilinForm.toMatrix b B i j :=
        (LinearMap.BilinForm.toMatrix_apply b B i j).symm
  calc
    c ⬝ᵥ ((paramGramMatrix g u x) *ᵥ c) =
        c ⬝ᵥ ((LinearMap.BilinForm.toMatrix b B) *ᵥ c) := by rw [hgram]
    _ = B (b.equivFun.symm c) (b.equivFun.symm c) :=
      B.dotProduct_toMatrix_mulVec b c c
    _ = _ := rfl

variable {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem paramDensity_le_of_inner_mfderiv_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {u : E → M} {v : E → N} {x : E}
    (huinj : Function.Injective (mfderiv 𝓘(ℝ, E) I u x))
    (hcomp : ∀ z : E,
      h.inner (v x) (mfderiv 𝓘(ℝ, E) J v x z) (mfderiv 𝓘(ℝ, E) J v x z) ≤
        g.inner (u x) (mfderiv 𝓘(ℝ, E) I u x z) (mfderiv 𝓘(ℝ, E) I u x z)) :
    paramDensity h v x ≤ paramDensity g u x := by
  classical
  let b := Tensor.Coordinates.chartModelBasis E
  have hA : (paramGramMatrix h v x).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (paramGramMatrix_isHermitian_of_map h v x) ?_
    intro c
    rw [star_trivial, paramGramMatrix_quad_of_map]
    exact DifferentialGeometry.metric_inner_self_nonneg h _ _
  have hB : (paramGramMatrix g u x).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (paramGramMatrix_isHermitian_of_map g u x) ?_
    intro c hc
    rw [star_trivial, paramGramMatrix_quad_of_map]
    apply g.pos
    intro hz
    have heq : mfderiv 𝓘(ℝ, E) I u x (b.equivFun.symm c) =
        mfderiv 𝓘(ℝ, E) I u x 0 := by simpa only [map_zero] using hz
    apply hc
    calc
      c = b.equivFun (b.equivFun.symm c) := (b.equivFun.apply_symm_apply c).symm
      _ = b.equivFun (0 : E) := congrArg b.equivFun (huinj heq)
      _ = 0 := b.equivFun.map_zero
  have hAB : ∀ c : Fin (Module.finrank ℝ E) → ℝ,
      c ⬝ᵥ ((paramGramMatrix h v x) *ᵥ c) ≤
        c ⬝ᵥ ((paramGramMatrix g u x) *ᵥ c) := by
    intro c
    rw [paramGramMatrix_quad_of_map, paramGramMatrix_quad_of_map]
    exact hcomp _
  exact Real.sqrt_le_sqrt (Matrix.det_le_det_of_posDef_of_dotProduct_le hA hB hAB)

end DifferentialGeometry.Integral.Measure

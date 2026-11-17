module

public import Batteries.Tactic.Alias
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Notation
public import DifferentialGeometry.Geometry.Curvature.Nonnegative
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalScalarBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

def hasPositiveSectionalCurvature
    (g : SmoothRiemannianMetric I M) : Prop :=
  ∀ x : M, ∀ W T : TangentSpace I x,
    LinearIndependent ℝ ![W, T] →
      0 < metricRm04StandardAt (I := I) (M := M) g x W T T W

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem hasPositiveSectionalCurvature.toNonnegative
    {g : SmoothRiemannianMetric I M}
    (hsec : hasPositiveSectionalCurvature (I := I) g) :
    hasNonnegativeSectionalCurvature (I := I) g := by
  rw [hasNonnegativeSectionalCurvature_iff (I := I) g]
  intro x W T
  by_cases hlin : LinearIndependent ℝ ![W, T]
  · exact (hsec x W T hlin).le
  · rw [metricRm04StandardAt_eq_zero_of_not_linearIndependent
      (I := I) (M := M) g x W T hlin]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem gram_determinant_pos (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) (hvw : LinearIndependent ℝ ![v, w]) :
    0 < g.inner x v v * g.inner x w w - g.inner x v w ^ 2 := by
  have hv : v ≠ 0 := hvw.ne_zero 0
  have ha := g.pos x v hv
  let a := g.inner x v v
  let b := g.inner x v w
  have hne : a • w - b • v ≠ 0 := by
    intro hz
    have hh := hvw.eq_zero_of_pair' (sub_eq_zero.mp hz).symm
    exact ha.ne' hh.2
  have hz := g.pos x (a • w - b • v) hne
  have heq : g.inner x (a • w - b • v) (a • w - b • v) =
      a * (a * g.inner x w w - b ^ 2) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [g.symm x w v]
    dsimp only [a, b]
    ring
  rw [heq] at hz
  exact pos_of_mul_pos_right hz ha.le

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem positive_sectional_iff_quotient (g : SmoothRiemannianMetric I M) :
    hasPositiveSectionalCurvature g ↔
      ∀ x : M, ∀ v w : TangentSpace I x, LinearIndependent ℝ ![v, w] →
        0 < metricRm04StandardAt g x v w w v /
          (g.inner x v v * g.inner x w w - g.inner x v w ^ 2) := by
  constructor
  · intro hg x v w hvw
    exact div_pos (hg x v w hvw) (gram_determinant_pos g x v w hvw)
  · intro hg x v w hvw
    exact (div_pos_iff_of_pos_right (gram_determinant_pos g x v w hvw)).mp (hg x v w hvw)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [I.Boundaryless]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem tangent_pair_linearIndependent_of_orthonormal (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) (hv : g.inner x v v = 1)
    (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    LinearIndependent ℝ ![v, w] := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hwv : g.inner x w v = 0 := (g.symm x w v).trans hvw
  have ho : Orthonormal ℝ ![v, w] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · exact hv
    · exact hvw
    · exact hwv
    · exact hw
  exact ho.linearIndependent

omit [SigmaCompactSpace M] in
theorem riemann_contraction_pos_of_orthonormal
    (g : SmoothRiemannianMetric I M)
    (hsec : hasPositiveSectionalCurvature (I := I) g)
    (x : M) (v w : TangentSpace I x) (hv : g.inner x v v = 1)
    (hw : g.inner x w w = 1) (hvw : g.inner x v w = 0) :
    0 < g.inner x (riemannOp (leviCivitaConnection (I := I) g) x v w w) v := by
  have hpos := hsec x v w (tangent_pair_linearIndependent_of_orthonormal g x v w hv hw hvw)
  rw [eq_inner_riem, g.symm] at hpos
  exact hpos

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Riemannian in
theorem exists_sectionalBoundedBelow_pos_of_scalar_pos_dim_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [BoundarylessManifold I M] [Nonempty M]
    (hdim : Module.finrank ℝ E = 2) (h : SmoothRiemannianMetric I M)
    (hpos : ∀ x, 0 < metricScalarAt (I := I) h x) :
    ∃ κ : ℝ, 0 < κ ∧ SectionalBoundedBelow h κ := by
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (metricScalar_smooth (I := I) h).continuous.continuousOn
  refine ⟨metricScalarAt (I := I) h xm / 2, half_pos (hpos xm), ?_⟩
  refine (sectionalBoundedBelow_iff_two_mul_le_scalar_of_finrank_eq_two hdim).2 fun x => ?_
  have hx : metricScalarAt (I := I) h xm ≤ metricScalarAt (I := I) h x :=
    hxm (Set.mem_univ x)
  linarith

@[reducible]
alias HasPositiveSectionalCurvature := DifferentialGeometry.Geometry.hasPositiveSectionalCurvature
end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.HasPositiveSectionalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
  [BoundarylessManifold I M]

omit [I.Boundaryless] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem toNonnegative {g : DifferentialGeometry.SmoothRiemannianMetric I M}
    (hsec : DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g) :
    DifferentialGeometry.Geometry.HasNonnegativeSectionalCurvature (I := I) g :=
  DifferentialGeometry.Geometry.hasPositiveSectionalCurvature.toNonnegative hsec

end DifferentialGeometry.Geometry.HasPositiveSectionalCurvature

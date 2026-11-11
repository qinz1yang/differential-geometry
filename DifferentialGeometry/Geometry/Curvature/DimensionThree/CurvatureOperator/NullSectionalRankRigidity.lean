module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorPositiveSectional
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankReduction
public import DifferentialGeometry.Geometry.Compactness.TerminalCurvatureTrichotomy
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorEigenvalues

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open DifferentialGeometry.Tensor0SBundle

theorem map_eq_zero_of_inner_map_self_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : MetricFiberData V) (A : V →ₗ[ℝ] V)
    (hsymm : D.IsSymmetric A) (hnonneg : ∀ v : V, 0 ≤ D.inner (A v) v)
    {v : V} (hzero : D.inner (A v) v = 0) : A v = 0 := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module ℝ V := inferInstance
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module ℝ V := modV
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have hsymm' : A.IsSymmetric := by
    intro x y
    rw [MetricFiberData.toCore_inner D, MetricFiberData.toCore_inner D]
    exact hsymm x y
  have hnonneg' : ∀ x : V, 0 ≤ ⟪A x, x⟫ := by
    intro x
    rw [MetricFiberData.toCore_inner D]
    exact hnonneg x
  have hzero' : ⟪A v, v⟫ = 0 := by
    rw [MetricFiberData.toCore_inner D]
    exact hzero
  have hkey : ∀ w : V, ⟪A v, w⟫ = 0 := by
    intro w
    have hsym : ⟪A w, v⟫ = ⟪A v, w⟫ :=
      (hsymm' w v).trans (real_inner_comm _ _)
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * ⟪A v, w⟫ + t ^ 2 * ⟪A w, w⟫ := by
      intro t
      have h := hnonneg' (v + t • w)
      have hexp : ⟪A (v + t • w), v + t • w⟫ =
          2 * t * ⟪A v, w⟫ + t ^ 2 * ⟪A w, w⟫ := by
        simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, hsym, hzero', zero_add]
        ring
      rwa [hexp] at h
    set x : ℝ := ⟪A v, w⟫ with hx
    set c : ℝ := ⟪A w, w⟫ with hc
    have hcnonneg : 0 ≤ c := by
      rw [hc]
      exact hnonneg' w
    have hden : (0 : ℝ) < (c + 1) ^ 2 := by nlinarith
    have htwo : 0 < c + 2 := by linarith
    have hexp2 : 2 * (-(x) / (c + 1)) * x + (-(x) / (c + 1)) ^ 2 * c =
        -(x ^ 2 * (c + 2)) / (c + 1) ^ 2 := by
      field_simp
      ring
    have hw := hquad (-(x) / (c + 1))
    rw [hexp2] at hw
    have hnum_nonpos : -(x ^ 2 * (c + 2)) ≤ 0 := by nlinarith [sq_nonneg x, htwo]
    have hquot_nonpos : -(x ^ 2 * (c + 2)) / (c + 1) ^ 2 ≤ 0 := by
      rw [div_le_iff₀ hden]
      simpa using hnum_nonpos
    have hquot_zero : -(x ^ 2 * (c + 2)) / (c + 1) ^ 2 = 0 :=
      le_antisymm hquot_nonpos hw
    have hnum_zero : -(x ^ 2 * (c + 2)) = 0 := by
      rcases (div_eq_zero_iff).mp hquot_zero with h | h
      · exact h
      · exact absurd h (ne_of_gt hden)
    have hprod : x ^ 2 * (c + 2) = 0 := by linarith
    have hx2 : x ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt htwo)
    have hxzero : x = 0 := by
      have : x * x = 0 := by simpa [pow_two] using hx2
      exact mul_self_eq_zero.mp this
    exact hxzero
  exact ext_inner_right ℝ (fun w => by simpa using hkey w)

theorem finrank_range_lt_of_metric_inner_map_self_eq_zero
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D : MetricFiberData V) (A : V →ₗ[ℝ] V)
    (hsymm : D.IsSymmetric A) (hnonneg : ∀ v : V, 0 ≤ D.inner (A v) v)
    {v : V} (hv : v ≠ 0) (hzero : D.inner (A v) v = 0) :
    Module.finrank ℝ A.range < Module.finrank ℝ V := by
  have hker : v ∈ A.ker := LinearMap.mem_ker.mpr (map_eq_zero_of_inner_map_self_eq_zero D A hsymm hnonneg hzero)
  have hkerne : A.ker ≠ ⊥ := by
    intro hbot
    have : v ∈ (⊥ : Submodule ℝ V) := by rw [← hbot]; exact hker
    exact hv (by simpa using this)
  have hkerpos : 0 < Module.finrank ℝ A.ker := by
    refine Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hker⟩, ?_⟩
    simpa using hv
  have hsum := A.finrank_range_add_finrank_ker
  omega

section NullSectionalRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [T2Space M]

theorem metricCurvatureOperatorRankAt_eq_zero_or_one_of_null_sectional
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hcone : metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x ∈
      algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hdefect : ricciReactionDefectAt (I := I) g x = 0)
    {a b : TangentSpace I x}
    (hgram : 0 < g.inner x a a * g.inner x b b - (g.inner x a b) ^ 2)
    (hsec : metricRm04StandardAt (I := I) (M := M) g x a b b a = 0) :
    metricCurvatureOperatorRankAt (I := I) g x hdim = 0 ∨
      metricCurvatureOperatorRankAt (I := I) g x hdim = 1 := by
  have hlin : LinearIndependent ℝ (vec2 a b) := by
    have hvec : vec2 a b = ![a, b] := by
      funext i
      fin_cases i <;> simp [vec2]
    rw [hvec]
    exact Geometry.Riemannian.linearIndependent_pair_of_sectionalCurvatureDenominator_pos
      (I := I) g x a b
      (by simpa only [Geometry.Riemannian.sectionalCurvatureDenominator_def] using hgram)
  have hne : metricCurvatureOperatorRankAt (I := I) g x hdim ≠ 3 := by
    intro hthree
    have hpos := metricRm04StdAt_pos_of_metricCurvatureOperatorRankAt_eq_three_of_nonnegative
      (I := I) (M := M) g x hdim hthree hcone a b hlin
    rw [hsec] at hpos
    exact lt_irrefl 0 hpos
  have htri :=
    metricCurvatureOperatorRankAt_eq_zero_or_one_or_three_of_nonnegative_of_ricciReactionDefectAt_eq_zero
      (I := I) (M := M) g x hdim hcone hdefect
  omega

end NullSectionalRank

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end

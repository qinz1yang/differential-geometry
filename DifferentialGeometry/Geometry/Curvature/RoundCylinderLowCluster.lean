module

public import DifferentialGeometry.Analysis.FiniteDimensional.QuadraticNormBound
public import DifferentialGeometry.Geometry.Curvature.BivectorDifferential
public import DifferentialGeometry.Geometry.Curvature.RoundCylinderOperatorPerturbation
public import DifferentialGeometry.Geometry.Operator.Restriction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]
abbrev RoundCylinderLowCluster.IC := (𝓡 2).prod 𝓘(ℝ)
abbrev RoundCylinderLowCluster.Cyl := Metric.sphere (0 : E) 1 × ℝ

private theorem restricted_height_gradient_unit
    (U : TopologicalSpace.Opens (RoundCylinderLowCluster.Cyl (E := E))) (x : U) :
    ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U).inner x
      (gradFun ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        (fun y : U => (y : RoundCylinderLowCluster.Cyl (E := E)).2) x)
      (gradFun ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        (fun y : U => (y : RoundCylinderLowCluster.Cyl (E := E)).2) x) = 1 := by
  letI : TopologicalSpace (RoundCylinderLowCluster.Cyl (E := E)) := inferInstance
  letI : IsManifold RoundCylinderLowCluster.IC ∞ (RoundCylinderLowCluster.Cyl (E := E)) := inferInstance
  letI : T2Space (RoundCylinderLowCluster.Cyl (E := E)) := inferInstance
  letI : TopologicalSpace U := inferInstance
  letI : IsManifold RoundCylinderLowCluster.IC ∞ U := inferInstance
  letI : T2Space U := inferInstance
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  have h := gradFun_restrictOpen (roundCylinderMetric (E := E) (n := 2))
    U Prod.snd x mdifferentiableAt_snd
  rw [mfderiv_subtype_val_apply] at h
  have hgrad := h.trans (gradFun_height_eq_cylinderAxis gS (x : RoundCylinderLowCluster.Cyl (E := E)))
  rw [hgrad]
  exact cylinderMetric_axis_unit gS (x : RoundCylinderLowCluster.Cyl (E := E))

private theorem abs_inner_sub_rankOne_le_of_two_bounds
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v c : EuclideanSpace ℝ (Fin 3)) (b ε : ℝ)
    (ha : |⟪A c, c⟫_ℝ - b| ≤ 7205 * ε * ‖c‖ ^ 2)
    (hb : |b - ⟪v, c⟫_ℝ ^ 2| ≤ 2 * ε * ‖c‖ ^ 2) :
    |⟪(A - InnerProductSpace.rankOne ℝ v v) c, c⟫_ℝ| ≤
      7207 * ε * ‖c‖ ^ 2 := by
  simp only [sub_apply, inner_sub_left,
    InnerProductSpace.rankOne_apply, real_inner_smul_left, ← pow_two]
  calc
    |⟪A c, c⟫_ℝ - ⟪v, c⟫_ℝ ^ 2| ≤
        |⟪A c, c⟫_ℝ - b| + |b - ⟪v, c⟫_ℝ ^ 2| := abs_sub_le _ b _
    _ ≤ 7205 * ε * ‖c‖ ^ 2 + 2 * ε * ‖c‖ ^ 2 := add_le_add ha hb
    _ = 7207 * ε * ‖c‖ ^ 2 := by rw [← add_mul, ← add_mul]; norm_num

private theorem norm_sub_rankOne_le_of_two_bounds
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hA : A.IsSymmetric)
    (ha : ∀ c, |⟪A c, c⟫_ℝ - b c| ≤ 7205 * ε * ‖c‖ ^ 2)
    (hb : ∀ c, |b c - ⟪v, c⟫_ℝ ^ 2| ≤ 2 * ε * ‖c‖ ^ 2)
    (c : EuclideanSpace ℝ (Fin 3)) :
    ‖(A - InnerProductSpace.rankOne ℝ v v) c‖ ≤ 7207 * ε * ‖c‖ := by
  let T := A - InnerProductSpace.rankOne ℝ v v
  have hT : T.IsSymmetric := hA.sub (InnerProductSpace.isSymmetric_rankOne_self v)
  have hquad (d : EuclideanSpace ℝ (Fin 3)) :
      |⟪T d, d⟫_ℝ| ≤ 7207 * ε * ‖d‖ ^ 2 :=
    abs_inner_sub_rankOne_le_of_two_bounds A v d (b d) ε (ha d) (hb d)
  have hnorm := opNorm_le_of_abs_inner_self_le T hT (7207 * ε)
    (mul_nonneg (by norm_num) hε0) hquad
  exact (T.le_opNorm c).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg c))

theorem exists_unit_rankOne_approx_of_roundCylinder_metric_jets
    (U : TopologicalSpace.Opens (RoundCylinderLowCluster.Cyl (E := E)))
    (h : SmoothRiemannianMetric RoundCylinderLowCluster.IC U) (x : U) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k h ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U) x ≤ ε)
    (B : Module.Basis (Fin 3) ℝ (TangentSpace RoundCylinderLowCluster.IC x)) (hB : OrthonormalBasisAt h x B) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧
      ∀ c : EuclideanSpace ℝ (Fin 3),
        ‖(traceNormalizedCurvatureOperatorAt h x B - InnerProductSpace.rankOne ℝ v v) c‖ ≤
          7207 * ε * ‖c‖ := by
  letI : TopologicalSpace (RoundCylinderLowCluster.Cyl (E := E)) := inferInstance
  letI : IsManifold RoundCylinderLowCluster.IC ∞ (RoundCylinderLowCluster.Cyl (E := E)) := inferInstance
  letI : T2Space (RoundCylinderLowCluster.Cyl (E := E)) := inferInstance
  letI : TopologicalSpace U := inferInstance
  letI : IsManifold RoundCylinderLowCluster.IC ∞ U := inferInstance
  letI : T2Space U := inferInstance
  let g := (roundCylinderMetric (E := E) (n := 2)).restrictOpen U
  let F := fun y : U => (y : RoundCylinderLowCluster.Cyl (E := E)).2
  have hs0 := hsmall 0 (by norm_num)
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans hs0
  obtain ⟨v, hv, hclose⟩ := exists_unit_bivectorDifferential_approx_of_metricDerivNorm
    g h F x B hB (restricted_height_gradient_unit U x) ε hε hs0
  exact ⟨v, hv, norm_sub_rankOne_le_of_two_bounds
    (traceNormalizedCurvatureOperatorAt h x B) v
    (fun c => (mvfderiv RoundCylinderLowCluster.IC F x (bivectorNormalAt x B c)) ^ 2) ε hε0
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (traceNormalizedCurvatureOperatorAt_isSelfAdjoint h x B))
    (abs_traceNormalizedCurvatureOperatorAt_sub_height_sq_le U h x ε hε hsmall B hB)
    hclose⟩

end DifferentialGeometry.Geometry.Curvature

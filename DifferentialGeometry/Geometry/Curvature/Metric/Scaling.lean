module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Curvature.Algebraic.CurvatureOperatorConeMetric
public import DifferentialGeometry.Geometry.Operator.Scaling
public import DifferentialGeometry.Geometry.Metric.Euclidean
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section


open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature


open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem metricRm_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04 (I := I) (M := M) (scaleMetric (I := I) c hc g) x =
      c • metricRm04 (I := I) (M := M) g x := by
  ext v
  have hv :
      v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
    funext i
    fin_cases i <;> simp [vec4]
  rw [hv]
  simp [metricRm04, metricCov, scaleMetric_inner, lcConn_scaleMetric,
    smul_eq_mul]

omit [SigmaCompactSpace M] in
theorem metricRmStandard_scale
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04StandardAt (I := I) (M := M) (scaleMetric (I := I) c hc g)
        x X Y Z W =
      c * metricRm04StandardAt (I := I) (M := M) g x X Y Z W := by
  have h := congrArg
    (fun Rm : Tensor04At (I := I) (M := M) x =>
      Rm (vec4 (I := I) X Y Z W))
    (metricRm_scale (I := I) c hc g x)
  simpa [metricRm04_apply, metricRm04StandardAt_apply, smul_eq_mul] using h

omit [SigmaCompactSpace M] in
theorem metricAlgebraicCurvatureTensorAt_scaleMetric
    [IsManifold I 2 M] [IsManifold I 3 M]
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    metricAlgebraicCurvatureTensorAt (I := I) (M := M)
        (scaleMetric (I := I) c hc g) x =
      c • metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x := by
  apply Subtype.ext
  change metricRm04At (I := I) (M := M) (scaleMetric (I := I) c hc g) x =
    ((c • metricAlgebraicCurvatureTensorAt (I := I) (M := M) g x :
      algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
        Tensor04At (I := I) (M := M) x)
  rw [Submodule.coe_smul_of_tower, metricAlgebraicCurvatureTensorAt_coe]
  simpa only [metricRm04_apply] using metricRm_scale (I := I) c hc g x

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem algebraicCurvatureIdentityQuadraticEval_scaleMetric
    (a : Real) (ha : 0 < a) (g : SmoothRiemannianMetric I M)
    {x : M} {n : Nat} (c : Fin n → Real)
    (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureIdentityQuadraticEval (I := I)
        (scaleMetric (I := I) a ha g) c v w =
      a ^ 2 * algebraicCurvatureIdentityQuadraticEval (I := I) g c v w := by
  unfold algebraicCurvatureIdentityQuadraticEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [scaleMetric_inner]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I ∞ M] in
theorem algebraicCurvatureOperatorQuadraticEval_smul
    (a : Real) {x : M} {n : Nat}
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (c : Fin n → Real) (v w : Fin n → TangentSpace I x) :
    algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) (a • A) c v w =
      a * algebraicCurvatureOperatorQuadraticEval (I := I) (M := M) A c v w := by
  unfold algebraicCurvatureOperatorQuadraticEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Submodule.coe_smul_of_tower, tensor04StandardAt, TensorField.Tensor0SSpace.smul_apply,
    smul_eq_mul]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorLowerBoundAt_scaleMetric
    {a : Real} (ha : 0 < a) {g : SmoothRiemannianMetric I M} {x : M}
    {A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x} {K : Real} :
    curvatureOperatorLowerBoundAt (I := I) (scaleMetric (I := I) a ha g) x (a • A) K ↔
      curvatureOperatorLowerBoundAt (I := I) g x A (a * K) := by
  constructor
  · intro h n c v w
    have hbound := h n c v w
    rw [algebraicCurvatureOperatorQuadraticEval_smul,
      algebraicCurvatureIdentityQuadraticEval_scaleMetric] at hbound
    nlinarith
  · intro h n c v w
    have hbound := h n c v w
    rw [algebraicCurvatureOperatorQuadraticEval_smul,
      algebraicCurvatureIdentityQuadraticEval_scaleMetric]
    nlinarith

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem metricRicciAt_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt (I := I) (M := M) (scaleMetric (I := I) c hc g) x =
      metricRicciAt (I := I) (M := M) g x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  ext slots
  simp [metricRicciAt, metricCov, lcConn_scaleMetric]

theorem metricScalarAt_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt (I := I) (M := M) (scaleMetric (I := I) c hc g) x =
      c⁻¹ * metricScalarAt (I := I) (M := M) g x := by
  rw [metricScalarAt_def, metricScalarAt_def,
    DifferentialGeometry.Geometry.Operator.metricTracePair0SAt_scaleMetric]
  rw [metricRicciAt_scaleMetric]

section

variable [T2Space M] [BoundarylessManifold I M]

theorem riemannOp_scaleMetric
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M) :
    riemannOp (leviCivitaConnection (I := I) (scaleMetric c hc g)) x =
      riemannOp (leviCivitaConnection (I := I) g) x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have he : leviCivitaConnection (I := I) (scaleMetric c hc g) = leviCivitaConnection (I := I) g :=
    lcConn_scaleMetric c hc g
  simp only [he]

theorem ricciTensor_scaleMetric
    (c : Real) (hc : 0 < c) (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) (scaleMetric (I := I) c hc g) x v w =
      ricciTensor (I := I) g x v w := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace Real E
  simp [ricciTensor_apply, ricciEndo, lcConn_scaleMetric]

omit [BoundarylessManifold I M] in
theorem metricRm04At_scaleMetric_inv_sqrt_smul
    (c : ℝ) (hc : 0 < c) (g : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    metricRm04At (scaleMetric c hc g) x (fun i => (Real.sqrt c)⁻¹ • v i) =
      c⁻¹ * metricRm04At g x v := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have heq : metricRm04At (scaleMetric c hc g) x = c • metricRm04At g x :=
    metricRm_scale c hc g x
  rw [heq, smul_apply]
  have hs := (metricRm04At g x).map_smul_univ (fun _ => (Real.sqrt c)⁻¹) v
  rw [hs]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfour : Real.sqrt c ^ 4 = c ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hc.le]
  have hw : c * ((Real.sqrt c)⁻¹) ^ 4 = c⁻¹ := by
    rw [inv_pow, hfour]
    field_simp
  rw [← mul_assoc, hw]

end


section Moved

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem scaled_inner_eq_and_symm_and_nonneg {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X) (q : X) (c : ℝ) :
    (∀ v w : TangentSpace 𝓘(ℝ, E3) q, (c ^ 2 • g.inner q) v w = c ^ 2 * g.inner q v w) ∧
    (∀ v w : TangentSpace 𝓘(ℝ, E3) q, (c ^ 2 • g.inner q) v w = (c ^ 2 • g.inner q) w v) ∧
    ∀ v : TangentSpace 𝓘(ℝ, E3) q, 0 ≤ (c ^ 2 • g.inner q) v v := by
  have happ : ∀ v w : TangentSpace 𝓘(ℝ, E3) q,
      (c ^ 2 • g.inner q) v w = c ^ 2 * g.inner q v w := by
    intro v w
    rw [smul_apply, smul_apply, smul_eq_mul]
  refine ⟨happ, fun v w => by rw [happ, happ, g.symm q v w], fun v => ?_⟩
  rw [happ]
  refine mul_nonneg (sq_nonneg c) ?_
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · exact (g.pos q v hv).le

universe u

open DifferentialGeometry.Topology.Manifold.Background

theorem weighted_normSq0S_rm04_scaleMetric
    {X : Type u} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X]
    (g : SmoothRiemannianMetric ThreeModel X) (c : ℝ) (hc : 0 < c) (r : ℝ) (x : X) :
    (r / Real.sqrt c) ^ 4 * normSq0S (scaleMetric c⁻¹ (inv_pos.mpr hc) g) x 4
        (metricRm04At (scaleMetric c⁻¹ (inv_pos.mpr hc) g) x) =
      r ^ 4 * normSq0S g x 4 (metricRm04At g x) := by
  let : IsManifold ThreeModel 1 X := IsManifold.of_le (n := ∞) (by decide)
  have hnorm : normSq0S (scaleMetric c⁻¹ (inv_pos.mpr hc) g) x 4
      (metricRm04At (scaleMetric c⁻¹ (inv_pos.mpr hc) g) x) =
      c ^ 2 * normSq0S g x 4 (metricRm04At g x) := by
    simp only [← metricRm04_apply]
    rw [metricRm_scale, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_smul, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.normSq0S_scale, inv_inv]
    have hcancel : (c⁻¹) ^ 2 * c ^ 4 = c ^ 2 := by
      calc
        _ = (c⁻¹ * c) ^ 2 * c ^ 2 := by ring
        _ = _ := by rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    rw [← mul_assoc, hcancel]
  have hsqrt : (Real.sqrt c) ^ 4 = c ^ 2 := by
    calc
      _ = ((Real.sqrt c) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hc.le]
  rw [hnorm, div_pow, hsqrt, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hc.ne')]

theorem metricRicciAt_scaleMetric_euclideanMetric (c : ℝ) (hc : 0 < c) :
    ∀ (y : ℝ) (w : Fin 2 → TangentSpace 𝓘(ℝ, ℝ) y),
      metricRicciAt (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
        (DifferentialGeometry.euclideanMetric (E := ℝ))) y w = 0 := by
  intro y w
  have hw : w = (vec2 (I := 𝓘(ℝ, ℝ)) (x := y) (w 0) (w 1) :
      Fin 2 → TangentSpace 𝓘(ℝ, ℝ) y) := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hw]
  rw [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor
      (g := DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
        (DifferentialGeometry.euclideanMetric (E := ℝ))) y (w 0) (w 1),
    DifferentialGeometry.Geometry.Curvature.ricciTensor_apply_basisSum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have : CovariantDerivative.ContMDiffCovariantDerivative
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓘(ℝ, ℝ)) (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc (DifferentialGeometry.euclideanMetric (E := ℝ)))) ∞ := by
    exact
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivative (I := 𝓘(ℝ, ℝ)) (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc (DifferentialGeometry.euclideanMetric (E := ℝ))))
  rw [DifferentialGeometry.Geometry.Curvature.riemannOp_eq_zero_of_finrank_le_one
    (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (cov := DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓘(ℝ, ℝ))
      (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
        (DifferentialGeometry.euclideanMetric (E := ℝ))))
    (by simp) y _ _ _]
  simp

theorem metricRm04At_scaleMetric_euclideanMetric (c : ℝ) (hc : 0 < c) :
    ∀ (y : ℝ) (w : Fin 4 → TangentSpace 𝓘(ℝ, ℝ) y),
      metricRm04At (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
        (DifferentialGeometry.euclideanMetric (E := ℝ))) y w = 0 := by
  intro y w
  rw [← metricRm04_apply (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (g := DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
      (DifferentialGeometry.euclideanMetric (E := ℝ))) (x := y),
    DifferentialGeometry.Geometry.Curvature.metricRm_scale (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (c := c) (hc := hc) (g := DifferentialGeometry.euclideanMetric (E := ℝ)) y,
    metricRm04_apply (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (g := DifferentialGeometry.euclideanMetric (E := ℝ)) (x := y),
    metricRm04At_eq_zero_of_finrank_le_one (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (g := DifferentialGeometry.euclideanMetric (E := ℝ)) (hE := by simp) y]
  simp

end Moved

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

section ThreeSpaceScaling

open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}
variable (c : ℝ) (hc : 0 < c)

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric_pos (hQ : 0 < metricScalarAt g x) :
    0 < metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x := by
  rw [metricScalarAt_scaleMetric]
  exact mul_pos (inv_pos.mpr hc) hQ

omit [T2Space M] [SigmaCompactSpace M] in
theorem scaleMetric_normalized_eq (hQ : 0 < metricScalarAt g x) :
    DifferentialGeometry.scaleMetric (metricScalarAt (DifferentialGeometry.scaleMetric c hc g) x)
        (metricScalarAt_scaleMetric_pos c hc hQ) (DifferentialGeometry.scaleMetric c hc g) =
      DifferentialGeometry.scaleMetric (metricScalarAt g x) hQ g := by
  apply SmoothRiemannianMetric.ext_inner
  intro y v w
  rw [scaleMetric_inner, scaleMetric_inner, scaleMetric_inner, metricScalarAt_scaleMetric]
  field_simp

end ThreeSpaceScaling

end DifferentialGeometry.Geometry.Curvature

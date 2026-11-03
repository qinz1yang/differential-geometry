module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism
public import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Parseval
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry
namespace TensorMetric

open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance traceRetagTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance traceRetagTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance traceRetagTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance traceRetagTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem trace_change_metric (q h : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SSpace 2 I x) :
    cometricDoubleTraceFib (I := I) h 0 x D =
      cometricDoubleTraceFib (I := I) q 0 x
        (slotExtendPointwise (I := I) (M := M) 1 1 x
          ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D) := by
  classical
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro mm
  beta_reduce
  rw [cometricDoubleTraceFib_toModel (I := I) h 0 x D]
  rw [modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) h x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) h x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel D) mm]
  rw [cometricDoubleTraceFib_toModel (I := I) q 0 x]
  rw [modelDoubleTrace_apply (E := E) 0 (cometricLmodel (I := I) q x)]
  rw [cometric_dualTrace_eq_orthoFrame_diag (I := I) q x
    (mem_smoothOrthoFrameNeighborhood_self (I := I) (M := M) x)
    (Tensor0SSpace.toModel
      (slotExtendPointwise (I := I) (M := M) 1 1 x
        ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D)) mm]
  have hslot : ∀ a : Fin (Module.finrank ℝ E),
      Tensor0SSpace.toModel
          (slotExtendPointwise (I := I) (M := M) 1 1 x
            ((g0FlatCLM (I := I) q x).comp (inverseMetricSharpFib (I := I) h x)) D)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x)) mm)) =
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) h x
                (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))) mm)) := by
    intro a
    rw [slotExtendFib_apply_eval]
    rw [ContinuousLinearMap.comp_apply, g0FlatCLM_apply]
    change q.inner x
        (inverseMetricSharpFib (I := I) h x
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D
            (smoothOrthoFrame (I := I) q x a x)))
        (smoothOrthoFrame (I := I) q x a x) = _
    rw [q.symm x]
    rw [← cotangentToDual_g0FlatCLM (I := I) q x
      (smoothOrthoFrame (I := I) q x a x)]
    rw [← cotangentToDualLinear_apply]
    rw [← inverseMetricSharpFib_inner (I := I) h x
      (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))]
    rw [h.symm x]
    rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_apply]
    change Tensor0SSpace.eval
        ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D
          (smoothOrthoFrame (I := I) q x a x))
        (fun _ => inverseMetricSharpFib (I := I) h x
          (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) = _
    rw [TensorMultilinear.tensor0S_curry_apply_eval]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [Finset.sum_congr rfl (fun a _ => hslot a)]
  have horthH : ∀ i j : Fin (Module.finrank ℝ E),
      h.inner x (smoothOrthoFrame (I := I) h x i x)
        (smoothOrthoFrame (I := I) h x j x) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) h x i j
  have hF : ∀ a : Fin (Module.finrank ℝ E),
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) h x
            (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) =
        ∑ c : Fin (Module.finrank ℝ E),
          q.inner x (smoothOrthoFrame (I := I) q x a x)
              (smoothOrthoFrame (I := I) h x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x) := by
    intro a
    have hexp := orthonormal_tangent_expansion (I := I) (M := M) h x
      (fun c => smoothOrthoFrame (I := I) h x c x) horthH
      (inverseMetricSharpFib (I := I) h x
        (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))
    calc
      tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) h x
            (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x))) =
          ∑ c : Fin (Module.finrank ℝ E),
            h.inner x (smoothOrthoFrame (I := I) h x c x)
                (inverseMetricSharpFib (I := I) h x
                  (g0FlatCLM (I := I) q x
                    (smoothOrthoFrame (I := I) q x a x))) •
              tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x) := by
        simpa only [map_sum, map_smul] using congrArg
          (tangentSpaceModelContinuousLinearEquiv (I := I) x) hexp.symm
      _ = _ := by
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        rw [h.symm x, inverseMetricSharpFib_inner, cotangentToDualLinear_apply,
          cotangentToDual_g0FlatCLM]
  have horthQ : ∀ i j : Fin (Module.finrank ℝ E),
      q.inner x (smoothOrthoFrame (I := I) q x i x)
        (smoothOrthoFrame (I := I) q x j x) = if i = j then (1 : ℝ) else 0 :=
    fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) q x i j
  have hQexp : ∀ c : Fin (Module.finrank ℝ E),
      (∑ a : Fin (Module.finrank ℝ E),
          q.inner x (smoothOrthoFrame (I := I) q x a x)
              (smoothOrthoFrame (I := I) h x c x) •
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x)) =
        tangentSpaceModelContinuousLinearEquiv (I := I) x
          (smoothOrthoFrame (I := I) h x c x) := by
    intro c
    simpa only [map_sum, map_smul] using congrArg
      (tangentSpaceModelContinuousLinearEquiv (I := I) x)
        (orthonormal_tangent_expansion (I := I) (M := M) q x
          (fun a => smoothOrthoFrame (I := I) q x a x) horthQ
          (smoothOrthoFrame (I := I) h x c x))
  symm
  calc
    (∑ a : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (inverseMetricSharpFib (I := I) h x
                (g0FlatCLM (I := I) q x (smoothOrthoFrame (I := I) q x a x)))) mm))) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ c : Fin (Module.finrank ℝ E),
        q.inner x (smoothOrthoFrame (I := I) q x a x)
            (smoothOrthoFrame (I := I) h x c x) *
          Tensor0SSpace.toModel D
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) q x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hF a]
        change (((Tensor0SSpace.toModel D).curryLeft
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) q x a x))).curryLeft
              (∑ c : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) •
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) h x c x))) mm = _
        rw [map_sum, sum_apply]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        rfl
    _ = ∑ c : Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E),
        q.inner x (smoothOrthoFrame (I := I) q x a x)
            (smoothOrthoFrame (I := I) h x c x) *
          Tensor0SSpace.toModel D
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) q x a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm)) :=
      Finset.sum_comm
    _ = ∑ c : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel D
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (smoothOrthoFrame (I := I) h x c x)) mm)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hlin :
            Tensor0SSpace.toModel D
                (Fin.cons
                  (∑ a : Fin (Module.finrank ℝ E),
                    q.inner x (smoothOrthoFrame (I := I) q x a x)
                        (smoothOrthoFrame (I := I) h x c x) •
                      tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) q x a x))
                  (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) h x c x)) mm)) =
              ∑ a : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) *
                  Tensor0SSpace.toModel D
                    (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) q x a x))
                      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                        (smoothOrthoFrame (I := I) h x c x)) mm)) := by
          change ((Tensor0SSpace.toModel D).curryLeft
              (∑ a : Fin (Module.finrank ℝ E),
                q.inner x (smoothOrthoFrame (I := I) q x a x)
                    (smoothOrthoFrame (I := I) h x c x) •
                  tangentSpaceModelContinuousLinearEquiv (I := I) x
                    (smoothOrthoFrame (I := I) q x a x)))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (smoothOrthoFrame (I := I) h x c x)) mm) = _
          rw [map_sum, sum_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_smul, smul_apply, smul_eq_mul]
          rfl
        rw [← hlin, hQexp c]

end TensorMetric

namespace TensorMetric

section Pure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

noncomputable def innerFlat (h : InnerProductSpace.Core ℝ V) :
    V →ₗ[ℝ] V →ₗ[ℝ] ℝ where
  toFun v :=
    { toFun := fun w => h.inner v w
      map_add' := by
        intro w₁ w₂
        let : InnerProductSpace.Core ℝ V := h
        change h.inner v (w₁ + w₂) = h.inner v w₁ + h.inner v w₂
        exact InnerProductSpace.Core.inner_add_right v w₁ w₂
      map_smul' := by
        intro c w
        let : InnerProductSpace.Core ℝ V := h
        change h.inner v (c • w) = c * h.inner v w
        rw [InnerProductSpace.Core.inner_smul_right] }
  map_add' := by
    intro v₁ v₂
    ext w
    let : InnerProductSpace.Core ℝ V := h
    change h.inner (v₁ + v₂) w = h.inner v₁ w + h.inner v₂ w
    exact InnerProductSpace.Core.inner_add_left v₁ v₂ w
  map_smul' := by
    intro c v
    ext w
    let : InnerProductSpace.Core ℝ V := h
    change h.inner (c • v) w = c * h.inner v w
    rw [InnerProductSpace.Core.inner_smul_left]
    simp

omit [FiniteDimensional ℝ V] in
private lemma innerFlat_injective (h : InnerProductSpace.Core ℝ V) :
    Function.Injective (innerFlat (V := V) h) := by
  intro v w hvw
  have hzero : innerFlat (V := V) h (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hinner : h.inner (v - w) (v - w) = 0 := by
    have := congrArg (fun f : V →ₗ[ℝ] ℝ => f (v - w)) hzero
    simpa [innerFlat] using this
  have hsub : v - w = 0 := by
    let : InnerProductSpace.Core ℝ V := h
    exact InnerProductSpace.Core.inner_self_eq_zero.mp hinner
  exact sub_eq_zero.mp hsub

omit [FiniteDimensional ℝ V] in
noncomputable def precomp (T : V →ₗ[ℝ] V) :
    (V →ₗ[ℝ] ℝ) →ₗ[ℝ] (V →ₗ[ℝ] ℝ) where
  toFun φ := φ.comp T
  map_add' := by
    intro φ ψ
    ext v
    rfl
  map_smul' := by
    intro c φ
    ext v
    rfl

noncomputable def traceForm (hSharp : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] V)
    (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : ℝ :=
  LinearMap.trace ℝ V (hSharp.comp D)

omit [FiniteDimensional ℝ V] in
theorem trace_change_inner
    (h q : InnerProductSpace.Core ℝ V)
    (hSharp qSharp : (V →ₗ[ℝ] ℝ) →ₗ[ℝ] V)
    (hSharp_spec : ∀ (α : V →ₗ[ℝ] ℝ) (v : V), h.inner (hSharp α) v = α v)
    (qSharp_spec : ∀ (α : V →ₗ[ℝ] ℝ) (v : V), q.inner (qSharp α) v = α v)
    (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) :
    traceForm (V := V) hSharp D =
      traceForm (V := V) qSharp
        ((precomp (V := V) (hSharp.comp (innerFlat (V := V) q))).comp D) := by
  unfold traceForm
  congr 1
  apply LinearMap.ext
  intro v
  apply innerFlat_injective (V := V) q
  ext w
  change q.inner (hSharp (D v)) w =
    q.inner (qSharp ((precomp (V := V) (hSharp.comp (innerFlat (V := V) q)) (D v)))) w
  rw [qSharp_spec]
  change q.inner (hSharp (D v)) w = D v (hSharp (innerFlat (V := V) q w))
  rw [← hSharp_spec (D v) (hSharp (innerFlat (V := V) q w))]
  have hsymm : h.inner (hSharp (D v)) (hSharp (innerFlat (V := V) q w)) =
      h.inner (hSharp (innerFlat (V := V) q w)) (hSharp (D v)) := by
    let : InnerProductSpace.Core ℝ V := h
    simpa [star_trivial] using (InnerProductSpace.Core.inner_conj_symm
      (𝕜 := ℝ) (F := V) (hSharp (innerFlat (V := V) q w)) (hSharp (D v)))
  rw [hsymm]
  rw [hSharp_spec (innerFlat (V := V) q w) (hSharp (D v))]
  rw [show (innerFlat (V := V) q w) (hSharp (D v)) = q.inner w (hSharp (D v)) from rfl]
  have hq_symm : ∀ a b : V, q.inner a b = q.inner b a := by
    intro a b
    let : InnerProductSpace.Core ℝ V := q
    simpa [star_trivial] using (InnerProductSpace.Core.inner_conj_symm
      (𝕜 := ℝ) (F := V) a b).symm
  exact hq_symm _ _


end Pure

end TensorMetric

end DifferentialGeometry

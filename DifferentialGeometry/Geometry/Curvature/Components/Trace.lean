module

public import DifferentialGeometry.Geometry.Curvature.DifferenceFields
public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.Curvature.CurvatureRicciContraction

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

section TraceSlots

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem traceInput_domDomCongr {x : M}
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (X Y : TangentSpace I x) (tail : Fin 2 -> TangentSpace I x) :
    Rm04.domDomCongr curvatureRicciContractionSlots
        (metricTraceInput (I := I) X Y tail) =
      Rm04 (vec4 (I := I) X (tail 0) (tail 1) Y) := by
  have h :
      Rm04.domDomCongr curvatureRicciContractionSlots
          (metricTraceInput (I := I) X Y tail) =
        Rm04 (fun m => metricTraceInput (I := I) X Y tail (curvatureRicciContractionSlots m)) := rfl
  rw [h]
  congr 1
  funext m
  fin_cases m <;> rfl

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [IsManifold I ∞ M] in
theorem domDomCongr_sub {x : M} {s s' : Nat} (e : Fin s ≃ Fin s')
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x) :
    (A - B).domDomCongr e = A.domDomCongr e - B.domDomCongr e := by
  refine tensor0SSpace_ext (𝕜 := Real) s' x fun v => ?_
  have hD := Tensor0SSpace.sub_apply (I := I) s' x
    (A.domDomCongr e) (B.domDomCongr e) v
  have hE := Tensor0SSpace.sub_apply (I := I) s x A B (fun i => v (e i))
  calc (A - B).domDomCongr e v
      = (A - B) (fun i => v (e i)) := rfl
    _ = A (fun i => v (e i)) - B (fun i => v (e i)) := hE
    _ = A.domDomCongr e v - B.domDomCongr e v := rfl
    _ = (A.domDomCongr e - B.domDomCongr e) v := hD.symm

end TraceSlots

section RicciTrace

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricci_eq_trace_rm04 (g : SmoothRiemannianMetric I M) {x : M}
    (Rm13 : Tensor13At (I := I) (M := M) x)
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x Rm13 Rm04) :
    ricciFromRm13At (I := I) (M := M) Rm13 =
      metricTraceFirstTwo0STensor (I := I) g
        (Rm04.domDomCongr curvatureRicciContractionSlots) := by
  classical
  set basis := Module.finBasis Real (TangentSpace I x) with hbasisdef
  set gInv := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g x basis with hgInvdef
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g x basis
  refine tensor0SSpace_ext (𝕜 := Real) 2 x fun u => ?_
  set L : ContinuousMultilinearMap Real (fun _ : Fin 2 => TangentSpace I x) Real :=
    ricciFromRm13At (I := I) (M := M) Rm13 with hLdef
  set R : ContinuousMultilinearMap Real (fun _ : Fin 2 => TangentSpace I x) Real :=
    metricTraceFirstTwo0STensor (I := I) g
      (Rm04.domDomCongr curvatureRicciContractionSlots) with hRdef
  suffices h : L.toMultilinearMap = R.toMultilinearMap by
    exact congrArg
      (fun T : MultilinearMap (RingHom.id Real) (fun _ : Fin 2 => TangentSpace I x) Real => T u) h
  refine Module.Basis.ext_multilinear (e := fun _ : Fin 2 => basis) ?_
  intro v
  change L (fun i => basis (v i)) = R (fun i => basis (v i))
  have hL : L (fun i => basis (v i)) =
      ricciCompAt (I := I) basis (ricciFromRm13At (I := I) (M := M) Rm13) (v 0) (v 1) := by
    rw [ricciCompAt_apply, hLdef]
    congr 1
    funext a
    fin_cases a <;> rfl
  have hR : R (fun i => basis (v i)) =
      ∑ a : Fin (Module.finrank Real (TangentSpace I x)),
        ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
          gInv a k * rm04CompAt (I := I) basis Rm04 a (v 0) (v 1) k := by
    rw [hRdef]
    change metricTraceFirstTwo0STensor (I := I) g
      (Rm04.domDomCongr curvatureRicciContractionSlots)
        (fun i => basis (v i)) = _
    rw [metricTraceFirstTwo0STensor_apply,
      ← metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [rm04CompAt_apply]
    exact traceInput_domDomCongr (I := I) Rm04 (basis a) (basis k) (fun i => basis (v i))
  rw [hL, hR,
    ricciCompAt_ricciFromCurvatureTensor_eq_riemannCurvature_trace (I := I) g basis gInv hinv Rm13 Rm04 hLower]

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricRicci_eq_trace (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt (I := I) g x =
      metricTraceFirstTwo0STensor (I := I) g
        ((metricRm04At (I := I) g x).domDomCongr curvatureRicciContractionSlots) :=
  ricci_eq_trace_rm04 (I := I) g (metricRm13At (I := I) g x) (metricRm04At (I := I) g x)
    (fun X Y Z W =>
      CovariantDerivative.riemannCurvature04At_eq_lower_riemannCurvatureAt
        (I := I) g (metricCov (I := I) g) (metricCov_smooth (I := I) g) X Y Z W)

omit [SigmaCompactSpace M] [T2Space M] in
theorem metricRicci_eq_trace_cross (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt (I := I) g₂ x =
      metricTraceFirstTwo0STensor (I := I) g₁
        ((CovariantDerivative.riemannCurvature04At (I := I) g₁
          (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x).domDomCongr
            curvatureRicciContractionSlots) :=
  ricci_eq_trace_rm04 (I := I) g₁ (metricRm13At (I := I) g₂ x) _
    (fun X Y Z W =>
      CovariantDerivative.riemannCurvature04At_eq_lower_riemannCurvatureAt
        (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) X Y Z W)

omit [SigmaCompactSpace M] [T2Space M] in
private theorem trace_sub (g : SmoothRiemannianMetric I M) {x : M} {s : Nat}
    (A B : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x) :
    metricTraceFirstTwo0STensor (I := I) g A -
        metricTraceFirstTwo0STensor (I := I) g B =
      metricTraceFirstTwo0STensor (I := I) g (A - B) := by
  classical
  set basis := Module.finBasis Real (TangentSpace I x) with hbasisdef
  set gInv := DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric.basisInvMetric (I := I) g x basis with hgInvdef
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis gInv :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.basisInvMetric_isInverse (I := I) g x basis
  refine tensor0SSpace_ext (𝕜 := Real) s x fun tail => ?_
  have key : ∀ T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x,
      metricTraceFirstTwo0SAt (I := I) g T tail =
        ∑ a : Fin (Module.finrank Real (TangentSpace I x)),
          ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
            gInv a k * T (metricTraceInput (I := I) (basis a) (basis k) tail) := by
    intro T
    rw [← metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv]
    rfl
  have hsub := Tensor0SSpace.sub_apply (I := I) s x
    (metricTraceFirstTwo0STensor (I := I) g A)
    (metricTraceFirstTwo0STensor (I := I) g B) tail
  calc (metricTraceFirstTwo0STensor (I := I) g A -
          metricTraceFirstTwo0STensor (I := I) g B) tail
      = metricTraceFirstTwo0STensor (I := I) g A tail -
        metricTraceFirstTwo0STensor (I := I) g B tail := hsub
    _ = (∑ a : Fin (Module.finrank Real (TangentSpace I x)),
            ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
              gInv a k * A (metricTraceInput (I := I) (basis a) (basis k) tail)) -
          ∑ a : Fin (Module.finrank Real (TangentSpace I x)),
            ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
              gInv a k * B (metricTraceInput (I := I) (basis a) (basis k) tail) := by
        rw [metricTraceFirstTwo0STensor_apply, metricTraceFirstTwo0STensor_apply,
          key A, key B]
    _ = ∑ a : Fin (Module.finrank Real (TangentSpace I x)),
          ∑ k : Fin (Module.finrank Real (TangentSpace I x)),
            gInv a k * (A - B) (metricTraceInput (I := I) (basis a) (basis k) tail) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hAB := Tensor0SSpace.sub_apply (I := I) (s + 2) x A B
          (metricTraceInput (I := I) (basis a) (basis k) tail)
        calc gInv a k * A (metricTraceInput (I := I) (basis a) (basis k) tail) -
              gInv a k * B (metricTraceInput (I := I) (basis a) (basis k) tail)
            = gInv a k * (A (metricTraceInput (I := I) (basis a) (basis k) tail) -
                B (metricTraceInput (I := I) (basis a) (basis k) tail)) := by ring
          _ = gInv a k * (A - B) (metricTraceInput (I := I) (basis a) (basis k) tail) :=
              congrArg (fun r : Real => gInv a k * r) hAB.symm
    _ = metricTraceFirstTwo0STensor (I := I) g (A - B) tail := by
        rw [metricTraceFirstTwo0STensor_apply, key (A - B)]

omit [SigmaCompactSpace M] [T2Space M] in
theorem ricciDiff_eq_trace (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x =
      metricTraceFirstTwo0STensor (I := I) g₁
        ((rmDiffLowAt (I := I) g₁ g₂ x).domDomCongr curvatureRicciContractionSlots) := by
  have h₁ := metricRicci_eq_trace (I := I) g₁ x
  have h₂ := metricRicci_eq_trace_cross (I := I) g₁ g₂ x
  have h₃ := domDomCongr_sub (I := I) (x := x) curvatureRicciContractionSlots
    (metricRm04At (I := I) g₁ x)
    (CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x)
  have h₄ := trace_sub (I := I) (s := 2) g₁
    ((metricRm04At (I := I) g₁ x).domDomCongr curvatureRicciContractionSlots)
    ((CovariantDerivative.riemannCurvature04At (I := I) g₁ (metricCov (I := I) g₂)
      (metricCov_smooth (I := I) g₂) x).domDomCongr curvatureRicciContractionSlots)
  calc metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x
      = metricTraceFirstTwo0STensor (I := I) g₁
            ((metricRm04At (I := I) g₁ x).domDomCongr curvatureRicciContractionSlots) -
          metricTraceFirstTwo0STensor (I := I) g₁
            ((CovariantDerivative.riemannCurvature04At (I := I) g₁
              (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x).domDomCongr
                curvatureRicciContractionSlots) := by
        rw [h₁, h₂]
    _ = metricTraceFirstTwo0STensor (I := I) g₁
          ((metricRm04At (I := I) g₁ x).domDomCongr curvatureRicciContractionSlots -
            (CovariantDerivative.riemannCurvature04At (I := I) g₁
              (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x).domDomCongr
                curvatureRicciContractionSlots) := h₄
    _ = metricTraceFirstTwo0STensor (I := I) g₁
          ((rmDiffLowAt (I := I) g₁ g₂ x).domDomCongr curvatureRicciContractionSlots) :=
        congrArg (metricTraceFirstTwo0STensor (I := I) g₁) h₃.symm

end RicciTrace

section TraceNorm

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] in
private theorem onFrame_inv {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) g x basis (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx)) := by
  intro i j
  constructor <;> simp [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric, DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.diagonalInvMetric, hON]

omit [SigmaCompactSpace M] [T2Space M] in
theorem normSq_ricciTraceRep (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
        ((rmDiffLowAt (I := I) g₁ g₂ x).domDomCongr curvatureRicciContractionSlots) =
      rmDiffSq (I := I) g₁ g₂ x := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g₁ x
  rw [rmDiffSq_def]
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.normSq0S_domDomCongr (I := I) g₁ x basis (onFrame_inv (I := I) g₁ basis hON)
    curvatureRicciContractionSlots (rmDiffLowAt (I := I) g₁ g₂ x)

end TraceNorm

end DifferentialGeometry.Geometry.Curvature

end

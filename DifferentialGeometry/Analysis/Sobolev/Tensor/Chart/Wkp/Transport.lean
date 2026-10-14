import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.SectionLimit
import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransition
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

@[reducible] private def rawRSTriv (r s : ℕ) (α : M) :
    Trivialization (TensorRSModel r s ℝ E)
      (Bundle.TotalSpace.proj (F := TensorRSModel r s ℝ E)
        (E := fun y : M => TensorRSSpace r s I y)) :=
  trivializationAt (TensorRSModel r s ℝ E)
    (fun y : M => TensorRSSpace r s I y) α

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem rawRSTriv_base (r s : ℕ) (α : M) :
    (rawRSTriv (E := E) (I := I) (M := M) r s α).baseSet =
      (chartAt H α).source := by
  classical
  change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) α).baseSet) =
    (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
      (trivializationAt E (TangentSpace I) α).baseSet =
        (chartAt H α).source
  rw [Set.inter_self]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem coordChange_apply
    (r s : ℕ) (γ α : M) {x : M}
    (hxγ : x ∈ (chartAt H γ).source) (hxα : x ∈ (chartAt H α).source)
    (w : TensorRSModel r s ℝ E) :
    ((rawRSTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (rawRSTriv (E := E) (I := I) (M := M) r s α) x) w =
      (rawRSTriv (E := E) (I := I) (M := M) r s α).continuousLinearMapAt ℝ x
        ((rawRSTriv (E := E) (I := I) (M := M) r s γ).symmL ℝ x w) := by
  let : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let : VectorBundle ℝ (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  have hxγ' : x ∈
      (rawRSTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rawRSTriv_base]
    exact hxγ
  have hxα' : x ∈
      (rawRSTriv (E := E) (I := I) (M := M) r s α).baseSet := by
    rw [rawRSTriv_base]
    exact hxα
  rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨hxγ', hxα'⟩,
    Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.coe_linearMapAt_of_mem _ hxα',
    Bundle.Trivialization.symmL_apply]
  exact hxγ'

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secTriv_trans
    (r s : ℕ) (S : RSTensorSection I M r s) (γ α : M) {x : M}
    (hxγ : x ∈ (chartAt H γ).source) (hxα : x ∈ (chartAt H α).source) :
    secTriv (I := I) (M := M) r s S α x =
      ((rawRSTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (rawRSTriv (E := E) (I := I) (M := M) r s α) x)
        (secTriv (I := I) (M := M) r s S γ x) := by
  let : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  let : VectorBundle ℝ (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundle_vector r s
  have hxγ' : x ∈
      (rawRSTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rawRSTriv_base]
    exact hxγ
  rw [coordChange_apply (E := E) (I := I) (M := M)
    r s γ α hxγ hxα]
  unfold secTriv
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt
    (rawRSTriv (E := E) (I := I) (M := M) r s γ) hxγ' (S x)]
private theorem component_sum_smul
    {V ι : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι]
    {FL : Type*} [FunLike FL V V] [LinearMapClass FL ℝ V V]
    {FP : Type*} [FunLike FP V ℝ] [LinearMapClass FP ℝ V ℝ]
    (L : FL) (p : FP) (v : V) (b : ι → V) (c : ι → ℝ)
    (hv : v = ∑ i : ι, c i • b i) :
    p (L v) = ∑ i : ι, p (L (b i)) * c i := by
  classical
  rw [hv, map_sum L, map_sum p]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul L, map_smul p, smul_eq_mul, mul_comm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secCompRaw_trans
    (r s : ℕ) (S : RSTensorSection I M r s) (γ α : M)
    (P₀ : TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H γ).source ∩ (chartAt H α).source) :
    secCompRaw (I := I) (M := M) r s S α P₀.1 P₀.2 x =
      ∑ Q : TensorCompIdx (E := E) r s,
        transitionCoeff (E := E) (I := I) (M := M)
            r s γ α P₀ Q x *
          secCompRaw (I := I) (M := M) r s S γ Q.1 Q.2 x := by
  classical
  let : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let v : TensorRSModel r s ℝ E := secTriv (I := I) (M := M) r s S γ x
  let L : TensorRSModel r s ℝ E ≃L[ℝ] TensorRSModel r s ℝ E :=
    (rawRSTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
      (rawRSTriv (E := E) (I := I) (M := M) r s α) x
  let p := tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
  let b : TensorCompIdx (E := E) r s → TensorRSModel r s ℝ E :=
    fun Q => tensorChartBasisElement (E := E) r s Q.1 Q.2
  let c : TensorCompIdx (E := E) r s → ℝ :=
    fun Q => tensorChartComponentProjection (E := E) r s Q.1 Q.2 v
  have hv : v = ∑ Q : TensorCompIdx (E := E) r s, c Q • b Q :=
    (tensorRSModel_eq_sum_basis (E := E) r s v).trans
      (Finset.sum_product'
        (s := (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))))
        (t := (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
        (f := fun Idx Jdx =>
          tensorChartComponentProjection (E := E) r s Idx Jdx v •
            tensorChartBasisElement (E := E) r s Idx Jdx)).symm
  change p (secTriv (I := I) (M := M) r s S α x) =
    ∑ Q : TensorCompIdx (E := E) r s, p (L (b Q)) * c Q
  calc
    p (secTriv (I := I) (M := M) r s S α x) = p (L v) :=
      congrArg p (secTriv_trans (E := E) (I := I) (M := M) r s S γ α hx.1 hx.2)
    _ = ∑ Q : TensorCompIdx (E := E) r s, p (L (b Q)) * c Q :=
      component_sum_smul L p v b c hv

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secPull_triv_eq
    (r s : ℕ) (α : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      TensorRSModel r s ℝ E)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    secTriv (I := I) (M := M) r s
        (secModelPull (I := I) (M := M) r s α v) α x =
      v (toEuclidean (extChartAt I α x)) := by
  have hx' : x ∈
      (rawRSTriv (E := E) (I := I) (M := M) r s α).baseSet := by
    rw [rawRSTriv_base]
    exact hx
  unfold secTriv secModelPull
  rw [dite_eq_left hx]
  exact Bundle.Trivialization.continuousLinearMapAt_symmL
    (rawRSTriv (E := E) (I := I) (M := M) r s α) hx' _
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secPull_raw_eq
    (r s : ℕ) (α : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      TensorRSModel r s ℝ E)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {x : M} (hx : x ∈ (chartAt H α).source) :
    secCompRaw (I := I) (M := M) r s
        (secModelPull (I := I) (M := M) r s α v) α Idx Jdx x =
      tensorChartComponentProjection (E := E) r s Idx Jdx
        (v (toEuclidean (extChartAt I α x))) := by
  unfold secCompRaw
  rw [secPull_triv_eq (E := E) (I := I) (M := M) r s α v hx]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secPull_raw_trans
    (r s : ℕ) (β α : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      TensorRSModel r s ℝ E)
    (P₀ : TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H β).source ∩ (chartAt H α).source) :
    secCompRaw (I := I) (M := M) r s
        (secModelPull (I := I) (M := M) r s β v) α P₀.1 P₀.2 x =
      ∑ Q : TensorCompIdx (E := E) r s,
        transitionCoeff (E := E) (I := I) (M := M)
            r s β α P₀ Q x *
          tensorChartComponentProjection (E := E) r s Q.1 Q.2
            (v (toEuclidean (extChartAt I β x))) := by
  rw [secCompRaw_trans (E := E) (I := I) (M := M)
    r s (secModelPull (I := I) (M := M) r s β v) β α P₀ hx]
  refine Finset.sum_congr rfl ?_
  intro Q _
  rw [secPull_raw_eq (E := E) (I := I) (M := M)
    r s β v Q.1 Q.2 hx.1]

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry

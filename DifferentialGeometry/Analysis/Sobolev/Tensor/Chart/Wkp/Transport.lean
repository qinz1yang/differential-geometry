module

public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.SectionLimit
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransition.Defs

public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem rawRSTriv_base (r s : ℕ) (α : M) :
    (rsTriv (E := E) (I := I) (M := M) r s α).baseSet =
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
    ((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (rsTriv (E := E) (I := I) (M := M) r s α) x) w =
      (rsTriv (E := E) (I := I) (M := M) r s α).continuousLinearMapAt ℝ x
        ((rsTriv (E := E) (I := I) (M := M) r s γ).symmL ℝ x w) := by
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
  have hxγ' : x ∈
      (rsTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rawRSTriv_base]
    exact hxγ
  have hxα' : x ∈
      (rsTriv (E := E) (I := I) (M := M) r s α).baseSet := by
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
      ((rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (rsTriv (E := E) (I := I) (M := M) r s α) x)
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
  have hxγ' : x ∈
      (rsTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rawRSTriv_base]
    exact hxγ
  rw [coordChange_apply (E := E) (I := I) (M := M)
    r s γ α hxγ hxα]
  unfold secTriv
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt
    (rsTriv (E := E) (I := I) (M := M) r s γ) hxγ' (S x)]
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

private theorem component_sum_smul_prod
    {V ι κ : Type*} [AddCommMonoid V] [Module ℝ V] [Fintype ι] [Fintype κ]
    {FL : Type*} [FunLike FL V V] [LinearMapClass FL ℝ V V]
    {FP : Type*} [FunLike FP V ℝ] [LinearMapClass FP ℝ V ℝ]
    (L : FL) (p : FP) (v : V) (b : ι → κ → V) (c : ι → κ → ℝ)
    (hv : v = ∑ i : ι, ∑ j : κ, c i j • b i j) :
    p (L v) = ∑ Q : ι × κ, p (L (b Q.1 Q.2)) * c Q.1 Q.2 := by
  classical
  exact component_sum_smul L p v (fun Q : ι × κ => b Q.1 Q.2)
    (fun Q : ι × κ => c Q.1 Q.2)
    (hv.trans (Finset.sum_product'
      (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))
      (f := fun i j => c i j • b i j)).symm)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secCompRaw_trans
    (r s : ℕ) (S : RSTensorSection I M r s) (γ α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H γ).source ∩ (chartAt H α).source) :
    secCompRaw (I := I) (M := M) r s S α P₀.1 P₀.2 x =
      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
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
    (rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
      (rsTriv (E := E) (I := I) (M := M) r s α) x
  let p := DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
  change p (secTriv (I := I) (M := M) r s S α x) =
    ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
      p (L (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Q.1 Q.2)) *
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Q.1 Q.2 v
  exact (congrArg p
    (secTriv_trans (E := E) (I := I) (M := M) r s S γ α hx.1 hx.2)).trans
      (component_sum_smul_prod L p v
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s)
        (fun Idx Jdx => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx v)
        (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s v))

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
      (rsTriv (E := E) (I := I) (M := M) r s α).baseSet := by
    rw [rawRSTriv_base]
    exact hx
  unfold secTriv secModelPull
  rw [dite_eq_left hx]
  exact Bundle.Trivialization.continuousLinearMapAt_symmL
    (rsTriv (E := E) (I := I) (M := M) r s α) hx' _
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
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx
        (v (toEuclidean (extChartAt I α x))) := by
  unfold secCompRaw
  rw [secPull_triv_eq (E := E) (I := I) (M := M) r s α v hx]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem secPull_raw_trans
    (r s : ℕ) (β α : M)
    (v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      TensorRSModel r s ℝ E)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H β).source ∩ (chartAt H α).source) :
    secCompRaw (I := I) (M := M) r s
        (secModelPull (I := I) (M := M) r s β v) α P₀.1 P₀.2 x =
      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        transitionCoeff (E := E) (I := I) (M := M)
            r s β α P₀ Q x *
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Q.1 Q.2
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

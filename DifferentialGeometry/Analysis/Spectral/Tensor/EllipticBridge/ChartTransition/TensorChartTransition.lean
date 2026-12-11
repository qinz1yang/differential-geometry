module

public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Hom
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransition.Defs
public import DifferentialGeometry.Geometry.Coordinates.Tensor.Components
public import DifferentialGeometry.Analysis.Calculus.Manifold.AtlasUniformBounds
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.LocalizedFrame.Basic

@[expose] public section


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma rsTriv_baseSet (r s : ℕ) (α : M) :
    (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α).baseSet = (chartAt H α).source := by
  classical
  change ((trivializationAt (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x) α).baseSet) ∩
      ((trivializationAt (Tensor0SModel s ℝ E)
        (fun x : M => Tensor0SSpace s I x) α).baseSet) =
    (chartAt H α).source
  change (trivializationAt E (TangentSpace I) α).baseSet ∩
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source
  rw [Set.inter_self]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_eq_clmAt
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M) (x : M) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α x =
      (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α).continuousLinearMapAt ℝ x
        (S.toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma coordChangeL_apply_eq_clmAt_symmL
    (r s : ℕ) (γ α : M) {x : M}
    (hxγ : x ∈ (chartAt H γ).source) (hxα : x ∈ (chartAt H α).source)
    (w : TensorRSModel r s ℝ E) :
    ((TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
        (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α) x) w =
      (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α).continuousLinearMapAt ℝ x
        ((TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).symmL ℝ x w) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  have hxγ' : x ∈ (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rsTriv_baseSet]; exact hxγ
  have hxα' : x ∈ (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α).baseSet := by
    rw [rsTriv_baseSet]; exact hxα
  rw [Bundle.Trivialization.coordChangeL_apply _ _ ⟨hxγ', hxα'⟩,
    Bundle.Trivialization.continuousLinearMapAt_apply,
    Bundle.Trivialization.coe_linearMapAt_of_mem _ hxα',
    Bundle.Trivialization.symmL_apply _ hxγ' w]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorTrivProj_chartTransition
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (γ α : M) {x : M}
    (hxγ : x ∈ (chartAt H γ).source) (hxα : x ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α x =
      ((TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
          (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α) x)
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S γ x) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  have hxγ' : x ∈ (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).baseSet := by
    rw [rsTriv_baseSet]; exact hxγ
  rw [tensorTrivProj_eq_clmAt (I := I) (M := M) g r s S γ x,
    coordChangeL_apply_eq_clmAt_symmL (E := E) (I := I) (M := M) r s γ α
      hxγ hxα]
  rw [Bundle.Trivialization.symmL_continuousLinearMapAt _ hxγ' (S.toSection x)]
  exact (tensorTrivProj_eq_clmAt (I := I) (M := M) g r s S α x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma contMDiffOn_rsCoordChangeL (r s : ℕ) (γ α : M) :
    ContMDiffOn I (modelWithCornersSelf ℝ
        (TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        ((TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
          (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α) x :
          TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E))
      ((chartAt H γ).source ∩ (chartAt H α).source) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  let _ : TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y)) :=
    tensorRSBundleTopology r s
  let _ : FiberBundle (TensorRSModel r s ℝ E)
      (fun y : M => TensorRSSpace r s I y) :=
    tensorRSBundleFiber r s
  have h := contMDiffOn_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I)
    (F := TensorRSModel r s ℝ E)
    (E := fun y : M => TensorRSSpace r s I y)
    (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ)
    (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α)
  rwa [rsTriv_baseSet, rsTriv_baseSet] at h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma contMDiffOn_transitionCoeff
    (r s : ℕ) (γ α : M) (P₀ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞
      (TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q)
      ((chartAt H γ).source ∩ (chartAt H α).source) := by
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  have hcoord := contMDiffOn_rsCoordChangeL (E := E) (I := I) (M := M) r s γ α
  have hcoord_app : ContMDiffOn I
      (modelWithCornersSelf ℝ (TensorRSModel r s ℝ E)) ∞
      (fun x : M =>
        ((TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
          (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α) x :
          TensorRSModel r s ℝ E →L[ℝ] TensorRSModel r s ℝ E)
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Q.1 Q.2))
      ((chartAt H γ).source ∩ (chartAt H α).source) :=
    hcoord.clm_apply contMDiffOn_const
  have hproj : ContMDiff
      (modelWithCornersSelf ℝ (TensorRSModel r s ℝ E))
      (modelWithCornersSelf ℝ ℝ) ∞
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s P₀.1 P₀.2) :=
    (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s P₀.1 P₀.2).contMDiff
  exact hproj.comp_contMDiffOn hcoord_app

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_eq_transitionCoeff_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (γ α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    {x : M} (hx : x ∈ (chartAt H γ).source ∩ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q x *
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S γ Q.1 Q.2 x := by
  classical
  let _ : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedAddCommGroup r s
  let _ : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
    tensorRSModelNormedSpace r s
  have hexpand (f : TensorRSModel r s ℝ E →L[ℝ] ℝ)
      (v : TensorRSModel r s ℝ E) :
      f v = ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        f (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Q.1 Q.2) *
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Q.1 Q.2 v := by
    calc
      f v = f (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx v •
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Idx Jdx) :=
        congrArg f (DifferentialGeometry.Geometry.Coordinates.Tensor.tensorRSModel_eq_sum_basis (E := E) r s v)
      _ = ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            f (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Idx Jdx) *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx v := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          f (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Q.1 Q.2) *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Q.1 Q.2 v :=
        (Finset.sum_product'
          (s := (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))))
          (t := (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))))
          (f := fun Idx Jdx =>
            f (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Idx Jdx) *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Idx Jdx v)).symm
  let L : TensorRSModel r s ℝ E ≃L[ℝ] TensorRSModel r s ℝ E :=
    (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s γ).coordChangeL ℝ
      (TensorChartTransition.rsTriv (E := E) (I := I) (M := M) r s α) x
  let p : TensorRSModel r s ℝ E →L[ℝ] ℝ :=
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s P₀.1 P₀.2
  let f : TensorRSModel r s ℝ E →L[ℝ] ℝ := p.comp L.toContinuousLinearMap
  calc
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
        p (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S α x) :=
      DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def (I := I) (M := M) g r s S α P₀.1 P₀.2 x
    _ = f (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S γ x) :=
      congrArg p (tensorTrivProj_chartTransition (E := E) (I := I) (M := M)
        g r s S γ α hx.1 hx.2)
    _ = ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        f (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisElement (E := E) r s Q.1 Q.2) *
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s Q.1 Q.2
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorTrivProj (I := I) (M := M) g r s S γ x) := hexpand f _
    _ = ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q x *
          DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S γ Q.1 Q.2 x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorChartComponentRaw_chartTransition_decomp
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (γ α : M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∃ c : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s → M → ℝ,
      (∀ Q, ContMDiffOn I (modelWithCornersSelf ℝ ℝ) ∞ (c Q)
        ((chartAt H γ).source ∩ (chartAt H α).source)) ∧
      ∀ x ∈ (chartAt H γ).source ∩ (chartAt H α).source,
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S α P₀.1 P₀.2 x =
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            c Q x *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s S γ Q.1 Q.2 x := by
  classical
  refine ⟨TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀, ?_, ?_⟩
  · intro Q
    exact contMDiffOn_transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q
  · intro x hx
    exact tensorChartComponentRaw_eq_transitionCoeff_sum
      (E := E) (I := I) (M := M) g r s S γ α P₀ hx

section UniformBound

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartAtlasPOU_tsupport_eq_empty_of_notMem_finset
    {γ : M} (hγ : γ ∉ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
  classical
  have h_support_empty :
      Function.support (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
    ext x
    simp only [Function.mem_support, ne_eq, Set.mem_empty_iff_false, iff_false,
      Decidable.not_not]
    exact DifferentialGeometry.Analysis.Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem
      (I := I) (M := M) hγ x
  unfold tsupport
  rw [h_support_empty, closure_empty]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouTsupport_inter_eq_empty_of_left_notMem_finset
    {γ : M} (hγ : γ ∉ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)) (α : M) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
  rw [chartAtlasPOU_tsupport_eq_empty_of_notMem_finset
    (I := I) (M := M) hγ]
  exact Set.empty_inter _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma pouTsupport_inter_eq_empty_of_right_notMem_finset
    (γ : M) {α : M} (hα : α ∉ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)) :
    tsupport (fun x : M =>
        ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
      tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
  rw [chartAtlasPOU_tsupport_eq_empty_of_notMem_finset
    (I := I) (M := M) hα]
  exact Set.inter_empty _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma exists_uniform_bound_on_pouTsupport_fintype
    {κ : Type*} [Finite κ] (g : M → M → κ → M → ℝ)
    (hg : ∀ γ α (k : κ), ContinuousOn (g γ α k)
      ((chartAt H γ).source ∩ (chartAt H α).source)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ α (k : κ) (b : M),
      b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
      |g γ α k b| ≤ K := by
  classical
  let s := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  let ι := ↥(s.product (@Finset.univ κ (Fintype.ofFinite κ)))
  let U : ι → Set M := fun i => (chartAt H i.1.1).source
  let ρ : ι → C(M, ℝ) := fun i =>
    ContinuousMap.mk (fun b : M =>
      ((chartAtlasPOU I M i.1.1 : C^∞⟮I, M; ℝ⟯) : M → ℝ) b)
      (chartAtlasPOU I M i.1.1).contMDiff.continuous
  let f : ι → ι → M → ℝ := fun i j b => g i.1.1 j.1.1 j.1.2 b
  have hρ : ∀ i, tsupport (ρ i) ⊆ U i := by
    intro i
    simpa [ρ, U] using Elliptic.pouTsupport_subset_chartAt_source (I := I) (M := M) i.1.1
  have hf : ∀ i j, ContinuousOn (f i j) (U i ∩ U j) := by
    intro i j
    simpa [f, U] using hg i.1.1 j.1.1 j.1.2
  obtain ⟨K, hK, hle⟩ :=
    DifferentialGeometry.Analysis.Calculus.Manifold.exists_uniform_bound_on_pairwise_partitionOfUnity_supports
      (ρ := ρ) hρ hf
  refine ⟨K, hK, ?_⟩
  intro γ α k b hb
  by_cases hγ : γ ∈ s
  · by_cases hα : α ∈ s
    · let i : ι := ⟨(γ, k), Finset.mem_product.mpr
        ⟨hγ, @Finset.mem_univ κ (Fintype.ofFinite κ) k⟩⟩
      let j : ι := ⟨(α, k), Finset.mem_product.mpr
        ⟨hα, @Finset.mem_univ κ (Fintype.ofFinite κ) k⟩⟩
      have hb' : b ∈ tsupport (ρ i) ∩ tsupport (ρ j) := by
        simpa [ρ, i, j] using hb
      have h := hle i j b hb'
      simpa [f, i, j] using h
    · have hemp := pouTsupport_inter_eq_empty_of_right_notMem_finset
        (I := I) (M := M) γ hα
      rw [hemp] at hb
      exact absurd hb (Set.notMem_empty b)
  · have hemp := pouTsupport_inter_eq_empty_of_left_notMem_finset
      (I := I) (M := M) hγ α
    rw [hemp] at hb
    exact absurd hb (Set.notMem_empty b)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem transitionCoeff_le_uniform_on_pouTsupport
    (r s : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ γ α : M, ∀ P₀ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s, ∀ b : M,
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        |TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ α P₀ Q b| ≤ K := by
  obtain ⟨K, hK, hle⟩ := exists_uniform_bound_on_pouTsupport_fintype
    (I := I) (M := M)
    (κ := DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s × DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (fun γ α k b => TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s γ α k.1 k.2 b)
    (fun γ α k =>
      (contMDiffOn_transitionCoeff (E := E) (I := I) (M := M) r s γ α k.1 k.2).continuousOn)
  exact ⟨K, hK, fun γ α P₀ Q b hb => hle γ α (P₀, Q) b hb⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma isOpen_extCoordChange_source (γ α : M) :
    IsOpen (((extChartAt I γ).symm ≫ extChartAt I α).source) := by
  classical
  rw [ext_coord_change_source (I := I) α γ, I.image_eq, I.range_eq_univ,
    Set.inter_univ]
  exact ((chartAt H γ).symm ≫ₕ chartAt H α).open_source.preimage I.continuous_symm

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma extChartAt_mem_extCoordChange_source
    {γ α : M} {b : M}
    (hbγ : b ∈ (chartAt H γ).source) (hbα : b ∈ (chartAt H α).source) :
    extChartAt I γ b ∈ ((extChartAt I γ).symm ≫ extChartAt I α).source := by
  classical
  have h_image := OpenPartialHomeomorph.extend_image_source_inter
    (I := I) (f := chartAt H γ) (f' := chartAt H α)
  change extChartAt I γ b ∈ (I.extendCoordChange (chartAt H γ) (chartAt H α)).source
  rw [← h_image]
  exact ⟨b, ⟨hbγ, hbα⟩, rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartTransition_fderiv_continuousOn (γ α : M) :
    ContinuousOn
      (fun b : M => ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)
        (extChartAt I γ b)‖)
      ((chartAt H γ).source ∩ (chartAt H α).source) := by
  classical
  let e : Set E := ((extChartAt I γ).symm ≫ extChartAt I α).source
  have he_open : IsOpen e := isOpen_extCoordChange_source (I := I) (M := M) γ α
  have hdiff : ContDiffOn ℝ ∞ (extChartAt I α ∘ (extChartAt I γ).symm) e :=
    contDiffOn_ext_coord_change (I := I) (n := ∞) α γ
  have hle : (1 : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast (by decide : (1 : ℕ∞) ≤ ⊤)
  have hfderiv : ContinuousOn
      (fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)) e :=
    hdiff.continuousOn_fderiv_of_isOpen he_open hle
  have hnorm : ContinuousOn
      (fun y : E => ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm) y‖) e :=
    continuous_norm.comp_continuousOn hfderiv
  have hchart : ContinuousOn (extChartAt I γ)
      ((chartAt H γ).source ∩ (chartAt H α).source) := by
    have h := continuousOn_extChartAt (I := I) γ
    rw [extChartAt_source (I := I)] at h
    exact h.mono (Set.inter_subset_left)
  have hmaps : MapsTo (extChartAt I γ)
      ((chartAt H γ).source ∩ (chartAt H α).source) e :=
    fun b hb => extChartAt_mem_extCoordChange_source (I := I) (M := M) hb.1 hb.2
  exact hnorm.comp' hchart hmaps

omit [NeZero (Module.finrank ℝ E)] in
theorem chartTransition_fderiv_le_uniform_on_pouTsupport :
    ∃ K_jacobian : ℝ, 0 ≤ K_jacobian ∧
      ∀ γ α : M, ∀ b : M,
        b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M γ : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
          tsupport (fun x : M =>
            ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
        ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)
            (extChartAt I γ b)‖ ≤ K_jacobian := by
  obtain ⟨K, hK, hle⟩ := exists_uniform_bound_on_pouTsupport_fintype
    (I := I) (M := M) (κ := Unit)
    (fun γ α _ b => ‖fderiv ℝ (extChartAt I α ∘ (extChartAt I γ).symm)
      (extChartAt I γ b)‖)
    (fun γ α _ => chartTransition_fderiv_continuousOn (I := I) (M := M) γ α)
  refine ⟨K, hK, ?_⟩
  intro γ α b hb
  have h := hle γ α Unit.unit b hb
  rwa [abs_of_nonneg (norm_nonneg _)] at h

end UniformBound




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition

end

module

public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Data.Bundle
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.Tactic.Cases
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import DifferentialGeometry.Geometry.TensorField.Coordinates.Field

@[expose] public section

namespace DifferentialGeometry.Tensor.RSTensor
noncomputable section

open _root_.Bundle Manifold DifferentialGeometry.Tensor0SBundle

open scoped Manifold Topology Bundle ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable (n : WithTop ℕ∞)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

noncomputable def toTensor02Fiber {x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    Tensor0SSpace 2 I x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    ((((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)).comp A).uncurryLeft

private lemma to02Tensor_trivialization_eq {x₀ x : M}
    (A : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    (trivializationAt (Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (fun y => Tensor0SBundle.Tensor0SSpace 2 I y) x₀
      ⟨x, toTensor02Fiber (I := I) (M := M) A⟩).2
      =
    (((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearMap)) ((((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)).comp
      ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x₀ ⟨x, A⟩).2)) := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  rw [show toTensor02Fiber (I := I) (M := M) A =
      ((((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)).comp A).uncurryLeft from
    tensor0SSpaceFiberContinuousLinearEquiv_symm_apply (I := I) 2 x _]
  ext m
  change (((e₀.continuousMultilinearMap ℝ 2)
      ⟨x, ((((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)).comp
        A).uncurryLeft⟩).2) m = _
  rw [_root_.Bundle.Trivialization.continuousMultilinearMap_apply]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ]
  have hx' : x ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, by simp⟩
  rw [hom_trivializationAt_apply]
  change (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)) (A
      ((Trivialization.symmL ℝ e₀ x) (m 0)))
      (Fin.tail fun i => (Trivialization.symmL ℝ e₀ x) (m i)) =
    (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)) (ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x
      A (m 0))
      (Fin.tail m)
  change A ((Trivialization.symmL ℝ e₀ x) (m 0))
      ((Trivialization.symmL ℝ e₀ x) (Fin.tail m 0)) =
    ContinuousLinearMap.inCoordinates E (TangentSpace I) (E →L[ℝ] ℝ)
      (fun y => TangentSpace I y →L[ℝ] ℝ) x₀ x x₀ x A (m 0) (Fin.tail m 0)
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  dsimp only [e₀]
  simp only [Trivialization.symmL_apply (trivializationAt E (TangentSpace I) x₀) hx,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq]

theorem contMDiffOn_toTensor0S {S : Set ℝ}
    (A : ∀ p : M × ℝ, TangentSpace I p.1 →L[ℝ] TangentSpace I p.1 →L[ℝ] ℝ)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.1 (A p))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x) p.1
        (((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap.comp
          (A p)).uncurryLeft))
      ((Set.univ : Set M) ×ˢ S) := by
  let := Tensor0SBundle.tensor0SBundleTopology
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  intro p₀ hp₀
  rw [_root_.Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  let eCLM := ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)
  let uCLM := ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearMap)
  have htriv := (_root_.Bundle.contMDiffWithinAt_totalSpace_iff
    (F := E →L[ℝ] E →L[ℝ] ℝ)
    (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)).mp
      (hA p₀ hp₀)
  have hcurried : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) ∞
      (fun p : M × ℝ => eCLM.comp
        ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p₀.1 ⟨p.1, A p⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    (contMDiffWithinAt_const (c := eCLM)).clm_comp htriv.2
  have hconverted : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => uCLM (eCLM.comp
        ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          p₀.1 ⟨p.1, A p⟩).2)))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    uCLM.contMDiff.contMDiffAt.comp_contMDiffWithinAt p₀ hcurried
  refine hconverted.congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in
        nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S),
        p.1 ∈ (trivializationAt E (TangentSpace I) p₀.1).baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        ((trivializationAt E (TangentSpace I) p₀.1).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt E (TangentSpace I) p₀.1))
    filter_upwards [hbase] with p hp
    exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := A p) hp
  · exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := A p₀) (mem_baseSet_trivializationAt E (TangentSpace I) p₀.1)

def _root_.Bundle.ContMDiffRiemannianMetric.toTensor0S
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [hM : IsManifold I (n + 1) M]
    (g : _root_.Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M -> Type _)) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (I := I) (M := M) (n := n) 2 := by
  unfold Tensor0SBundle.Tensor0SField
  letI := Tensor0SBundle.tensor0SBundleTopology
    (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  let eCLM := ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearMap)
  let uCLM := ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm.toContinuousLinearMap)
  let gI := _root_.Bundle.ContMDiffRiemannianMetric.inner g
  exact ⟨fun x => toTensor02Fiber (I := I) (M := M) (gI x), by
    rcases hM with ⟨⟩
    let : IsManifold I (n + 1) M := IsManifold.mk
    have := Tensor0SBundle.tensor0SBundle_smooth
      (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := n) 2
    intro x₀
    refine (contMDiffAt_section_iff (F := Tensor0SModel 2 ℝ E)
      (E := fun x : M => Tensor0SSpace 2 I x)
      (s := fun x => toTensor02Fiber (I := I) (M := M) (gI x)) x₀).mpr ?_
    have hTriv := (contMDiffAt_section_iff (F := E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ)
        (s := gI) (x₀ := x₀)).mp (g.contMDiff.contMDiffAt (x := x₀))
    have hCurried :
        ContMDiffAt I 𝓘(ℝ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ) n
          (fun x => eCLM.comp ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun b : M => TangentSpace I b →L[ℝ] TangentSpace I b →L[ℝ] ℝ) x₀
            ⟨x, gI x⟩).2)) x₀ := by
      exact (contMDiffAt_const (c := eCLM)).clm_comp hTriv
    refine (uCLM.contMDiffAt.comp x₀ hCurried).congr_of_eventuallyEq ?_
    filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) x₀)] with x hx
    exact to02Tensor_trivialization_eq (I := I) (M := M)
      (A := gI x) (x := x) (x₀ := x₀) hx⟩

@[simp]
theorem _root_.Bundle.ContMDiffRiemannianMetric.toTensor0S_apply
    {I : ModelWithCorners ℝ E H} {n : WithTop ℕ∞}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [IsManifold I (n + 1) M]
    (g : _root_.Bundle.ContMDiffRiemannianMetric I n E (TangentSpace I : M -> Type _))
    (x : M) (v : Fin 2 -> TangentSpace I x) :
    g.toTensor0S (I := I) (n := n) x v =
      (_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0) (v 1) := by
  simp only [_root_.Bundle.ContMDiffRiemannianMetric.toTensor0S,
    tensor0SBundleFiber.eq_1, id_eq, Fin.isValue]
  change ((_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0)) (Fin.tail v 0) =
    ((_root_.Bundle.ContMDiffRiemannianMetric.inner g) x (v 0)) (v 1)
  simp [Fin.tail]

end

end DifferentialGeometry.Tensor.RSTensor

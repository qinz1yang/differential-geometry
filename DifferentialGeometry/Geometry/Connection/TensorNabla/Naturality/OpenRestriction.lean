module

public import DifferentialGeometry.Geometry.Bundle.TangentOpenRestriction
public import DifferentialGeometry.Geometry.Connection.TensorNabla.InducedConnection

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] in
theorem tensor0SModelAt_opens (s : ℕ) {V : Opens M} (p x : V)
    (hxp : (x : M) ∈ (chartAt H (p : M)).source)
    (A : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      s (x : M)) :
    DifferentialGeometry.Geometry.Connection.TensorNabla.tensor0SModelAt (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := V) s p x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x)
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel A))
      = DifferentialGeometry.Geometry.Connection.TensorNabla.tensor0SModelAt (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
          s (p : M) (x : M) A := by
  have hsrc : x ∈ (chartAt H p).source := by
    rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    exact hxp
  have hL : (trivializationAt E (TangentSpace I (M := V)) p).symmL ℝ x
      = (tangentBundleCore I V).coordChange (achart H p) (achart H x) x :=
    TangentBundle.symmL_trivializationAt_eq_core hsrc
  have hR : (trivializationAt E (TangentSpace I (M := M)) (p : M)).symmL ℝ (x : M)
      = (tangentBundleCore I M).coordChange (achart H (p : M)) (achart H (x : M)) (x : M) :=
    TangentBundle.symmL_trivializationAt_eq_core hxp
  change ContinuousMultilinearMap.compContinuousLinearMap
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) s x
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x)
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel A)))
      (fun _ => (trivializationAt E (TangentSpace I (M := V)) p).symmL ℝ x)
    = ContinuousMultilinearMap.compContinuousLinearMap
      (DifferentialGeometry.Geometry.TensorField.tensor0SSpaceFiberContinuousLinearEquiv (I := I) s (x : M) A)
      (fun _ => (trivializationAt E (TangentSpace I (M := M)) (p : M)).symmL ℝ (x : M))
  rw [hL, hR, tangentCoordChange_opens (I := I) p x x hxp]
  congr 1

end DifferentialGeometry

namespace DifferentialGeometry

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff
noncomputable def restrictOpen0S {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (s : ℕ) [IsManifold I 1 M] {V : Opens M}
    (δ : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) s) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := V) (n := (∞ : WithTop ℕ∞)) s :=
  letI := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H)
    (I := I) (M := V) s
  { toFun := fun x =>
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (I := I) (x := x)
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (δ (x : M)))
    contMDiff_toFun := by
      intro x₀
      rw [Bundle.contMDiffAt_section_iff]
      have hM := δ.contMDiff_toFun.contMDiffAt (x := (x₀ : M))
      rw [Bundle.contMDiffAt_section_iff] at hM
      have hval : ContMDiffAt I I (∞ : WithTop ℕ∞) (Subtype.val : V → M) x₀ :=
        (contMDiff_subtype_val (I := I) (U := V)).contMDiffAt
      have hcomp := hM.comp x₀ hval
      refine hcomp.congr_of_eventuallyEq ?_
      have hnb : {x : V | (x : M) ∈ (chartAt H (x₀ : M)).source} ∈ 𝓝 x₀ :=
        ((chartAt H (x₀ : M)).open_source.preimage continuous_subtype_val).mem_nhds
          (mem_chart_source H (x₀ : M))
      filter_upwards [hnb] with x hx
      exact tensor0SModelAt_opens s x₀ x hx (δ (x : M)) }

end DifferentialGeometry

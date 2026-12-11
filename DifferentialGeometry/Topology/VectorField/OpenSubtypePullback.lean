module

public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.OpenSubtypeDiffeomorph
public import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization
public import DifferentialGeometry.Topology.VectorField.Transport

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem mpullback_openSubtype_symm (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (V : ∀ x : U, TangentSpace I x) {x : M} (hx : x ∈ U) :
    _root_.VectorField.mpullback I I (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U hU).symm V x =
      V ⟨x, hx⟩ := by
  let f := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U hU
  have hxf : x ∈ f.symm.source := by simpa [f] using hx
  change (mfderiv I I f.symm x).inverse (V (f.symm x)) = V ⟨x, hx⟩
  rw [DifferentialGeometry.VectorField.inverse_mfderiv_partialDiffeomorph f.symm (by simp) hxf]
  have hi : mfderiv I I f.symm.symm (f.symm x) = ContinuousLinearMap.id ℝ E :=
    DifferentialGeometry.mfderiv_subtype_val U (f.symm x)
  rw [hi]
  change V (f.symm x) = V ⟨x, hx⟩
  rw [DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph_symm_apply I U hU hx]

theorem mpullback_openSubtype (U : TopologicalSpace.Opens M) (hU : Nonempty U)
    (V : ∀ x : M, TangentSpace I x) (x : U) :
    _root_.VectorField.mpullback I I (DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U hU) V x =
      V x.val := by
  change (mfderiv I I (Subtype.val : U → M) x).inverse (V x.val) = V x.val
  rw [DifferentialGeometry.mfderiv_subtype_val]
  change (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap.inverse (V x.val) = V x.val
  rw [ContinuousLinearMap.inverse_equiv]
  rfl


section Restriction

variable [IsManifold I ∞ M]

theorem contMDiffOn_restrict_tangentSection (U : TopologicalSpace.Opens M)
    {V : (x : M) → TangentSpace I x} {O : Set M} (hO : IsOpen O)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) O) :
    ContMDiffOn I I.tangent ∞ (fun x : U => (⟨x, V x⟩ : TangentBundle I U))
      (Subtype.val ⁻¹' O) := by
  intro x hx
  let f := DifferentialGeometry.Manifold.openSubtypePartialDiffeomorph I U ⟨x⟩
  have hfx : f x = (x : M) := rfl
  have hVx : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle I M)) (f x) := by
    rw [hfx]
    exact hV.contMDiffAt (hO.mem_nhds hx)
  have h := DifferentialGeometry.VectorField.contMDiffAt_mpullback_partialDiffeomorph f
    (by simp) (x := x) (by simp [f]) hVx
  refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  exact Filter.Eventually.of_forall fun y => congrArg
    (fun v : TangentSpace I y => (⟨y, v⟩ : TangentBundle I U))
    (DifferentialGeometry.Topology.VectorField.mpullback_openSubtype I U ⟨x⟩ V y).symm

end Restriction

end DifferentialGeometry.Topology.VectorField

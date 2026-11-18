module

public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section


noncomputable section

namespace DifferentialGeometry

theorem mfderiv_subtypeVal_comp_opens
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : TopologicalSpace.Opens M} (Φ : M → M)
    (hΦ : ∀ x : U, MDifferentiableAt I I Φ x.1) (x : U) (V : TangentSpace I x) :
    mfderiv I I (Φ ∘ Subtype.val) x V = mfderiv I I Φ x.1 V := by
  have hval : MDifferentiableAt I I (Subtype.val : U → M) x :=
    (hasMFDerivAt_subtype_val (I := I) U x).mdifferentiableAt
  have hcomp := mfderiv_comp_apply (x := x) (f := (Subtype.val : U → M)) (g := Φ)
    (hΦ x) hval V
  simpa only [mfderiv_subtype_val_apply] using hcomp

end DifferentialGeometry

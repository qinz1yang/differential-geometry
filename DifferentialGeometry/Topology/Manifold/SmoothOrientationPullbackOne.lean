module

public import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
public import DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E H M F K N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [TopologicalSpace K] (J : ModelWithCorners ℝ F K)
variable [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

theorem continuousAt_coordinateDifferentialEquiv_one (f : M → N)
    (hf : ContMDiff I J 1 f) (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (p : M) :
    ContinuousAt (fun x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source) =>
      (coordinateDifferentialEquiv I J f hbij p x : E →L[ℝ] F))
        ⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩ := by
  have h : ContinuousAt (inTangentCoordinates I J id f (mfderiv I J f) p) p :=
    (hf.contMDiffAt.mfderiv_const (m := 0) (by simp)).continuousAt
  have h' := h.comp (continuous_subtype_val.continuousAt (x :=
    (⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩ :
      ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source))))
  have he : (fun x : ↥((chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source) =>
      (coordinateDifferentialEquiv I J f hbij p x : E →L[ℝ] F)) =
      (fun x => inTangentCoordinates I J id f (mfderiv I J f) p x.val) := by
    funext x
    exact coordinateDifferentialEquiv_eq I J f hbij p x
  rw [he]
  exact h'

theorem pullbackTangentOrientation_localRepresentations_one (f : M → N)
    (hf : ContMDiff I J 1 f) (hbij : ∀ x : M, Bijective (mfderiv I J f x))
    (o : SmoothOrientation J N) (p : M) :
    ∃ U : Opens M, ∃ hU : (U : Set M) ⊆ (chartAt H p).source,
      p ∈ U ∧ IsLocallyConstant (fun y : U =>
        Orientation.map _ (preferredChartTangentEquiv I p y.val (hU y.property)).toLinearEquiv
          (pullbackTangentOrientation I J f hbij o.val y.val)) := by
  let S : Opens M := ⟨(chartAt H p).source ∩ f ⁻¹' (chartAt K (f p)).source,
    (chartAt H p).open_source.inter ((chartAt K (f p)).open_source.preimage hf.continuous)⟩
  let pS : S := ⟨p, mem_chart_source H p, mem_chart_source K (f p)⟩
  let g : S → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun x =>
    Orientation.map _ (preferredChartTangentEquiv I p x.val x.property.1).toLinearEquiv
      (pullbackTangentOrientation I J f hbij o.val x.val)
  let C : S → E ≃L[ℝ] F := coordinateDifferentialEquiv I J f hbij p
  have hc : ContinuousAt (fun x : S => (C x : E →L[ℝ] F)) pS :=
    continuousAt_coordinateDifferentialEquiv_one I J f hf hbij p
  let tgt : S → Orientation ℝ F (Fin (Module.finrank ℝ F)) := fun x =>
    Orientation.map _ (preferredChartTangentEquiv J (f p) (f x.val) x.property.2).toLinearEquiv
      (o.val (f x.val))
  have htgt : IsLocallyConstant tgt :=
    (o.property (f p)).comp_continuous
      (f := fun x : S => (⟨f x.val, x.property.2⟩ : (chartAt K (f p)).source))
      ((hf.continuous.comp continuous_subtype_val).subtype_mk _)
  have h : ∀ᶠ x in 𝓝 pS, g x = g pS := by
    filter_upwards [inverseOrientationField_eventually_eq C pS hc tgt htgt] with x hx
    exact (coordinateDifferentialEquiv_orientation_pullback I J f hbij p x
      (o.val (f x.val))).symm.trans (hx.trans
        (coordinateDifferentialEquiv_orientation_pullback I J f hbij p pS (o.val (f p))))
  obtain ⟨U, hU, hpU, hg⟩ := locallyConstant_neighborhood_of_eventually_eq S pS g h
  exact ⟨U, fun y hy => (hU hy).1, hpU, hg⟩

def pullbackSmoothOrientationOne (f : M → N) (hf : ContMDiff I J 1 f)
    (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (o : SmoothOrientation J N) :
    SmoothOrientation I M :=
  smoothOrientationOfLocalRepresentations I (pullbackTangentOrientation I J f hbij o.val)
    (pullbackTangentOrientation_localRepresentations_one I J f hf hbij o)

theorem pullbackSmoothOrientationOne_apply (f : M → N) (hf : ContMDiff I J 1 f)
    (hbij : ∀ x : M, Bijective (mfderiv I J f x)) (o : SmoothOrientation J N) (x : M) :
    (pullbackSmoothOrientationOne I J f hf hbij o).val x =
      tangentOrientationEquiv (differentialEquivOfBijective I J f hbij x).symm.toLinearEquiv
        (o.val (f x)) := rfl

theorem nonempty_manifoldOrientation_pullback_one {n : ℕ} (f : M → N)
    (hf : ContMDiff I J 1 f) (hbij : ∀ x : M, Bijective (mfderiv I J f x))
    (oN : DifferentialGeometry.ManifoldOrientation J N n) (hE : Module.finrank ℝ E = n) :
    Nonempty (DifferentialGeometry.ManifoldOrientation I M n) := by
  have hF := oN.dimension_eq
  subst hF
  obtain ⟨O, -⟩ := exists_manifoldOrientation_eq_of_smoothOrientation I
    (pullbackSmoothOrientationOne I J f hf hbij
      (smoothOrientationOfManifoldOrientation J oN))
  exact ⟨hE ▸ O⟩

end DifferentialGeometry.Topology.Manifold

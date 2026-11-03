module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Covering.SmoothLift
public import DifferentialGeometry.Topology.Manifold.AddCircle.CircleDiffeomorphism

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem surjective_circleExp : Function.Surjective Circle.exp := by
  intro z
  obtain ⟨a, ha⟩ := AddCircle.diffeomorphCircle.surjective z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
  exact ⟨2 * Real.pi * t, by rw [← AddCircle.diffeomorphCircle_apply_coe]; exact ha⟩

theorem exists_contMDiff_lift_circle {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    [SimplyConnectedSpace X] {f : X → Circle} (hf : ContMDiff I (𝓡 1) ∞ f) :
    ∃ F : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ ∀ x, Circle.exp (F x) = f x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let g : X → AddCircle (1 : ℝ) := fun x => AddCircle.diffeomorphCircle.symm (f x)
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g :=
    AddCircle.diffeomorphCircle.symm.contMDiff.comp hf
  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (g x₀)
  obtain ⟨F, -, hF, hFs⟩ := exists_smooth_lift_of_simplyConnected
    (p := fun t : ℝ => (t : AddCircle (1 : ℝ))) (AddCircle.isCoveringMap_coe (p := (1 : ℝ)))
    (AddCircle.isLocalDiffeomorph_coe) g hg x₀ a₀ ha₀
  refine ⟨fun x => 2 * Real.pi * F x, ?_, fun x => ?_⟩
  · exact (contDiff_const.mul contDiff_id).contMDiff.comp hFs
  have h1 : ((F x : ℝ) : AddCircle (1 : ℝ)) = AddCircle.diffeomorphCircle.symm (f x) := hF x
  rw [← AddCircle.diffeomorphCircle_apply_coe]
  rw [h1]
  exact AddCircle.diffeomorphCircle.apply_symm_apply (f x)

end DifferentialGeometry.Topology

namespace ContinuousMap

theorem exists_real_lift_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    (g : C(X, Circle)) (hg : g.Nullhomotopic) :
    ∃ l : C(X, ℝ), ∀ x, Circle.exp (l x) = g x := by
  obtain ⟨y, ⟨H⟩⟩ := hg
  obtain ⟨a, ha⟩ := DifferentialGeometry.Topology.surjective_circleExp y
  have hcov : IsCoveringMap Circle.exp := Circle.isCoveringMap_exp
  have hzero : ∀ x, H.symm (0, x) = Circle.exp a := fun x =>
    (H.symm.apply_zero x).trans ha.symm
  let L := hcov.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const X a) hzero
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_⟩
  exact (congrFun (hcov.liftHomotopy_lifts H.symm.toContinuousMap
    (ContinuousMap.const X a) hzero) (1, x)).trans (H.symm.apply_one x)

end ContinuousMap

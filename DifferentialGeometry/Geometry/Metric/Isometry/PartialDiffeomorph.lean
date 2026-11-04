module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

private theorem mfderiv_apply_mfderiv_symm_apply_of_mem_target
    {A B : Type*} [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace B] [ChartedSpace H B]
    (e : PartialDiffeomorph I I A B ∞) {z : B} (hz : z ∈ e.target)
    (v : TangentSpace I z) :
    mfderiv I I e (e.symm z) (mfderiv I I e.symm z v) = v := by
  have hsrc : e.symm z ∈ e.source := e.map_target hz
  have hloc : (fun q => e (e.symm q)) =ᶠ[nhds z] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun q hq => e.right_inv' hq
  have hcomp := mfderiv_comp z (e.mdifferentiableAt (by decide) hsrc)
    (e.symm.mdifferentiableAt (by decide) hz)
  have h1 : mfderiv I I (fun q => e (e.symm q)) z v =
      mfderiv I I e (e.symm z) (mfderiv I I e.symm z v) :=
    DFunLike.congr_fun hcomp v
  rw [hloc.mfderiv_eq, mfderiv_id] at h1
  exact h1.symm

theorem isometryOn_symm_of_isometryOn {A B : Type*} [TopologicalSpace A]
    [ChartedSpace H A] [IsManifold I ∞ A] [TopologicalSpace B]
    [ChartedSpace H B] [IsManifold I ∞ B] (e : PartialDiffeomorph I I A B ∞)
    {gA : SmoothRiemannianMetric I A} {gB : SmoothRiemannianMetric I B}
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace I z,
      gB.inner (e z) (mfderiv I I e z v) (mfderiv I I e z w) = gA.inner z v w) :
    ∀ z ∈ e.symm.source, ∀ v w : TangentSpace I z,
      gA.inner (e.symm z) (mfderiv I I e.symm z v) (mfderiv I I e.symm z w) =
        gB.inner z v w := by
  intro z hz v w
  have hz' : z ∈ e.target := hz
  have hsrc : e.symm z ∈ e.source := e.map_target hz'
  have h := hiso (e.symm z) hsrc (mfderiv I I e.symm z v) (mfderiv I I e.symm z w)
  rw [mfderiv_apply_mfderiv_symm_apply_of_mem_target e hz',
    mfderiv_apply_mfderiv_symm_apply_of_mem_target e hz'] at h
  have hez : e (e.symm z) = z := e.right_inv' hz'
  rw [← h]
  generalize e (e.symm z) = y at hez ⊢
  subst hez
  rfl

end DifferentialGeometry.Geometry.Metric

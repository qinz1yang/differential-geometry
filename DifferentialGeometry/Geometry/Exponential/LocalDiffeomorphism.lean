module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Set Function Filter Metric Bundle Manifold
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

section LocalDiffeomorph

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

theorem expMap_isLocalDiffeomorphAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I 1
      (fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M))
      (0 : E) := by
  let f : E → M :=
    fun v : E => (expMap (I := I) g p (show TangentSpace I p from v) : M)
  have hf : ContMDiffAt 𝓘(ℝ, E) I 1 f (0 : E) :=
    expMap_contMDiffAt_zero (I := I) g p
  have hinv : (mfderiv 𝓘(ℝ, E) I f (0 : E)).IsInvertible := by
    dsimp only [f]
    rw [mfderiv_expMap_at_zero (I := I) g p]
    exact ContinuousLinearMap.isInvertible_equiv
      (f := ContinuousLinearEquiv.refl ℝ E)
  exact DifferentialGeometry.Coordinates.contMDiffAt_isLocalDiffeomorphAt_of_mfderiv
    (I := 𝓘(ℝ, E)) (J := I) (n := 1) (f := f) (x := 0)
    le_rfl (by decide) hf hinv

theorem exists_open_nhds_expMap_diffeoOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      (0 : E) ∈ Φ.source ∧
      ∀ v ∈ Φ.source,
        Φ v = (expMap (I := I) g p (show TangentSpace I p from v) : M) := by
  obtain ⟨Φ, h0, hEq⟩ := expMap_isLocalDiffeomorphAt_zero (I := I) g p
  exact ⟨Φ, h0, fun v hv => (hEq hv).symm⟩

theorem exists_exp_pd_chart
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1,
      (0 : E) ∈ Φ.source ∧
      (∀ v ∈ Φ.source,
        Φ v = (expMap (I := I) g p (show TangentSpace I p from v) : M)) ∧
      Φ.target ⊆ (chartAt H p).source := by
  obtain ⟨Φ, h0Φ, hEqΦ⟩ := expMap_isLocalDiffeomorphAt_zero (I := I) g p
  let S : Set E := Φ.source ∩ Φ ⁻¹' (chartAt H p).source
  have hSopen : IsOpen S :=
    Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
      Φ.open_source (chartAt H p).open_source
  have hf0 : (expMap (I := I) g p (show TangentSpace I p from (0 : E)) : M)
      ∈ (chartAt H p).source := by
    have hzero :
        (expMap (I := I) g p (show TangentSpace I p from (0 : E)) : M) = p :=
      expMap_zero (I := I) g p
    rw [hzero]
    exact mem_chart_source H p
  have h0S : (0 : E) ∈ S := by
    refine ⟨h0Φ, ?_⟩
    change Φ (0 : E) ∈ (chartAt H p).source
    rw [← hEqΦ h0Φ]
    exact hf0
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    { toFun := Φ
      invFun := Φ.symm
      source := S
      target := Φ '' S
      map_source' := by
        intro v hv
        exact ⟨v, hv, rfl⟩
      map_target' := by
        rintro y ⟨v, hv, rfl⟩
        change Φ.toPartialEquiv.symm (Φ.toPartialEquiv v) ∈ S
        rw [Φ.toPartialEquiv.left_inv hv.1]
        exact hv
      left_inv' := by
        intro v hv
        exact Φ.toPartialEquiv.left_inv hv.1
      right_inv' := by
        rintro y ⟨v, hv, rfl⟩
        exact Φ.toPartialEquiv.right_inv (Φ.toPartialEquiv.map_source hv.1)
      open_source := hSopen
      open_target := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
        hSopen (fun v hv => hv.1)
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono (fun v hv => hv.1)
      contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono (by
        rintro y ⟨v, hv, rfl⟩
        exact Φ.toPartialEquiv.map_source hv.1) }
  refine ⟨Ψ, h0S, ?_, ?_⟩
  · intro v hv
    exact (hEqΦ hv.1).symm
  · rintro y ⟨v, hv, rfl⟩
    exact hv.2

end LocalDiffeomorph

end Exponential
end Riemannian
end Geometry
end DifferentialGeometry

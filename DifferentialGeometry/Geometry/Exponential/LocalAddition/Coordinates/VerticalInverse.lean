module

public import DifferentialGeometry.Geometry.Exponential.LocalAddition.Coordinates.Target
public import DifferentialGeometry.Analysis.Calculus.Inverse.PartialDerivative
import all DifferentialGeometry.Geometry.Exponential.LocalAddition.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Exponential.LocalAddition

open DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M]

private theorem targetCoordinates_contDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ 2 (targetCoordinates (I := I) g p)
      (zeroCoordinates (I := I) p) := by
  have hmd := connectedComponentDiagonalExponential_contMDiffAt_zero (I := I) g p 2
  rw [contMDiffAt_iff] at hmd
  obtain ⟨_, hcd⟩ := hmd
  have hrange : range I.tangent = (univ : Set (E × E)) :=
    ModelWithCorners.Boundaryless.range_eq_univ
  rw [hrange] at hcd
  have hchart : ContDiffAt ℝ 2 (localAdditionCoordinateMap (I := I) g p)
      (zeroCoordinates (I := I) p) := by
    have hraw := (contDiffWithinAt_univ.mp hcd).of_le
      (show (2 : WithTop ℕ∞) ≤ (↑(↑(2 : ℕ) : ℕ∞) : WithTop ℕ∞) by norm_num)
    simpa only [localAdditionCoordinateMap, zeroCoordinates] using hraw
  change ContDiffAt ℝ 2 (fun z => (localAdditionCoordinateMap (I := I) g p z).2)
    (zeroCoordinates (I := I) p)
  exact hchart.snd

theorem partialFDeriv₂_targetCoordinates_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    partialFDeriv₂ (targetCoordinates (I := I) g p)
        (zeroCoordinates (I := I) p).1
        (zeroCoordinates (I := I) p).2 =
      ContinuousLinearMap.id ℝ E := by
  apply ContinuousLinearMap.ext
  intro v
  simpa only [partialFDeriv₂, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.id_apply] using
    targetCoordinates_fderiv_vertical (I := I) g p 1 le_rfl v

theorem partialFDeriv₂_targetCoordinates_contDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ 1
      (fun z : E × E =>
        partialFDeriv₂ (targetCoordinates (I := I) g p) z.1 z.2)
      (zeroCoordinates (I := I) p) := by
  let restrictVert : ((E × E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.compL ℝ E (E × E) E).flip
      (ContinuousLinearMap.inr ℝ E E)
  have hdf : ContDiffAt ℝ 1
      (fderiv ℝ (targetCoordinates (I := I) g p))
      (zeroCoordinates (I := I) p) :=
    (targetCoordinates_contDiffAt (I := I) g p).fderiv_right (by norm_num)
  have hcomp : ContDiffAt ℝ 1
      (fun z => restrictVert
        (fderiv ℝ (targetCoordinates (I := I) g p) z))
      (zeroCoordinates (I := I) p) :=
    restrictVert.contDiff.contDiffAt.comp
      (zeroCoordinates (I := I) p) hdf
  change ContDiffAt ℝ 1
    (fun z : E × E => restrictVert
      (fderiv ℝ (targetCoordinates (I := I) g p) (z.1, z.2)))
    (zeroCoordinates (I := I) p)
  rw [show (fun z : E × E => restrictVert
      (fderiv ℝ (targetCoordinates (I := I) g p) (z.1, z.2))) =
      fun z => restrictVert (fderiv ℝ (targetCoordinates (I := I) g p) z) by
    funext z
    rw [Prod.eta]]
  exact hcomp

theorem inverse_partialFDeriv₂_targetCoordinates_contDiffAt
    (g : SmoothRiemannianMetric I M) (p : M) :
    ContDiffAt ℝ 1
      (fun z : E × E =>
        (partialFDeriv₂ (targetCoordinates (I := I) g p) z.1 z.2).inverse)
      (zeroCoordinates (I := I) p) := by
  have hJ : (partialFDeriv₂ (targetCoordinates (I := I) g p)
      (zeroCoordinates (I := I) p).1
      (zeroCoordinates (I := I) p).2).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    simpa only [ContinuousLinearEquiv.coe_refl] using
      (partialFDeriv₂_targetCoordinates_zero (I := I) g p).symm
  exact DifferentialGeometry.Analysis.contDiffAt_inverse_partialFDeriv₂
    (F := targetCoordinates (I := I) g p)
    (p0 := (zeroCoordinates (I := I) p).1)
    (x0 := (zeroCoordinates (I := I) p).2)
    (targetCoordinates_contDiffAt (I := I) g p) hJ

theorem exists_partialFDeriv₂_targetCoordinates_inverse_on_closedBall
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r > 0,
      IsCompact (Metric.closedBall (zeroCoordinates (I := I) p) r) ∧
      (∀ z ∈ Metric.closedBall (zeroCoordinates (I := I) p) r,
        (partialFDeriv₂ (targetCoordinates (I := I) g p) z.1 z.2).IsInvertible) ∧
      ContinuousOn
        (fun z : E × E =>
          (partialFDeriv₂ (targetCoordinates (I := I) g p) z.1 z.2).inverse)
        (Metric.closedBall (zeroCoordinates (I := I) p) r) := by
  have hJ : (partialFDeriv₂ (targetCoordinates (I := I) g p)
      (zeroCoordinates (I := I) p).1
      (zeroCoordinates (I := I) p).2).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    simpa only [ContinuousLinearEquiv.coe_refl] using
      (partialFDeriv₂_targetCoordinates_zero (I := I) g p).symm
  obtain ⟨r, hr, hinv, hcont⟩ :=
    DifferentialGeometry.Analysis.exists_isInvertible_partialFDeriv₂_on_closedBall
      (F := targetCoordinates (I := I) g p)
      (p0 := (zeroCoordinates (I := I) p).1)
      (x0 := (zeroCoordinates (I := I) p).2)
      (targetCoordinates_contDiffAt (I := I) g p) hJ
  exact ⟨r, hr, isCompact_closedBall _ _, hinv, hcont⟩

end DifferentialGeometry.Geometry.Riemannian.Exponential.LocalAddition

end

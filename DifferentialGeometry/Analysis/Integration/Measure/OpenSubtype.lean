module

public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Measure.AEMeasurable
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.Measure

open _root_.Manifold Set MeasureTheory
open scoped _root_.Manifold ContDiff ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [local instance] borel
private local instance : BorelSpace M := ⟨rfl⟩
local instance borelMeasurableSpaceOpens
    (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private def openSubtypePartialDiffeomorphOne (U : TopologicalSpace.Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I I U M 1 where
  toPartialEquiv := (U.openPartialHomeomorphSubtypeCoe hU).toPartialEquiv
  open_source := isOpen_univ
  open_target := by simpa using U.isOpen
  contMDiffOn_toFun := (contMDiff_subtype_val (I := I) (U := U) (n := 1)).contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    have hxU : x ∈ U := by simpa using hx
    have hs : ContMDiffAt I I ∞ (U.openPartialHomeomorphSubtypeCoe hU).symm x := by
      apply (ContMDiffAt.subtypeVal_comp_iff U _ x).mp
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy
      exact (U.openPartialHomeomorphSubtypeCoe hU).right_inv (by simpa using hy)
    exact hs.contMDiffWithinAt.of_le (by norm_num)

theorem map_riemannianVolumeMeasure_restrictOpen
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
    Measure.map (Subtype.val : U → M)
      (Riemannian.riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) =
      (Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict U := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  by_cases hU : Nonempty U
  · let Φ := openSubtypePartialDiffeomorphOne (I := I) U hU
    have hm : ∀ x ∈ Φ.source, ∀ v w, (g.restrictOpen U).inner x v w =
        g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
      intro x _ v w
      change g.inner (x : M) v w =
        g.inner (x : M) (mfderiv I I (Subtype.val : U → M) x v)
          (mfderiv I I (Subtype.val : U → M) x w)
      rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    have hv := riemannianVolumeMeasure_partialIsometry (g.restrictOpen U) g Φ hm
    have hs : Φ.source = Set.univ := rfl
    have ht : Φ.target = U := by simp [Φ, openSubtypePartialDiffeomorphOne]
    rw [hs, Measure.restrict_univ, ht] at hv
    have hi : AEMeasurable Φ.symm ((Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict U) := by
      have hi' : AEMeasurable Φ.symm
          ((Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict Φ.target) :=
        Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
      rwa [ht] at hi'
    rw [hv, AEMeasurable.map_map_of_aemeasurable
      continuous_subtype_val.measurable.aemeasurable hi]
    calc
      _ = Measure.map id ((Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict U) := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
        exact Φ.toPartialEquiv.right_inv (by simpa only [ht] using hy)
      _ = _ := Measure.map_id
  · let : IsEmpty U := not_nonempty_iff.mp hU
    have hUe : (U : Set M) = ∅ := by
      ext x
      exact ⟨fun hx => isEmptyElim (⟨x, hx⟩ : U), fun hx => hx.elim⟩
    have hz : Riemannian.riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U) = 0 :=
      Subsingleton.elim _ _
    rw [hz, Measure.map_zero]
    exact (show (Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict U = 0 by
      rw [hUe, Measure.restrict_empty]).symm

end

end DifferentialGeometry.Analysis.Integration.Measure

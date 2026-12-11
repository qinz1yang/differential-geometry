module

public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Bounds
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Support
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Wkp.Transport
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section


noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Tensor

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem pouCutoffMul (α : M) (x : M) (v : ℝ) :
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x * v =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        (((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
          M → ℝ) x * v) := by
  classical
  by_cases hρ : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hρ, zero_mul, zero_mul]
  · have hχ : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
        M → ℝ) x = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) α (subset_tsupport _ hρ)
    rw [hχ, one_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
theorem secComp_coord
    (r s : ℕ) (S : RSTensorSection I M r s) (α : M)
    (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) {x : M}
    (hx : x ∈ (chartAt H α).source) :
    secChartComp (I := I) (M := M) r s S α P.1 P.2
        (toEuclidean (E := E) (extChartAt I α x)) =
      secCompPou (I := I) (M := M) r s S α P.1 P.2 x := by
  have : ContinuousSMul ℝ E := inferInstance
  have : T2Space E := inferInstance
  rw [secComp_apply_mem (I := I) (M := M) r s S α P.1 P.2
      (EigenvectorWeakSolution.SmoothRepresentative.toEuclidean_extChartAt_mem_chartTargetEuclid
        (I := I) (M := M) α hx),
    EigenvectorWeakSolution.SmoothRepresentative.symm_toEuclidean_symm_toEuclidean_extChartAt
      (I := I) (M := M) α hx]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem pouRawTrans
    (r s : ℕ) (S : RSTensorSection I M r s) (β α : M)
    (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) {x : M}
    (hxα : x ∈ (chartAt H α).source) :
    ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        secCompRaw (I := I) (M := M) r s S α P.1 P.2 x =
      ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
            M → ℝ) x *
          ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q x *
            secCompPou (I := I) (M := M) r s S β Q.1 Q.2 x := by
  classical
  by_cases hβ : ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hβ, zero_mul]
    refine (Finset.sum_eq_zero (fun Q _ => ?_)).symm
    unfold secCompPou
    rw [hβ, zero_mul, mul_zero]
  · have hx_support : x ∈ tsupport
        (fun y : M => ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) y) :=
      subset_tsupport _ hβ
    have hxβ : x ∈ (chartAt H β).source :=
      chartAtlasPOU_isSubordinate I M β hx_support
    have hχβ : ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
        M → ℝ) x = 1 :=
      chartKernelCutoff_eqOn_one (I := I) (M := M) β hx_support
    have hdecomp := secCompRaw_trans (E := E) (I := I) (M := M)
      r s S β α P ⟨hxβ, hxα⟩
    rw [hdecomp, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    unfold secCompPou
    rw [hχβ, one_mul]
    exact mul_left_comm _ _ _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem repCoeffEq
    (r s : ℕ) (β α : M)
    (P Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) {v : EuclN → ℝ}
    (hv : tsupport v ⊆ Approximation.Density.chartImagePOUTsupport (I := I) (M := M) β)
    {x : M} (hxβ : x ∈ (chartAt H β).source) :
    ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        (ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q x *
          v (toEuclidean (E := E) (extChartAt I β x))) =
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
        (ChartTransition.transportCoeffManifold (I := I) (M := M) r s β α P Q x *
          v (toEuclidean (E := E) (extChartAt I β x))) := by
  classical
  have : ContinuousSMul ℝ E := inferInstance
  have : T2Space E := inferInstance
  by_cases hρα : ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0
  · rw [hρα, zero_mul, zero_mul]
  set p : EuclN := toEuclidean (E := E) (extChartAt I β x) with hp_def
  by_cases hvx : v p = 0
  · simp only [hvx, mul_zero]
  have hxα_support : x ∈ tsupport
      (fun z : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) z) :=
    subset_tsupport _ hρα
  have hχα : ((chartKernelCutoff (I := I) (M := M) α : C^∞⟮I, M; ℝ⟯) :
      M → ℝ) x = 1 :=
    chartKernelCutoff_eqOn_one (I := I) (M := M) α hxα_support
  have hy_support := hv (subset_tsupport _ hvx)
  unfold Approximation.Density.chartImagePOUTsupport at hy_support
  obtain ⟨z, hz, hzy⟩ := hy_support
  obtain ⟨w, hw_support, hwz⟩ := hz
  have hwβ : w ∈ (chartAt H β).source :=
    chartAtlasPOU_isSubordinate I M β hw_support
  have hw_ext : w ∈ (extChartAt I β).source := by
    rw [extChartAt_source]
    exact hwβ
  have hx_ext : x ∈ (extChartAt I β).source := by
    rw [extChartAt_source]
    exact hxβ
  have hcoord : toEuclidean (E := E) (extChartAt I β w) = p := by
    rw [hwz, hzy]
  have hext : extChartAt I β w = extChartAt I β x :=
    (toEuclidean (E := E)).injective (hcoord.trans hp_def)
  have hwx : w = x := (extChartAt I β).injOn hw_ext hx_ext hext
  have hχβ : ((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
      M → ℝ) x = 1 := by
    rw [← hwx]
    exact chartKernelCutoff_eqOn_one (I := I) (M := M) β hw_support
  rw [ChartTransition.transportCoeffManifold_apply, hχα, hχβ, one_mul, one_mul]

omit [NeZero (Module.finrank ℝ E)] in
theorem secPullLimitEq
    (r s k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (u : ℕ → WkpTensor (I := I) (M := M) r s k p hp)
    (h_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n : ℕ,
      N ≤ m → N ≤ n →
      wkpTensorNorm (I := I) (M := M) k p
        ((u m).1 - (u n).1) ≤ ENNReal.ofReal ε)
    (β α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    secChartComp (I := I) (M := M) r s
        (secModelPull (I := I) (M := M) r s β
          (secModelLimit (I := I) (M := M) r s k hp u h_cauchy β))
        α P.1 P.2 =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        secTransTerm (I := I) (M := M) r s β α P Q
          (secCompRep (I := I) (M := M) r s k hp u
            h_cauchy β Q.1 Q.2) y) := by
  classical
  have : ContinuousSMul ℝ E := inferInstance
  have : T2Space E := inferInstance
  have hmem : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)),
      y ∈ chartTargetEuclid (I := I) (M := M) α :=
    ae_restrict_mem (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)
  filter_upwards [hmem] with y hy
  set x : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hx_def
  have hxα : x ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [secComp_apply_mem (I := I) (M := M) r s _ α P.1 P.2 hy]
  unfold secCompPou
  by_cases hxβ : x ∈ (chartAt H β).source
  · rw [secPull_raw_trans (E := E) (I := I) (M := M) r s β α
      (secModelLimit (I := I) (M := M) r s k hp u h_cauchy β)
      P ⟨hxβ, hxα⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro Q _
    rw [secModelLimit_proj (I := I) (M := M) r s k hp u
      h_cauchy β (toEuclidean (E := E) (extChartAt I β x)) Q.1 Q.2]
    unfold secTransTerm chartPushed
    rw [chartPullback_apply_of_mem (I := I) (M := M) β _ hxβ,
      transCoeffE_apply (I := I) (M := M) r s β α P Q hxβ]
    exact repCoeffEq (I := I) (M := M) r s β α P Q
      (secCompRep_support (I := I) (M := M) r s k hp u
        h_cauchy β Q.1 Q.2) hxβ
  · have hpull : secModelPull (I := I) (M := M) r s β
        (secModelLimit (I := I) (M := M) r s k hp u h_cauchy β) x = 0 := by
      unfold secModelPull
      rw [dite_eq_right hxβ]
    have htriv :
        secTriv (I := I) (M := M) r s
            (secModelPull (I := I) (M := M) r s β
              (secModelLimit (I := I) (M := M) r s k hp u h_cauchy β))
            α x = 0 := by
      unfold secTriv
      let : NormedAddCommGroup (TensorRSModel r s ℝ E) :=
        tensorRSModelNormedAddCommGroup r s
      let : NormedSpace ℝ (TensorRSModel r s ℝ E) :=
        tensorRSModelNormedSpace r s
      let L : TensorRSSpace r s I x →L[ℝ] TensorRSModel r s ℝ E :=
        (trivializationAt (TensorRSModel r s ℝ E)
          (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ x
      change L
        (secModelPull (I := I) (M := M) r s β
          (secModelLimit (I := I) (M := M) r s k hp u h_cauchy β) x) = 0
      rw [hpull]
      exact L.map_zero
    have hproj :
        DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s P.1 P.2
            (0 : TensorRSModel r s ℝ E) = 0 :=
      (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentProjection (E := E) r s P.1 P.2).map_zero
    unfold secCompRaw
    rw [htriv, hproj, mul_zero]
    refine (Finset.sum_eq_zero (fun Q _ => ?_)).symm
    unfold secTransTerm chartPushed
    rw [chartPullback_apply_of_notMem (I := I) (M := M) β _ hxβ, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem secCompDecomp
    (r s : ℕ)
    (S : RSTensorSection I M r s) (α : M)
    (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    secChartComp (I := I) (M := M) r s S α P.1 P.2 =ᵐ[
      (volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      (fun y => ∑ β ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          secTransTerm (I := I) (M := M) r s β α P Q
            (secChartComp (I := I) (M := M) r s S β Q.1 Q.2) y) := by
  classical
  have : ContinuousSMul ℝ E := inferInstance
  have : T2Space E := inferInstance
  have hmem : ∀ᵐ y ∂((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)),
      y ∈ chartTargetEuclid (I := I) (M := M) α :=
    ae_restrict_mem (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)
  filter_upwards [hmem] with y hy
  set x : M := (extChartAt I α).invFun
    ((toEuclidean (E := E)).toLinearEquiv.invFun y) with hx_def
  have hxα : x ∈ (chartAt H α).source :=
    Integration.Measure.Chart.symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [secComp_apply_mem (I := I) (M := M) r s S α P.1 P.2 hy]
  change secCompPou (I := I) (M := M) r s S α P.1 P.2 x = _
  unfold secCompPou
  have hsum := Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  calc
    _ = ∑ β ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
          (((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            secCompRaw (I := I) (M := M) r s S α P.1 P.2 x) := by
      symm
      rw [← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
    _ = ∑ β ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          secTransTerm (I := I) (M := M) r s β α P Q
            (secChartComp (I := I) (M := M) r s S β Q.1 Q.2) y := by
      refine Finset.sum_congr rfl ?_
      intro β _
      by_cases hxβ : x ∈ (chartAt H β).source
      · rw [pouRawTrans (E := E) (I := I) (M := M) r s S β α P hxα,
          Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro Q _
        unfold secTransTerm chartPushed
        change _ =
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            chartPullback (I := I) (M := M) β
              (fun z => transCoeffE (I := I) (M := M) r s β α P Q z *
                secChartComp (I := I) (M := M) r s S β Q.1 Q.2 z) x
        simp only [chartPullback_apply_of_mem (I := I) (M := M) β _ hxβ,
          transCoeffE_apply (I := I) (M := M) r s β α P Q hxβ,
          secComp_coord (I := I) (M := M) r s S β Q hxβ,
          ChartTransition.transportCoeffManifold_apply]
        have hcut := pouCutoffMul (I := I) (M := M) α x
          (((chartKernelCutoff (I := I) (M := M) β : C^∞⟮I, M; ℝ⟯) :
              M → ℝ) x *
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q x *
              secCompPou (I := I) (M := M) r s S β Q.1 Q.2 x)
        simpa only [mul_assoc] using hcut
      · have hρβ : ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0 := by
          by_contra hne
          exact hxβ (chartAtlasPOU_isSubordinate I M β (subset_tsupport _ hne))
        rw [hρβ, zero_mul, mul_zero]
        refine (Finset.sum_eq_zero (fun Q _ => ?_)).symm
        unfold secTransTerm chartPushed
        change
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x *
            chartPullback (I := I) (M := M) β
              (fun z => transCoeffE (I := I) (M := M) r s β α P Q z *
                secChartComp (I := I) (M := M) r s S β Q.1 Q.2 z) x = 0
        rw [chartPullback_apply_of_notMem (I := I) (M := M) β _ hxβ, mul_zero]

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry

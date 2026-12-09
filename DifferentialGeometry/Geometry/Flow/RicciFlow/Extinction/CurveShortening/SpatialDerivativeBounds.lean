module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.SpatialDerivativeBounds
import all DifferentialGeometry.Geometry.Flow.CurveShortening.SpatialDerivativeBounds
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ParameterSpeedBounds
public import DifferentialGeometry.Geometry.Metric.Family.CovariantDerivativeBounds
public import DifferentialGeometry.Analysis.Calculus.FiniteDimensional.DerivativeBounds

public section

open scoped ContDiff

open Set
open scoped Manifold
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDeriv_comp_lift_bounds_on_Ico_of_curvature_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (f : M → F) (hf : ContMDiff I 𝓘(ℝ, F) ∞ f) (s : ℝ) (has : a < s) :
    ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, t ∈ Ico s T →
      ‖iteratedDeriv j (fun y => f (c.lift y t)) x‖ ≤ C := by
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  have hT := c.exists_iteratedDs_unitTangent_bounds_on_Ico_of_curvature_le B haT hTb hc hcurv s has
  have hv := c.exists_iteratedDeriv_speed_bounds_on_Ico_of_curvature_le B haT hTb hc hcurv s has
  intro j
  apply c.exists_iteratedDeriv_comp_lift_bound B.family.metric B.smooth isCompact_Icc
    B.regular (fun t ht => by exact ⟨has.le.trans ht.1, ht.2.le.trans hTb⟩)
    (hc.smooth.mono (prod_mono_right hsub)) (fun x t ht => hc.immersed x t (hsub ht))
    f hf hT j
  exact fun i _ => hv i

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

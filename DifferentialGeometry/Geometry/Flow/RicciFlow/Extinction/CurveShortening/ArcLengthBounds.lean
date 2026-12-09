module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.ArcLengthBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.CurvatureDerivativeBounds
public import DifferentialGeometry.Geometry.Curve.ArcLengthBounds

public section

open Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M] [I.Boundaryless]

variable [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}

theorem exists_iteratedDs_unitTangent_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      Real.sqrt (c.normSq B.family.metric
        (c.iteratedDs B.family.metric m (c.unitTangent B.family.metric)) x t) ≤ C := by
  obtain ⟨A, hA, hbound⟩ := c.exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  exact c.exists_iteratedDs_unitTangent_bounds_of_curvature_bounds B.family.metric
    (fun x t ht => hc.immersed x t (hsub ht)) (fun m =>
      ⟨Real.sqrt (A m), fun x t ht => Real.sqrt_le_sqrt (hbound m x t ht)⟩)

theorem exists_iterated_ds_curvatureSq_bounds_on_Ico_of_curvature_le
    (B : RicciBackground (I := I) (M := M) D a b) {T : ℝ}
    (haT : a < T) (hTb : T ≤ b) (c : CurveMap M)
    (hc : c.IsSolutionOn B.family.metric (Ico a T)) {K : ℝ}
    (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (s : ℝ) (has : a < s) :
    ∀ m, ∃ C : ℝ, ∀ x t, t ∈ Ico s T →
      |(c.ds B.family.metric)^[m] (c.curvatureSq B.family.metric) x t| ≤ C := by
  obtain ⟨A, hA, hbound⟩ := c.exists_iteratedDs_curvature_bounds_on_Ico_of_curvature_le
    B haT hTb hc hcurv s has
  have hsub : Ico s T ⊆ Ico a T := fun t ht => ⟨has.le.trans ht.1, ht.2⟩
  exact c.exists_iterated_ds_curvatureSq_bounds B.family.metric
    (hc.smooth.mono (prod_mono_right hsub))
    (fun x t ht => hc.immersed x t (hsub ht)) (fun m =>
      ⟨Real.sqrt (A m), fun x t ht => Real.sqrt_le_sqrt (hbound m x t ht)⟩)

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening.CurveMap

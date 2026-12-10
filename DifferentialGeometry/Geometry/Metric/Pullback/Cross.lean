module

public import DifferentialGeometry.Geometry.Metric.Pullback.Cross.Defs
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.InnerProductSpace.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [FiniteDimensional ℝ F] in
theorem diffeomorph_pullback_metric_existsCross
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) :
    ∃ g' : SmoothRiemannianMetric I M, g' = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ :=
  ⟨DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ, rfl⟩

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_eq_pullbackMetric
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] [T2Space M]
    (g : SmoothRiemannianMetric I P) (Φ : M ≃ₘ⟮I, I⟯ P) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ =
      Diffeomorph.pullbackMetric g Φ := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    Diffeomorph.pullbackMetric_inner]

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans
    {W : Type*} [NormedAddCommGroup W] [NormedSpace Real W]
    {L : Type*} [TopologicalSpace L] {K : ModelWithCorners Real W L}
    {P : Type*} [TopologicalSpace P] [ChartedSpace L P] [IsManifold K ∞ P]
    [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric K P)
    (Φ : M ≃ₘ⟮I, J⟯ N) (Ψ : N ≃ₘ⟮J, K⟯ P) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Ψ) Φ =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (Φ.trans Ψ) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  have hcomp : mfderiv I K (Φ.trans Ψ : M → P) x =
      (mfderiv J K (Ψ : N → P) (Φ x)).comp
        (mfderiv I J (Φ : M → N) x) :=
    mfderiv_comp x
      (Ψ.contMDiff.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [hcomp]
  rfl

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans_inner
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type*} [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] [T2Space X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, V) Y)
    (Φ : X ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ X) (ι : X ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ Y) (q : X)
    (w w' : TangentSpace 𝓘(ℝ, V) q) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h (Φ.trans ι)).inner q w w' =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h ι).inner (Φ q)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Φ q w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Φ q w') := by
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  have hd : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Φ.trans ι) q =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) ι (Φ q)).comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Φ q) := by
    rw [Diffeomorph.coe_trans]
    exact mfderiv_comp q (ι.contMDiff.mdifferentiableAt (by simp))
      (Φ.contMDiff.mdifferentiableAt (by simp))
  rw [hd]
  rfl

theorem Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff
    [T2Space M] [T2Space N]
    {g : SmoothRiemannianMetric J N} {h : SmoothRiemannianMetric I M}
    {Φ : M ≃ₘ⟮I, J⟯ N} :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ = h ↔
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ.symm = g := by
  constructor
  · intro hEq
    calc
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ.symm =
          DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) Φ.symm := by rw [hEq]
      _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g (Φ.symm.trans Φ) :=
        Diffeomorph.pullbackMetricCross_trans g Φ.symm Φ
      _ = g := by
        rw [Φ.symm_trans_self, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]
  · intro hEq
    calc
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ =
          DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Φ.symm) Φ := by rw [hEq]
      _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h (Φ.trans Φ.symm) :=
        Diffeomorph.pullbackMetricCross_trans h Φ Φ.symm
      _ = h := by
        rw [Φ.self_trans_symm, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_refl]

omit [FiniteDimensional ℝ F] in
theorem Geometry.Metric.Pullback.Diffeomorph.pullbackInnerCross_contMDiff
    [T2Space M]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x
        ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackInnerCross g Φ x : E →L[ℝ] E →L[ℝ] ℝ))) :=
  (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ).contMDiff

end DifferentialGeometry

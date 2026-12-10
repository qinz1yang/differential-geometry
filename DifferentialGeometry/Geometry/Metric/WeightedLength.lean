module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
public import DifferentialGeometry.Topology.Manifold.Diffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def weightedDensity
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ → M → ℝ)
    (γ : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt t * (f t (γ t) +
    (g t).inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)))

noncomputable def weightedLength
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ → M → ℝ)
    (γ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, weightedDensity g f γ t

section Pullback

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [T2Space M]

theorem weightedDensity_pullback
    {g : ℝ → SmoothRiemannianMetric I N} (Φ : M ≃ₘ⟮I, I⟯ N)
    (f : ℝ → N → ℝ) (γ : ℝ → M) (t : ℝ) :
    weightedDensity (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g s) Φ)
        (fun s x => f s (Φ x)) γ t =
      weightedDensity g f (Φ ∘ γ) t := by
  have hvel : mfderiv 𝓘(ℝ, ℝ) I (Φ ∘ γ) t (1 : ℝ) =
      mfderiv I I Φ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
    rw [Φ.mfderiv_comp (by decide)]
    rfl
  unfold weightedDensity
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, hvel]
  rfl

theorem weightedLength_pullback
    {g : ℝ → SmoothRiemannianMetric I N} (Φ : M ≃ₘ⟮I, I⟯ N)
    (f : ℝ → N → ℝ) (γ : ℝ → M) (a b : ℝ) :
    weightedLength (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g s) Φ)
        (fun s x => f s (Φ x)) γ a b =
      weightedLength g f (Φ ∘ γ) a b := by
  unfold weightedLength
  apply intervalIntegral.integral_congr
  intro t _
  exact weightedDensity_pullback Φ f γ t

end Pullback

section PullbackCross

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {N' : Type*} [TopologicalSpace N'] [ChartedSpace G N'] [IsManifold J ∞ N']
variable [T2Space M]

theorem weightedDensity_pullback_cross
    {g : ℝ → SmoothRiemannianMetric J N'} (Φ : M ≃ₘ⟮I, J⟯ N')
    (f : ℝ → N' → ℝ) (γ : ℝ → M) (t : ℝ) :
    weightedDensity (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ)
        (fun s x => f s (Φ x)) γ t =
      weightedDensity g f (Φ ∘ γ) t := by
  have hvel : mfderiv 𝓘(ℝ, ℝ) J (Φ ∘ γ) t (1 : ℝ) =
      mfderiv I J Φ (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
    rw [Φ.mfderiv_comp (by decide)]
    rfl
  unfold weightedDensity
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hvel]
  rfl

theorem weightedLength_pullback_cross
    {g : ℝ → SmoothRiemannianMetric J N'} (Φ : M ≃ₘ⟮I, J⟯ N')
    (f : ℝ → N' → ℝ) (γ : ℝ → M) (a b : ℝ) :
    weightedLength (fun s => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g s) Φ)
        (fun s x => f s (Φ x)) γ a b =
      weightedLength g f (Φ ∘ γ) a b := by
  unfold weightedLength
  apply intervalIntegral.integral_congr
  intro t _
  exact weightedDensity_pullback_cross Φ f γ t

end PullbackCross

section RestrictOpen

theorem weightedDensity_restrictOpen
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ → M → ℝ)
    (U : TopologicalSpace.Opens M) [T2Space U] (γ : ℝ → U) (t : ℝ) :
    weightedDensity (fun s => (g s).restrictOpen U)
        (fun s x => f s (x : M)) γ t =
      weightedDensity g f (fun s => (γ s : M)) t := by
  have hvel : mfderiv 𝓘(ℝ, ℝ) I (fun s => (γ s : M)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
    rw [DifferentialGeometry.mfderiv_subtypeVal_comp]
    rfl
  unfold weightedDensity
  rw [SmoothRiemannianMetric.restrictOpen_inner, hvel]

theorem weightedLength_restrictOpen
    (g : ℝ → SmoothRiemannianMetric I M) (f : ℝ → M → ℝ)
    (U : TopologicalSpace.Opens M) [T2Space U] (γ : ℝ → U) (a b : ℝ) :
    weightedLength (fun s => (g s).restrictOpen U)
        (fun s x => f s (x : M)) γ a b =
      weightedLength g f (fun s => (γ s : M)) a b := by
  unfold weightedLength
  apply intervalIntegral.integral_congr
  intro t _
  exact weightedDensity_restrictOpen g f U γ t

end RestrictOpen

end DifferentialGeometry.Geometry

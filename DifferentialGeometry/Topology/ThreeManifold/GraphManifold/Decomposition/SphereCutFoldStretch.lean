module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Analysis.Calculus.SmoothStretch
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def foldStep (t : ℝ) : ℝ := Real.smoothTransition (4 * t - 1)

def foldStretch (a s₀ μ t : ℝ) : ℝ := a * t + foldStep t * (s₀ + (μ - a) * t)

theorem foldStep_of_le {t : ℝ} (ht : t ≤ 1 / 4) : foldStep t = 0 := by
  change DifferentialGeometry.Analysis.smoothStep t = 0
  exact DifferentialGeometry.Analysis.smoothStep_of_le ht

theorem foldStep_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : foldStep t = 1 := by
  change DifferentialGeometry.Analysis.smoothStep t = 1
  exact DifferentialGeometry.Analysis.smoothStep_of_ge ht

theorem foldStep_nonneg (t : ℝ) : 0 ≤ foldStep t := by
  change 0 ≤ DifferentialGeometry.Analysis.smoothStep t
  exact DifferentialGeometry.Analysis.smoothStep_nonneg t

theorem monotone_foldStep : Monotone foldStep := by
  change Monotone DifferentialGeometry.Analysis.smoothStep
  exact DifferentialGeometry.Analysis.monotone_smoothStep

theorem contDiff_foldStep : ContDiff ℝ ∞ foldStep := by
  change ContDiff ℝ ∞ DifferentialGeometry.Analysis.smoothStep
  exact DifferentialGeometry.Analysis.contDiff_smoothStep

theorem foldStretch_of_le (a s₀ μ : ℝ) {t : ℝ} (ht : t ≤ 1 / 4) :
    foldStretch a s₀ μ t = a * t := by
  change DifferentialGeometry.Analysis.smoothStretch a s₀ μ t = a * t
  exact DifferentialGeometry.Analysis.smoothStretch_of_le a s₀ μ ht

theorem foldStretch_of_ge (a s₀ μ : ℝ) {t : ℝ} (ht : 1 / 2 ≤ t) :
    foldStretch a s₀ μ t = s₀ + μ * t := by
  change DifferentialGeometry.Analysis.smoothStretch a s₀ μ t = s₀ + μ * t
  exact DifferentialGeometry.Analysis.smoothStretch_of_ge a s₀ μ ht

theorem foldStretch_zero (a s₀ μ : ℝ) : foldStretch a s₀ μ 0 = 0 := by
  change DifferentialGeometry.Analysis.smoothStretch a s₀ μ 0 = 0
  exact DifferentialGeometry.Analysis.smoothStretch_zero a s₀ μ

theorem foldStretch_one (a s₀ μ : ℝ) : foldStretch a s₀ μ 1 = s₀ + μ := by
  change DifferentialGeometry.Analysis.smoothStretch a s₀ μ 1 = s₀ + μ
  exact DifferentialGeometry.Analysis.smoothStretch_one a s₀ μ

theorem contDiff_foldStretch (a s₀ μ : ℝ) : ContDiff ℝ ∞ (foldStretch a s₀ μ) := by
  change ContDiff ℝ ∞ (DifferentialGeometry.Analysis.smoothStretch a s₀ μ)
  exact DifferentialGeometry.Analysis.contDiff_smoothStretch a s₀ μ

theorem continuous_foldStretch (a s₀ μ : ℝ) : Continuous (foldStretch a s₀ μ) := by
  change Continuous (DifferentialGeometry.Analysis.smoothStretch a s₀ μ)
  exact DifferentialGeometry.Analysis.continuous_smoothStretch a s₀ μ

theorem hasDerivAt_foldStretch (a s₀ μ t : ℝ) :
    HasDerivAt (foldStretch a s₀ μ)
      (a + (deriv foldStep t * (s₀ + (μ - a) * t) + foldStep t * (μ - a))) t := by
  change HasDerivAt (DifferentialGeometry.Analysis.smoothStretch a s₀ μ)
    (a + (deriv (DifferentialGeometry.Analysis.smoothStep) t * (s₀ + (μ - a) * t) +
      DifferentialGeometry.Analysis.smoothStep t * (μ - a))) t
  exact DifferentialGeometry.Analysis.hasDerivAt_smoothStretch a s₀ μ t

theorem isLocalDiffeomorphAt_of_hasDerivAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {t d : ℝ}
    (hd : HasDerivAt f d t) (hd0 : d ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ f t := by
  simpa using DifferentialGeometry.Analysis.isLocalDiffeomorphAt_of_hasDerivAt hf hd hd0

variable {a s₀ μ : ℝ} (ha : 0 < a) (haμ : a ≤ μ) (hs₀ : 0 < s₀)
include ha haμ hs₀

theorem deriv_foldStretch_pos {t : ℝ} (ht : 0 ≤ t) : 0 < deriv (foldStretch a s₀ μ) t := by
  change 0 < deriv (DifferentialGeometry.Analysis.smoothStretch a s₀ μ) t
  exact DifferentialGeometry.Analysis.deriv_smoothStretch_pos (a := a) (s₀ := s₀) (μ := μ)
    ha haμ hs₀ ht

theorem strictMonoOn_foldStretch : StrictMonoOn (foldStretch a s₀ μ) (Ici 0) := by
  change StrictMonoOn (DifferentialGeometry.Analysis.smoothStretch a s₀ μ) (Ici 0)
  exact DifferentialGeometry.Analysis.strictMonoOn_smoothStretch (a := a) (s₀ := s₀) (μ := μ)
    ha haμ hs₀

theorem foldStretch_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ foldStretch a s₀ μ t := by
  change 0 ≤ DifferentialGeometry.Analysis.smoothStretch a s₀ μ t
  exact DifferentialGeometry.Analysis.smoothStretch_nonneg (a := a) (s₀ := s₀) (μ := μ)
    ha haμ hs₀ ht

theorem foldStretch_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) : foldStretch a s₀ μ t ≤ s₀ + μ := by
  change DifferentialGeometry.Analysis.smoothStretch a s₀ μ t ≤ s₀ + μ
  exact DifferentialGeometry.Analysis.smoothStretch_le (a := a) (s₀ := s₀) (μ := μ)
    ha haμ hs₀ ht0 ht

theorem foldStretch_injOn : InjOn (foldStretch a s₀ μ) (Ici 0) := by
  change InjOn (DifferentialGeometry.Analysis.smoothStretch a s₀ μ) (Ici 0)
  exact DifferentialGeometry.Analysis.smoothStretch_injOn (a := a) (s₀ := s₀) (μ := μ)
    ha haμ hs₀

omit ha haμ hs₀ in
theorem exists_foldStretch_eq {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ s₀ + μ) :
    ∃ t ∈ Icc (0 : ℝ) 1, foldStretch a s₀ μ t = h := by
  have hivt := intermediate_value_Icc (zero_le_one' ℝ)
    (DifferentialGeometry.Analysis.continuous_smoothStretch a s₀ μ).continuousOn
  rw [DifferentialGeometry.Analysis.smoothStretch_zero,
    DifferentialGeometry.Analysis.smoothStretch_one] at hivt
  obtain ⟨t, ht, hft⟩ := hivt ⟨h0, h1⟩
  exact ⟨t, ht, by
    change DifferentialGeometry.Analysis.smoothStretch a s₀ μ t = h
    exact hft⟩

theorem isLocalDiffeomorphAt_foldStretch {t : ℝ} (ht : 0 ≤ t) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (foldStretch a s₀ μ) t := by
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    (DifferentialGeometry.Analysis.smoothStretch a s₀ μ) t
  exact DifferentialGeometry.Analysis.isLocalDiffeomorphAt_smoothStretch (a := a) (s₀ := s₀) (μ := μ)
    ha haμ hs₀ ht

theorem isLocalDiffeomorphAt_signedFoldStretch {σ : ℝ} (hσ : σ ≠ 0) {r : ℝ} (hr : 1 ≤ r) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun r => σ * foldStretch a s₀ μ (r - 1)) r := by
  change IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
    (fun r => σ * DifferentialGeometry.Analysis.smoothStretch a s₀ μ (r - 1)) r
  exact DifferentialGeometry.Analysis.isLocalDiffeomorphAt_signedSmoothStretch (a := a) (s₀ := s₀)
    (μ := μ) ha haμ hs₀ hσ hr

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

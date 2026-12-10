module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Isometry
public import DifferentialGeometry.Geometry.Metric.Pullback.IsometryLimit
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.UniformSpace.Pi
import all Mathlib.Topology.VectorBundle.Constructions

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open Filter Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

local notation "MM2" => DifferentialGeometry.Topology.Morse.MorseModel 2

variable {N : Type*} [TopologicalSpace N] [ChartedSpace MM2 N] [IsManifold 𝓘(ℝ, MM2) ∞ N]
  [T2Space N] [CompactSpace N]

theorem exists_isometryInvariant_roundMetric_of_rescaled_limit
    (h : SmoothRiemannianMetric 𝓘(ℝ, MM2) N) {T : ℝ} (hT : 0 < T)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, MM2) N) (hg : g 0 = h)
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MM2))
      (𝓘(ℝ, MM2).prod 𝓘(ℝ, MM2 →L[ℝ] MM2 →L[ℝ] ℝ)) ∞
        (fun p : ℝ × N => (⟨p.2, (g p.1).inner p.2⟩ :
          Bundle.TotalSpace (MM2 →L[ℝ] MM2 →L[ℝ] ℝ)
            (fun x => TangentSpace 𝓘(ℝ, MM2) x →L[ℝ] TangentSpace 𝓘(ℝ, MM2) x →L[ℝ] ℝ)))
        (Set.Ico 0 T ×ˢ (Set.univ : Set N)))
    (hpde : ∀ t ∈ Set.Ico 0 T, ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, MM2) x),
      HasDerivWithinAt (fun s => (g s).inner x v w) (-2 * ricciTensor (g t) x v w)
        (Set.Ici 0) t)
    (τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k) (hτT : Tendsto τ atTop (𝓝[<] T))
    (lam : ℕ → ℝ) (hlim : SmoothRiemannianMetric 𝓘(ℝ, MM2) N)
    (hconv : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, MM2) x),
      Tendsto (fun k => lam k * (g (τ k)).inner x v w) atTop (𝓝 (hlim.inner x v w)))
    (hround : ∀ (y : N) (X Y : TangentSpace 𝓘(ℝ, MM2) y),
      metricRm04StandardAt hlim y X Y Y X =
        1 * (hlim.inner y X X * hlim.inner y Y Y - hlim.inner y X Y * hlim.inner y X Y)) :
    ∃ h₁ : SmoothRiemannianMetric 𝓘(ℝ, MM2) N,
      (∀ (y : N) (X Y : TangentSpace 𝓘(ℝ, MM2) y),
        metricRm04StandardAt h₁ y X Y Y X =
          1 * (h₁.inner y X X * h₁.inner y Y Y - h₁.inner y X Y * h₁.inner y X Y)) ∧
      ∀ φ : N ≃ₘ⟮𝓘(ℝ, MM2), 𝓘(ℝ, MM2)⟯ N,
        DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h φ = h → DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric h₁ φ = h₁ := by
  refine ⟨hlim, hround, fun φ hφ => ?_⟩
  have hflow := DifferentialGeometry.RicciFlow.ricci_flow_pullback_eq_of_initial_isometry
    g hT hjoint hpde φ (hg ▸ hφ)
  refine pullbackMetric_eq_of_tendsto_smul (fun k => g (τ k)) lam hconv φ ?_
  filter_upwards [hτT self_mem_nhdsWithin] with k hk
  exact hflow (τ k) ⟨hτ k, hk⟩

end DifferentialGeometry.Geometry

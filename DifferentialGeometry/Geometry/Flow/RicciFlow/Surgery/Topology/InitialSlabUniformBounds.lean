module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CompactCurvatureControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ShortTimeScalarGeometry

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_uniform_initial_curvature_bound (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ η K : ℝ, 0 < η ∧ ∀ (s : ℝ) (G : P.IncomingSlab 0 s), G.flow.metric 0 = g →
      ∀ t, 0 ≤ t → t < s → t ≤ η → ∀ x : P.Carrier,
        G.flow.scalar t x ≤ K ∧ G.riemannNorm t x ≤ K := by
  obtain ⟨η, K, hη, -, hK⟩ :=
    DifferentialGeometry.RicciFlow.exists_uniform_short_time_curvature_bound P g
  refine ⟨η, K, hη, ?_⟩
  intro s G hG t ht0 hts htη x
  have h := hK G hG t ⟨ht0, htη⟩ hts x
  exact ⟨h.2, h.1⟩


namespace IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

theorem canonicalOn_of_scalar_le {ε C1 C2 qcan τmin t₀ η : ℝ}
    (h : ∀ t, a < t → t₀ ≤ t → t < t₀ + η → t < s → ∀ y, G.flow.scalar t y ≤ qcan) :
    G.CanonicalOn ε C1 C2 qcan τmin t₀ η :=
  fun y t hat ht₀ htη hts hR _ => absurd hR (not_lt.mpr (h t hat ht₀ htη hts y))

theorem derivativeBoundOn_of_scalar_le {Ctime : ℝ≥0} {qcan t₀ η : ℝ}
    (h : ∀ t, a < t → t₀ ≤ t → t < t₀ + η → t < s → ∀ y, G.flow.scalar t y ≤ qcan) :
    G.DerivativeBoundOn Ctime qcan t₀ η :=
  fun y t hat ht₀ htη hts hR => absurd hR (not_lt.mpr (h t hat ht₀ htη hts y))

end IncomingSlab

theorem exists_uniform_initial_canonicalOn_derivativeBoundOn (P : OrientedThreeStage.{u})
    (g : P.Metric) :
    ∃ η K : ℝ, 0 < η ∧ ∀ qcan : ℝ, K ≤ qcan → ∀ (s : ℝ) (G : P.IncomingSlab 0 s),
      G.flow.metric 0 = g →
        (∀ ε C1 C2 τmin : ℝ, G.CanonicalOn ε C1 C2 qcan τmin 0 η) ∧
          ∀ Ctime : ℝ≥0, G.DerivativeBoundOn Ctime qcan 0 η := by
  obtain ⟨η, K, hη, hK⟩ := P.exists_uniform_initial_curvature_bound g
  have hle : ∀ qcan : ℝ, K ≤ qcan → ∀ (s : ℝ) (G : P.IncomingSlab 0 s),
      G.flow.metric 0 = g → ∀ t, (0 : ℝ) < t → (0 : ℝ) ≤ t → t < 0 + η → t < s →
        ∀ y, G.flow.scalar t y ≤ qcan :=
    fun qcan hq s G hG t _ ht₀ htη hts y =>
      (hK s G hG t ht₀ hts (by linarith) y).1.trans hq
  exact ⟨η, K, hη, fun qcan hq s G hG =>
    ⟨fun _ _ _ _ => G.canonicalOn_of_scalar_le (hle qcan hq s G hG),
      fun _ => G.derivativeBoundOn_of_scalar_le (hle qcan hq s G hG)⟩⟩



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

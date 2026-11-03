module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.FieldBandVerticalChartInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

theorem CuspEmbedding.exists_band_diffeomorph_torus {W : CompactCarrier.{0}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ} {X : Set W.Carrier}
    (e : CuspEmbedding W g K δ X) {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η)
    {a b a₀ b₀ : ℝ} (hab : a < b) (ha₀ : 0 ≤ a₀) (hb₀ : b₀ ≤ cuspDepth)
    (hvert : ∀ x : Topology.Torus, ∀ s ∈ Ioo a₀ b₀,
      0 < deriv (fun s : ℝ => η (e.toFun (x, halfSpaceOneLift s))) s)
    (hcross : ∀ x : Topology.Torus, ∃ s ∈ Ioo a₀ b₀, η (e.toFun (x, halfSpaceOneLift s)) = a)
    (hband : ∀ y, η y ∈ Icc a b →
      ∃ x : Topology.Torus, ∃ s ∈ Ioo a₀ b₀, e.toFun (x, halfSpaceOneLift s) = y) :
    haveI : Fact (a < b) := ⟨hab⟩
    ∃ cs : ChartedSpace (MorseHalfSpace 2) ↥(η ⁻¹' Icc a b),
      letI := cs
      IsManifold (morseModelWithCornersHalfSpace 2) ∞ ↥(η ⁻¹' Icc a b) ∧
      ContMDiff (morseModelWithCornersHalfSpace 2) W.model ∞
        (fun y : ↥(η ⁻¹' Icc a b) => (y : W.Carrier)) ∧
      (∀ y : ↥(η ⁻¹' Icc a b), (morseModelWithCornersHalfSpace 2).IsBoundaryPoint y ↔
        η (y : W.Carrier) = a ∨ η (y : W.Carrier) = b) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (morseModelWithCornersHalfSpace 2)
          (Topology.Torus × Icc a b) ↥(η ⁻¹' Icc a b) ∞,
        ∀ p, η (D p : W.Carrier) = (p.2 : ℝ) := by
  have hdimE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
      Module.finrank ℝ (MorseModel (2 + 1)) := by
    simp
  have hdimF : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  exact exists_band_diffeomorph_of_interior_vertical_chart
    (ContinuousLinearEquiv.ofFinrankEq hdimE) hdimF hη hab
    (isClosed_Icc.preimage hη.continuous).isCompact (Nat.le_add_left 1 K)
    (e.contMDiffOn_vertical ha₀ hb₀) (e.injOn_vertical ha₀ hb₀)
    (fun p hp => e.injective_mfderiv_vertical ha₀ hb₀ hp)
    (fun p hp => e.isInteriorPoint_vertical ha₀ hb₀ hp) hvert hcross
    (fun y hy => by
      obtain ⟨x, s, hs, rfl⟩ := hband y hy
      exact ⟨(x, s), ⟨mem_univ _, hs⟩, rfl⟩)

end DifferentialGeometry.Geometry.Collapse

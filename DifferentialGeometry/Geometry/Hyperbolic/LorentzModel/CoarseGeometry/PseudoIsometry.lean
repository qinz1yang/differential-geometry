/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hongzhou Lin
-/
module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Action
public import DifferentialGeometry.Topology.MetricSpace.CoarseGeometry.QuasiIsometricEmbedding

@[expose] public section

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal

namespace DifferentialGeometry.PseudoIsometry

open DifferentialGeometry.Hyperbolic
open DifferentialGeometry.Geometry.Hyperbolic.LorentzModel

variable {n : ℕ}

structure IsPseudoIsometry (K C : ℝ) (Φ : HUpper n → HUpper n) : Prop where
  hK : 1 ≤ K
  hC : 0 ≤ C
  upper : ∀ x y, dist (Φ x) (Φ y) ≤ K * dist x y + C
  lower : ∀ x y, K⁻¹ * dist x y - C ≤ dist (Φ x) (Φ y)

theorem isPseudoIsometry_id : IsPseudoIsometry (1 : ℝ) (0 : ℝ) (id : HUpper n → HUpper n) where
  hK := (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry
    (f := (id : HUpper n → HUpper n)) fun _ _ => rfl).hK
  hC := (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry
    (f := (id : HUpper n → HUpper n)) fun _ _ => rfl).hC
  upper := (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry
    (f := (id : HUpper n → HUpper n)) fun _ _ => rfl).upper
  lower := (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry
    (f := (id : HUpper n → HUpper n)) fun _ _ => rfl).lower

private theorem isPseudoIsometry_iff_quasi {K C : ℝ} {Φ : HUpper n → HUpper n} :
    IsPseudoIsometry K C Φ ↔ DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding K C Φ :=
  ⟨fun h => ⟨h.hK, h.hC, h.upper, h.lower⟩,
    fun h => ⟨h.hK, h.hC, h.upper, h.lower⟩⟩

theorem isPseudoIsometry_of_isometry {Φ : HUpper n → HUpper n}
    (h : ∀ x y, dist (Φ x) (Φ y) = dist x y) : IsPseudoIsometry (1 : ℝ) (0 : ℝ) Φ where
  hK := (isPseudoIsometry_iff_quasi.mpr
    (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry h)).hK
  hC := (isPseudoIsometry_iff_quasi.mpr
    (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry h)).hC
  upper := (isPseudoIsometry_iff_quasi.mpr
    (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry h)).upper
  lower := (isPseudoIsometry_iff_quasi.mpr
    (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry h)).lower

theorem isPseudoIsometry_po_smul (hn : 1 ≤ n) (g : PO n 1) :
    IsPseudoIsometry (1 : ℝ) (0 : ℝ) (fun x => (poMulAction hn).smul g x) :=
  isPseudoIsometry_iff_quasi.mpr
    (DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding.of_isometry
      fun x y => po_dist_smul hn g x y)

private theorem isPseudoIsometry_comp_quasi {K₁ C₁ K₂ C₂ : ℝ}
    {Φ₁ Φ₂ : HUpper n → HUpper n}
    (h₁ : IsPseudoIsometry K₁ C₁ Φ₁) (h₂ : IsPseudoIsometry K₂ C₂ Φ₂) :
    DifferentialGeometry.Topology.CoarseGeometry.MetricSpace.IsQuasiIsometricEmbedding (K₁ * K₂)
      (K₁ * C₂ + C₁) (Φ₁ ∘ Φ₂) :=
  (isPseudoIsometry_iff_quasi.mp h₁).comp (isPseudoIsometry_iff_quasi.mp h₂)

theorem IsPseudoIsometry.comp {K₁ C₁ K₂ C₂ : ℝ} {Φ₁ Φ₂ : HUpper n → HUpper n}
    (h₁ : IsPseudoIsometry K₁ C₁ Φ₁) (h₂ : IsPseudoIsometry K₂ C₂ Φ₂) :
    IsPseudoIsometry (K₁ * K₂) (K₁ * C₂ + C₁) (Φ₁ ∘ Φ₂) where
  hK := (isPseudoIsometry_comp_quasi h₁ h₂).hK
  hC := (isPseudoIsometry_comp_quasi h₁ h₂).hC
  upper := (isPseudoIsometry_comp_quasi h₁ h₂).upper
  lower := (isPseudoIsometry_comp_quasi h₁ h₂).lower

def IsFEquivariant {Γ Λ : Subgroup (PO n 1)} (f : Γ ≃* Λ) (hn : 1 ≤ n)
    (Φ : HUpper n → HUpper n) : Prop :=
  ∀ (γ : Γ) (x : HUpper n), Φ ((poMulAction hn).smul (γ : PO n 1) x)
    = (poMulAction hn).smul (f γ : PO n 1) (Φ x)

end DifferentialGeometry.PseudoIsometry

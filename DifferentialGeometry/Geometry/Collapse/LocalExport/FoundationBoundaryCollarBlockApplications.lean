module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.FoundationBoundaryCollarBlock

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem original_core (P : BoundaryCollarWithProductOrSeparation W g K A w₀ ε) (i : Fin P.cusp.count) :
    (∀ x, 9 / 10 ≤ P.cutoff i x → (P.block i x).1 ≤ 40 * (P.block i x).2 →
      20 < P.height i x ∧ P.height i x ≤ 40) ∧
    ∀ p : CuspHalfSpace, 2 < p.2.val 0 → p.2.val 0 < 98 →
      P.height i ((P.cusp.collar i).toFun p) ∈ Icc (30 : ℝ) 40 →
      9 / 10 ≤ P.cutoff i ((P.cusp.collar i).toFun p) ∧
        (P.block i ((P.cusp.collar i).toFun p)).1 ≤
          40 * (P.block i ((P.cusp.collar i).toFun p)).2 := by
  obtain ⟨-, hblk, -, -, hsupp, hplat, -⟩ := collar_block P i
  refine ⟨fun x h9 h40 => ?_, fun p h2 h98 hη => ?_⟩
  · obtain ⟨h1, h2⟩ := hblk x
    have hpos : 0 < P.cutoff i x := by linarith
    have hne : P.block i x ≠ 0 := by
      intro h0
      rw [h0] at h2
      change (0 : ℝ) = P.cutoff i x at h2
      linarith
    refine ⟨(hsupp x hne).1, ?_⟩
    rw [h1, h2] at h40
    exact le_of_mul_le_mul_right h40 hpos
  · have hone := hplat p h2 h98 ⟨hη.1, hη.2.trans (by norm_num)⟩
    obtain ⟨h1, h2'⟩ := hblk ((P.cusp.collar i).toFun p)
    refine ⟨by rw [hone]; norm_num, ?_⟩
    rw [h1, h2', hone]
    linarith [hη.2]

end DifferentialGeometry.Geometry.Collapse

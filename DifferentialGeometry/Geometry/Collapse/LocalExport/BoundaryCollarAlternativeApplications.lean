module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankStrata
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

namespace BoundaryCollarWithProductOrSeparation

variable {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem nonempty_of_hypotheses (h : boundaryCollapseHypotheses W g K A w₀) (hK : 2 ≤ K)
    (hw : w₀ ≤ 1 / 6408) (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    Nonempty (BoundaryCollarWithProductOrSeparation W g K A w₀ ε) :=
  nonempty_of_premises (BoundaryCollapsePremises.ofHypotheses h) hK hw hε hε1

theorem one_le_scaledSplittingRank (P : BoundaryCollarWithProductOrSeparation W g K A w₀ ε)
    (i : Fin P.cusp.count) (ρ : W.Carrier → ℝ) (hρ : ∀ x, 0 < ρ x) (βs : ℕ → ℝ) {γ L : ℝ}
    (hβ : 0 < βs 1) (hβγ : βs 1 < γ) (hγ1 : γ < 1) (hL : 0 ≤ L)
    (hδβ : w₀ ≤ βs 1 ^ 2 / 1000) (hεβ : ε ≤ βs 1 ^ 2 / 1000)
    (hsmall : ∀ p ∈ cuspDomain, p.2.val 0 ≤ 98 →
      ρ ((P.cusp.collar i).toFun p) ≤ βs 1 ^ 3 / (2000 * (1 + L)))
    {q₀ : CuspHalfSpace} (hz2 : 2 ≤ q₀.2.val 0) (hz98 : q₀.2.val 0 ≤ 98)
    (h5 : 5 ≤ P.height i ((P.cusp.collar i).toFun q₀))
    (h95 : P.height i ((P.cusp.collar i).toFun q₀) ≤ 95) :
    1 ≤ @scaledSplittingRank.{u, 0} W.Carrier (inducedMetricSpace g) ρ hρ βs
      ((P.cusp.collar i).toFun q₀) := by
  have hq₀ : q₀ ∈ cuspDomain := cusp_mem_cuspDomain_of_le (by norm_num [cuspDepth]) hz98
  exact @DifferentialGeometry.Geometry.Metric.Approximation.le_splittingRank.{u, 0} W.Carrier
    ((inducedMetricSpace g).rescale (ρ ((P.cusp.collar i).toFun q₀))⁻¹ (inv_pos.mpr (hρ _)))
    ((P.cusp.collar i).toFun q₀) βs 3 1 (by norm_num)
    (P.adapted i (βs 1) γ L (ρ ((P.cusp.collar i).toFun q₀)) q₀ (hρ _) hβ hβγ hγ1 hL hδβ hεβ
      (hsmall q₀ hq₀ hz98) hz2 hz98 h5 h95).1

end BoundaryCollarWithProductOrSeparation

end DifferentialGeometry.Geometry.Collapse

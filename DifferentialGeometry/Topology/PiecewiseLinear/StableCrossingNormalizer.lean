/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.ThreeManifold.PL.StableCrossing

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_pl_homeomorph_two_graphs_to_coordinate_planes_of_lipschitz {a b : ℝ × ℝ → ℝ}
    {La Lb η : ℝ} (ha : IsPiecewiseAffineOn a univ)
    (hb : IsPiecewiseAffineOn b univ) (hη : 0 < η) (hLa : 0 ≤ La) (hLb : 0 ≤ Lb)
    (hmargin : La * Lb ≤ 1 - η)
    (hA : ∀ v v' t : ℝ, |a (v, t) - a (v', t)| ≤ La * |v - v'|)
    (hB : ∀ u u' t : ℝ, |b (u, t) - b (u', t)| ≤ Lb * |u - u'|) :
    ∃ H : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ), IsPLHomeomorphOn H univ univ ∧
      (∀ p, (H p).2.2 = p.2.2) ∧
      H '' Set.range (fun q : ℝ × ℝ => (a q, q.1, q.2)) = {p | p.1 = 0} ∧
      H '' Set.range (fun q : ℝ × ℝ => (q.1, b q, q.2)) = {p | p.2.1 = 0} :=
  exists_isPLHomeomorphOn_two_graphs_to_coordinate_planes_of_lipschitz
    ha hb hη hLa hLb hmargin hA hB
end DifferentialGeometry.Topology.PiecewiseLinear

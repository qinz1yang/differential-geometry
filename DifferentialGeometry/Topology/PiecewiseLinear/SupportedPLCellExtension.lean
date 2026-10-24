/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow
-/
import DifferentialGeometry.Topology.PiecewiseLinear.ControlledInwardPush
import DifferentialGeometry.Topology.PiecewiseLinear.SupportedHomeomorphism

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_supported_isPL_homeomorph_extension {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {W K : Set M} {F G : M → M}
    (hK : IsClosed K) (hKW : K ⊆ interior W)
    (hF : IsPLOn n n F W) (hG : IsPLOn n n G W)
    (hFW : MapsTo F W W) (hGW : MapsTo G W W)
    (hGF : LeftInvOn G F W) (hFG : LeftInvOn F G W)
    (hfix : EqOn F id (W \ K)) :
    ∃ φ : M ≃ₜ M, IsPL n n φ ∧ IsPL n n φ.symm ∧
      EqOn φ F W ∧ EqOn φ.symm G W ∧ EqOn φ id Kᶜ :=
  exists_isPL_homeomorph_eqOn_of_eqOn_compl hK hKW hF hG hFW hGW hGF hFG hfix

end DifferentialGeometry.Topology.PiecewiseLinear

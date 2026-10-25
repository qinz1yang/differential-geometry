import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedronLocalConnectedness
import DifferentialGeometry.Topology.PiecewiseLinear.CollarSide

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_sign_of_continuous_injective_of_zero_set_inter_eq
    {C J O : Set (EuclideanSpace ℝ (Fin 2))}
    {ρ : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hC : IsPolyhedron C)
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C)
    (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ J) (hCa : C ∈ 𝓝 a)
    (hO : IsOpen O) (haO : a ∈ O)
    {G : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ}
    (hG : ContinuousOn G O) (hGinj : InjOn G O)
    (hzero : ∀ x ∈ C ∩ O, ((G x).2 = 0 ↔ x ∈ J)) :
    ∃ P σ, σ ≠ 0 ∧ IsOpen P ∧ a ∈ P ∧ P ⊆ C ∩ O ∧
      ∀ x ∈ P, (0 < σ * (G x).2 ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)) :=
  exists_collar_half_sign hC hρ hρ0 ha hCa hO haO hG hGinj hzero

end DifferentialGeometry.Topology.PiecewiseLinear

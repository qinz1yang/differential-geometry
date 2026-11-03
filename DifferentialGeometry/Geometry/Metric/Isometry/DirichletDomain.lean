module

public import DifferentialGeometry.Geometry.Metric.Isometry.ProperAction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Geometry.Metric

variable {G X : Type*} [Group G] [MetricSpace X] [ProperSpace X]
  [MulAction G X] [IsIsometricSMul G X] [ProperlyDiscontinuousSMul G X]

theorem exists_inv_smul_mem_dirichletDomain (x0 x : X) :
    ∃ γ : G, γ⁻¹ • x ∈
      {y : X | ∀ δ : G, dist y x0 ≤ dist y (δ • x0)} := by
  let A : Set G := {γ | dist (γ • x0) x0 ≤ 2 * dist x x0}
  have hAfin : A.Finite := by
    simpa only [A] using finite_setOf_dist_smul_le (G := G) (X := X) x0 (2 * dist x x0)
  have h1 : (1 : G) ∈ A := by
    simp [A]
  have hAne : A.Nonempty := ⟨1, h1⟩
  obtain ⟨γ0, hγ0A, hmin⟩ := hAfin.toFinset.exists_min_image
    (fun γ : G => dist x (γ • x0)) (by simpa using hAne)
  have hle : dist x (γ0 • x0) ≤ dist x x0 := by
    simpa using hmin 1 (by simpa using h1)
  have hminall : ∀ γ : G, dist x (γ0 • x0) ≤ dist x (γ • x0) := by
    intro γ
    by_cases hγ : γ ∈ A
    · exact hmin γ (by simpa using hγ)
    · have hgtA : 2 * dist x x0 < dist (γ • x0) x0 := lt_of_not_ge hγ
      have htri := dist_triangle (γ • x0) x x0
      rw [dist_comm (γ • x0) x] at htri
      have hgt : dist x x0 < dist x (γ • x0) := by
        nlinarith [htri, hgtA]
      exact hle.trans hgt.le
  refine ⟨γ0, fun δ => ?_⟩
  have e1 : dist (γ0⁻¹ • x) x0 = dist x (γ0 • x0) := by
    simpa [smul_smul] using (dist_smul γ0 (γ0⁻¹ • x) x0).symm
  have e2 : dist (γ0⁻¹ • x) (δ • x0) = dist x ((γ0 * δ) • x0) := by
    simpa [smul_smul, mul_assoc] using
      (dist_smul γ0 (γ0⁻¹ • x) (δ • x0)).symm
  rw [e1, e2]
  exact hminall (γ0 * δ)

end DifferentialGeometry.Geometry.Metric

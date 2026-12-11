module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeFoldTriangle

public section

noncomputable section

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeShape



theorem θ₂_pos_of_mul_eq_pi (σ : ConeShape) {q : ℕ} (hqθ : σ.θ₂ * q = Real.pi) : 0 < σ.θ₂ := by
  rcases σ.θ₂_nonneg.lt_or_eq with h | h
  · exact h
  · rw [← h, zero_mul] at hqθ
    exact absurd hqθ Real.pi_pos.ne



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ConeShape

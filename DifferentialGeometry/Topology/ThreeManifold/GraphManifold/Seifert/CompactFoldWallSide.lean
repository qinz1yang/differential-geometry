module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSpec

public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape



theorem abs_wallSide_one_sub_le (σ : CompactShape) (z w : ℂ) :
    |σ.wallSide 1 z - σ.wallSide 1 w| ≤ ‖z - w‖ := by
  change |(exp ((σ.θ₃ : ℂ) * I) * conj z).im - (exp ((σ.θ₃ : ℂ) * I) * conj w).im| ≤ _
  rw [← sub_im, ← mul_sub, ← map_sub]
  refine (abs_im_le_norm _).trans ?_
  rw [norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactShape

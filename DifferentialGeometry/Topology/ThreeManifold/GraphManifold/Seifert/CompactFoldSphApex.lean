module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CompactFoldSphGerms

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

namespace CompactShape

theorem sphApexOne_refl_one {σ : CompactShape} (hs : σ.curv = .spherical) (z : ℂ) :
    σ.sphApexOne (σ.refl 1 z) = conj (σ.sphApexOne z) := by
  simp only [sphApexOne, rotOne_refl_one_sph hs, map_add, map_div₀, map_pow, map_ofNat]

end CompactShape

end DifferentialGeometry.Topology.ThreeManifold.Seifert

import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereCutRelSep
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereCutRelPlugApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereCutRelAdapterSep

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_of_sphereCut_separating (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier] {S : SphereSeam W} {n : ℕ} {E : BoundaryTori W n}
    (X : SphereCutCapped W S E) (DQ : X.Q.Components) (h2 : DQ.count = 2)
    (R : ∀ i, RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨F, hFs, hFt, hF⟩ := X.exists_capComplementFold
  obtain ⟨P, v, hPR, -, -, hv, hvI, hplug⟩ := exists_fibrePlugPiece.{u}
  obtain ⟨Ψ, K, φ, L, η, Γ, c, s₀, μ, hs₀, hμ, Θ, ε, r, hK, hKI, hΨK, h3, hφI, hφo, hφd, hLk,
    hLc, hLR, hη, hηb, hηr, hΓs, hΓ, hLb, hsμ, hc, hshell, hball, hr, hΘ, hmatch⟩ :=
    exists_separatingPlacement W X DQ h2 R v hv hvI
  obtain ⟨Pc, e, ν, lift, hν, -, -, hls, hl, hPb, hPi, hPr, hcap⟩ :=
    hplug X F hFs hF Ψ φ h3 hφI hφd c s₀ μ hs₀ hμ hsμ hc hshell hball Θ ε r hr hΘ hmatch
      zero_lt_one
  exact exists_rawGraphPresentation_of_separatingPlacement W X DQ h2 F hFs hFt hF Ψ K hK hKI hΨK
    φ h3 hφI hφo L hLk hLc hLR η hη hηb hηr Γ hΓs hΓ hLb P hPR Pc e ν hν lift hls hl hPb hPi
    hPr hcap

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold

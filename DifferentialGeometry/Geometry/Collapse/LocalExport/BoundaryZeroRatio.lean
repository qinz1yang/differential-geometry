module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceAugmented
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEnhancedPlaneSpec
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupply
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageOneCutoff
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

def zeroRatio (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz θ W g δn n B oM) (k : S.ZeroIdx)
    (z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) : ℝ :=
  ((z (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 / (z (Sum.inl (S.zeroTag k))).snd - 2 / 5

theorem contDiffOn_zeroRatio
    (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz θ W g δn n B oM) (k : S.ZeroIdx) :
    ContDiffOn ℝ ∞ (zeroRatio S k)
      {z | (z (Sum.inl (S.zeroTag k))).snd ≠ 0} := by
  have hu : ContDiff ℝ ∞ fun z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
      ((z (Sum.inl (S.zeroTag k))).fst : ℝ²) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.comp
      (blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
        (Sum.inl (S.zeroTag k))).contDiff
  have hv : ContDiff ℝ ∞ fun z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) =>
      (z (Sum.inl (S.zeroTag k))).snd :=
    (blockMarkerCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²)
      (Sum.inl (S.zeroTag k))).contDiff
  exact (hu.contDiffOn.div hv.contDiffOn fun z hz => hz).sub contDiffOn_const

end DifferentialGeometry.Geometry.Collapse

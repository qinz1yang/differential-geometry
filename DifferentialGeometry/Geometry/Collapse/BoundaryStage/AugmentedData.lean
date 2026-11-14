module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.References

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

structure AugmentedData
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F) : Type where
  separated : BoundarySeparatedCollar P M F
  circleRow : W.pieceInterior ⊤ → Fin P.cusp.count → ℝ² →L[ℝ] ℝ
  edgeRow : W.pieceInterior ⊤ → Fin P.cusp.count → ℝ →L[ℝ] ℝ
  slimRow : W.pieceInterior ⊤ → Fin P.cusp.count → ℝ →L[ℝ] ℝ
  circle : References P M Bscale F Φ 0 ℝ² (circleEta M Bscale F) circleRow
  edge : References P M Bscale F Φ 1 ℝ (edgeEta M Bscale F) edgeRow
  slim : References P M Bscale F Φ 2 ℝ (slimEta M Bscale F) slimRow

structure AugmentedPlaneModel
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (Φ : Slots P M F) (Γ Sg eg : Fin 3 → ℝ)
    extends AugmentedData P M Bscale F Φ where
  circle_spec : BoundaryEnhancedPlaneSpecWithComparableRadii circle (Γ 0) (Sg 0) (eg 0)
  edge_spec : BoundaryEnhancedPlaneSpecWithComparableRadii edge (Γ 1) (Sg 1) (eg 1)
  slim_spec : BoundaryEnhancedPlaneSpecWithComparableRadii slim (Γ 2) (Sg 2) (eg 2)

namespace AugmentedData

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

def EnhancedPlaneSpecWithComparableRadii (D : AugmentedData P M Bscale F Φ)
    (Γ Sg eg : Fin 3 → ℝ) : Fin 3 → Prop :=
  Fin.cases (BoundaryEnhancedPlaneSpecWithComparableRadii D.circle (Γ 0) (Sg 0) (eg 0))
    (Fin.cases (BoundaryEnhancedPlaneSpecWithComparableRadii D.edge (Γ 1) (Sg 1) (eg 1))
      (Fin.cases (BoundaryEnhancedPlaneSpecWithComparableRadii D.slim (Γ 2) (Sg 2) (eg 2))
        (fun i => Fin.elim0 i)))

end AugmentedData

namespace AugmentedData

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} (D : AugmentedData P M Bscale F Φ)

def stagePlane : Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
    (Fin P.cusp.count) → Submodule ℝ (BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) :=
  ![D.circle.planes.plane, D.edge.planes.plane, D.slim.planes.plane]

def stageSel :
    Fin 3 → BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count) → W.pieceInterior ⊤ :=
  ![D.circle.planes.rsel (Classical.arbitrary _), D.edge.planes.rsel (Classical.arbitrary _),
    D.slim.planes.rsel (Classical.arbitrary _)]

def stageRadius (st : Fin 3) (sg : ℝ)
    (x : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
      (Fin P.cusp.count)) : ℝ :=
  sg * Bscale.rho (D.stageSel st x)

end AugmentedData

namespace AugmentedPlaneModel

variable {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g} {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F} {Γ Sg eg : Fin 3 → ℝ}

theorem spec (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (st : Fin 3) :
    DP.toAugmentedData.EnhancedPlaneSpecWithComparableRadii Γ Sg eg st := by
  exact Fin.cases DP.circle_spec
    (Fin.cases DP.edge_spec (Fin.cases DP.slim_spec (fun i => Fin.elim0 i))) st

theorem preimage_comparable (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (st : Fin 3) :
    ∀ x ∈ Φ.stageCloudEnlarged st, ∀ q₁ q₂ : W.pieceInterior ⊤,
      Φ.stageProj st (Φ.stageMap q₁.val) = x →
      Φ.stageProj st (Φ.stageMap q₂.val) = x →
        Bscale.rho q₁ ≤ 5 / 3 * Bscale.rho q₂ := by
  exact Fin.cases DP.circle_spec.preimage_comparable
    (Fin.cases DP.edge_spec.preimage_comparable
      (Fin.cases DP.slim_spec.preimage_comparable (fun i => Fin.elim0 i))) st

theorem cloud_subset (DP : AugmentedPlaneModel P M Bscale F Φ Γ Sg eg) (st : Fin 3) :
    Φ.stageCore st ⊆ Φ.stageEnlargement st := by
  exact Fin.cases DP.circle_spec.cloud_subset
    (Fin.cases DP.edge_spec.cloud_subset
      (Fin.cases DP.slim_spec.cloud_subset (fun i => Fin.elim0 i))) st

end AugmentedPlaneModel

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroRank
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamily

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Calculus

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Tolerance

def cuspTolerance (β₁ βd εN : ℝ) : ℝ :=
  min (1 / 1000) (min (β₁ ^ 2 / 1000) (min (βd ^ 2 / 1000) εN))

theorem cuspTolerance_pos {β₁ βd εN : ℝ} (h1 : 0 < β₁) (hd : 0 < βd) (hN : 0 < εN) :
    0 < cuspTolerance β₁ βd εN :=
  lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) hN))

theorem cuspTolerance_le_thousandth (β₁ βd εN : ℝ) :
    cuspTolerance β₁ βd εN ≤ 1 / 1000 :=
  min_le_left _ _

theorem cuspTolerance_le_beta (β₁ βd εN : ℝ) :
    cuspTolerance β₁ βd εN ≤ β₁ ^ 2 / 1000 :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem cuspTolerance_le_request (β₁ βd εN : ℝ) :
    cuspTolerance β₁ βd εN ≤ βd ^ 2 / 1000 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem cuspTolerance_le_norm (β₁ βd εN : ℝ) :
    cuspTolerance β₁ βd εN ≤ εN :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

end Tolerance

section Carrier

variable {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {A : ℝ → ℝ} {w₀ : ℝ}

theorem exists_boundaryCollarWithProductOrSeparation_cusp_eq_of_cuspTolerance (B : NearlyCuspidalBoundary W g K w₀)
    (hv : boundaryVolumeCollapsed W g w₀) (hd : curvatureDerivativesControlled g K A w₀)
    (hK : 2 ≤ K) (hw : w₀ ≤ 1 / 6408) {β₁ βd εN : ℝ} (h1 : 0 < β₁) (hβd : 0 < βd)
    (hN : 0 < εN) :
    ∃ P : BoundaryCollarWithProductOrSeparation W g K A w₀ (cuspTolerance β₁ βd εN), P.cusp = B :=
  exists_adaptedBoundaryCollar_of_nearlyCuspidalBoundary B hv hd hK hw (cuspTolerance_pos h1 hβd hN)
    (cuspTolerance_le_thousandth β₁ βd εN)

end Carrier

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

end DifferentialGeometry.Geometry.Collapse

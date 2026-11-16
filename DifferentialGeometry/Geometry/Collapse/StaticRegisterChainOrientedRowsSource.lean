module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsE
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyOrientation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

structure ClosedChainOrientedRowsSource (K : ℕ) {T : ClosedStaticThresholds (earlyDataShared K)}
    (R : ClosedStaticRegister (earlyDataShared K) T) {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} (M : Boundary.ClosedModel W g) (δ εr Λz : ℝ) where
  F : ClosedFamilyInstanceOriented K R M δ εr Λz
  chain : StageChainWithAdjustmentBound F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections K
    (fun j => (earlyDataShared K).Ξ j (R.stage.Γ j)) R.stage.Γ R.stage.Sig R.stage.e R.stage.c
    (stageCwAt R.stage) (registerCadj K)

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

def toE (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    ClosedChainERowsSource K R M δ εr Λz where
  F := S.F.toDensityInstance
  chain := S.chain

def familyZ (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    LocalChartFamilyWithZeroSublevelTypes M.X M.gX M.hmetric S.F.ρ S.F.ρ_pos R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz M.orientation :=
  S.F.family

theorem toE_family_eq (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.toE.F.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSections = S.familyZ.toLocalChartFamilyWithZeroCurvatureAndEdgeSections :=
  rfl

theorem adj_eq (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.toE.toRowsSource.adj = S.chain.toChain.E :=
  rfl

theorem scale_eq (S : ClosedChainOrientedRowsSource K R M δ εr Λz) :
    S.toE.toRowsSource.scale = S.chain.toChain.scale :=
  rfl

end ClosedChainOrientedRowsSource

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterChainRowsE
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry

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

section StaticRegisterChainParameterBounds

open Set Function Metric Filter
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

theorem earlyDataShared_P_eq_max (K : ℕ) :
    (earlyDataShared K).P = max 1 (max cgpProfileBound (max sgpProfileBound zeroProfileBound)) :=
  rfl

namespace ClosedStage

variable {K : ℕ} (st : ClosedStage (earlyDataShared K))

theorem parameter_bounds (j : Fin 3) :
    (earlyDataShared K).Ξ j (st.Γ j) < 1 / 10 ∧
      (earlyDataShared K).Ξ j (st.Γ j) < (earlyDataShared K).α (st.c j) ∧
      (earlyDataShared K).Ξ j (st.Γ j) < 1 / (1000 * (gafGraphOmega + 1)) ∧
      st.Sig j < 1 / 2 ∧ st.Sig j < (earlyDataShared K).Ξ j (st.Γ j) / 10000 ∧
      st.Sig j < st.Γ j / 200 ∧ st.Sig j < st.Γ j ^ 3 / (100 * gafGraphConst j) ∧
      st.e j < 1 / 100 ∧ st.e j < st.Γ j * st.Sig j / 100 ∧ st.e j < st.Sig j / 1000 ∧
      st.e j < 1 / (200 * gafGraphOmega) ∧ 0 < st.Γ j ∧ st.Γ j ≤ st.c j / 16 := by
  have hΞ := st.Ξ_lt j
  have hS := st.Sig_lt j
  have he := st.e_lt j
  simp only [closedAccuracyBound, closedSigmaBound, closedErrorBound,
    earlyDataShared_Ω, lt_min_iff] at hΞ hS he
  exact ⟨hΞ.1, hΞ.2.1, hΞ.2.2, hS.1, hS.2.1, hS.2.2.1, hS.2.2.2, he.1, he.2.1, he.2.2.1, he.2.2.2,
    st.Γ_pos j, st.Γ_le j⟩

theorem c₃_bounds :
    st.c 2 < 1 / 100000 ∧ st.c 2 < 1 / (10 ^ 5 * ((earlyDataShared K).P + 1)) := by
  obtain ⟨-, h2, h3⟩ := registerCadj_le K
  have hc : st.c 2 < registerCadj K := st.c₃_lt
  exact ⟨hc.trans_le h2, hc.trans_le h3⟩

end ClosedStage

namespace ClosedChainOrientedRowsSource

variable {K : ℕ} {T : ClosedStaticThresholds (earlyDataShared K)}
  {R : ClosedStaticRegister (earlyDataShared K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}

theorem stage_error_bounds (S : ClosedChainOrientedRowsSource K R M δ εr Λz) (j : Fin 3) :
    8 * R.stage.e j * (1 + gafGraphOmega) ≤ 1 ∧
      2 * R.stage.e j < 1 / (48 * gafGraphOmega) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, he, -, -⟩ := R.stage.parameter_bounds j
  have hΩ : 1 ≤ gafGraphOmega := one_le_gafGraphOmega
  have hep := R.stage.e_pos j
  rw [lt_div_iff₀ (by positivity)] at he
  exact ⟨by nlinarith, (S.chain.rough.os j).2.2⟩

end ClosedChainOrientedRowsSource

end StaticRegisterChainParameterBounds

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

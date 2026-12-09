module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyParameterRefinement
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRealization
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterBranchOuts
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRowOuts
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidityCore
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem choose₂_spec {P : ℝ → ℝ → Prop} (h : ∃ a b, P a b) :
    P (Classical.choose h) (Classical.choose (Classical.choose_spec h)) :=
  Classical.choose_spec (Classical.choose_spec h)

theorem lt_of_lt_posOr_dite {c : Prop} [Decidable c] {f : c → ℝ} {x : ℝ} (hc : c)
    (hf : 0 < f hc) (h : x < posOr (dite c f fun _ => 1)) : x < f hc := by
  rwa [dite_eq_left hc, posOr_eq hf] at h

theorem le_of_dite_le {c : Prop} [Decidable c] {f : c → ℝ} {x : ℝ} (hc : c)
    (h : (dite c f fun _ => 1) ≤ x) : f hc ≤ x := by
  rwa [dite_eq_left hc] at h

theorem inv_le_of_dite_le {c : Prop} [Decidable c] {f : c → ℝ} {x : ℝ} (hc : c)
    (h : (dite c f fun _ => 1)⁻¹ ≤ x) : (f hc)⁻¹ ≤ x := by
  rwa [dite_eq_left hc] at h

def circleRawAlignmentBetaTwoScale (E ν : ℝ) : ℝ :=
  if h : 0 < E ∧ 0 < ν ∧ ν < 1 then Classical.choose (circle_row_out h.1 h.2.1 h.2.2) else 1

def circleRawAlignmentBetaTwoThreshold (E ν : ℝ) : ℝ :=
  if h : 0 < E ∧ 0 < ν ∧ ν < 1 then
    Classical.choose (Classical.choose_spec (circle_row_out h.1 h.2.1 h.2.2)).2.2
  else 1

def circleRawAlignmentBetaOneThreshold (E ν Δ : ℝ) : ℝ :=
  if h : 0 < E ∧ 0 < ν ∧ ν < 1 ∧ 1 ≤ Δ then
    Classical.choose ((Classical.choose_spec (Classical.choose_spec
      (circle_row_out h.1 h.2.1 h.2.2.1)).2.2).2 Δ h.2.2.2)
  else 1

def edgeRawSignAlignmentLmaxLowerBound (Δ β₂ E : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < E then
    Classical.choose (row_out h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 1

def edgeRawSignAlignmentThreshold (Δ β₂ E : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < E then
    Classical.choose (Classical.choose_spec (row_out h.1 h.2.1 h.2.2.1 h.2.2.2))
  else 1

def edgeComparisonConstant (Δ β₂ θ : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < θ ∧ θ < 1 then
    Classical.choose (exists_edge_coordinate_comparison_parameters h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 1

def edgeCoordinateComparisonThreshold (Δ β₂ θ : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < θ ∧ θ < 1 then
    Classical.choose (Classical.choose_spec
      (exists_edge_coordinate_comparison_parameters h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2))
  else 1

def slimRawAlignmentLmaxLowerBound (Δ β₂ E : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < E then
    Classical.choose (slim_raw_alignment_row_out h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 1

def slimRawAlignmentThreshold (Δ β₂ E : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < E then
    Classical.choose (Classical.choose_spec (slim_raw_alignment_row_out h.1 h.2.1 h.2.2.1 h.2.2.2))
  else 1

def zeroDerivativeComparisonConstant (Δ β₂ θ E : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < E ∧ E < θ ^ 2 / 10 ^ 6 then
    Classical.choose (zero_row_out h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2)
  else 1

def slimZeroComparisonThreshold (Δ β₂ θ E : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < θ ∧ θ < 1 ∧ 0 < E ∧ E < θ ^ 2 / 10 ^ 6 then
    Classical.choose (Classical.choose_spec (zero_row_out h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2))
  else 1

def slimGraphApproximationTheta (Δ β₂ eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < eg ∧ eg < 1 / 100 then
    Classical.choose (exists_slim_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 1

def slimGraphApproximationLmaxLowerBound (Δ β₂ eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < eg ∧ eg < 1 / 100 then
    Classical.choose (Classical.choose_spec
      (exists_slim_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).2.2
  else 1

def slimGraphApproximationThreshold (Δ β₂ eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < eg ∧ eg < 1 / 100 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (exists_slim_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).2.2)
  else 1

def edgeGraphApproximationLmaxLowerBound (Δ β₂ eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < eg ∧ eg < 1 / 100 then
    Classical.choose (exists_edge_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 1

def edgeGraphApproximationThreshold (Δ β₂ eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 0 < eg ∧ eg < 1 / 100 then
    Classical.choose (Classical.choose_spec
      (exists_edge_graph_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2))
  else 1

def edgeLineFieldApproximationLmaxLowerBound (Δ β₂ Γ Sg eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ Γ ∈ Ioo (0 : ℝ) 1 ∧ 0 < Sg ∧
      Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)) ∧ 0 < eg ∧
      eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000)) then
    Classical.choose (edge_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2)
  else 1

def edgeLineFieldApproximationThreshold (Δ β₂ Γ Sg eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ Γ ∈ Ioo (0 : ℝ) 1 ∧ 0 < Sg ∧
      Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)) ∧ 0 < eg ∧
      eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000)) then
    Classical.choose (Classical.choose_spec (edge_plane_approximation h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2))
  else 1

def slimPlaneApproximationTheta (Δ β₂ Γ sg eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧
      sg < Γ ^ 3 / (100 * sgpGraphBound) ∧ 0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 then
    Classical.choose (exists_slim_plane_approximation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2)
  else 1

def slimPlaneApproximationLmaxLowerBound (Δ β₂ Γ sg eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧
      sg < Γ ^ 3 / (100 * sgpGraphBound) ∧ 0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 then
    Classical.choose (Classical.choose_spec (exists_slim_plane_approximation h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2)).2.2
  else 1

def slimPlaneApproximationThreshold (Δ β₂ Γ sg eg : ℝ) : ℝ :=
  if h : 1 ≤ Δ ∧ 0 < β₂ ∧ β₂ < 1 ∧ 0 < Γ ∧ Γ < 1 ∧ 0 < sg ∧ sg < Γ / 200 ∧
      sg < Γ ^ 3 / (100 * sgpGraphBound) ∧ 0 < eg ∧ eg < 1 / 100 ∧ eg < Γ * sg / 100 then
    Classical.choose (Classical.choose_spec (Classical.choose_spec (exists_slim_plane_approximation h.1
      h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
      h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2)).2.2)
  else 1

def partialRowsStrategy (D : ClosedEarlyData) : ClosedCollapseThresholds D where
  Nb := fun _ => 0
  Nb_nonneg := fun _ => le_rfl
  cw := fun _ => 0
  cw_nonneg := fun _ => le_rfl
  circleUp := fun _ _ _ _ => 1
  circleUp_pos := fun _ _ _ _ => one_pos
  threeSplittingExclusionBound := 1 / 2
  threeSplittingExclusionBound_pos := by norm_num
  β₂Up := fun _ ci β₃ => min (1 / 10000000) (min (posOr (circleRawAlignmentBetaTwoScale ci.E (β₃ / 3)) / 3)
    (posOr (circleRawAlignmentBetaTwoThreshold ci.E (β₃ / 3))))
  β₂Up_pos := fun _ _ _ =>
    lt_min (by norm_num) (lt_min (div_pos (posOr_pos _) (by norm_num)) (posOr_pos _))
  ΔLow := fun _ _ _ _ => 0
  errorsUp := fun st ci ex => min (posOr (ci.θe ^ 2 / 10 ^ 8))
    (min (posOr (1 / (1000 * (1000000 * ex.Δ))))
    (min (posOr (1 / (100 * (1000000 * ex.Δ))))
    (min (posOr (ci.θe / (100 * (1000000 * ex.Δ))))
    (min (posOr (ci.θs ^ 2 / 10 ^ 6))
    (min (posOr (ci.θs / 100))
    (min (posOr (ci.θs / (100 * (1000000 * ex.Δ))))
    (min (posOr (slimGraphApproximationTheta ex.Δ ex.β₂ (st.e 2) ^ 2 / 10 ^ 6))
    (min (posOr (slimGraphApproximationTheta ex.Δ ex.β₂ (st.e 2) / 100))
    (min (posOr (slimGraphApproximationTheta ex.Δ ex.β₂ (st.e 2) / (100 * (1000000 * ex.Δ))))
    (min (posOr (slimPlaneApproximationTheta ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2) ^ 2 / 10 ^ 6))
    (min (posOr (slimPlaneApproximationTheta ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2) / 100))
    (min (posOr (slimPlaneApproximationTheta ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2) /
      (100 * (1000000 * ex.Δ))))
    (min (posOr ((st.e 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8))
    (min (posOr (st.e 1 / (20 * egpGraphConst) / 100))
      (posOr (st.e 1 / (20 * egpGraphConst) / (100 * (1000000 * ex.Δ))))))))))))))))))
  errorsUp_pos := fun _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  sectionUp := fun st ci ex _ => min (posOr (ci.θe / 100 / ex.Δ))
    (posOr (st.e 1 / (20 * egpGraphConst) / 100 / ex.Δ))
  sectionUp_pos := fun _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  coarseBorderBound := fun _ _ _ _ _ => 1
  coarseBorderBound_pos := fun _ _ _ _ _ => one_pos
  endpointUp := fun _ _ _ _ _ _ => 1
  endpointUp_pos := fun _ _ _ _ _ _ => one_pos
  σcolUp := fun _ _ _ _ _ _ _ => 1
  σcolUp_pos := fun _ _ _ _ _ _ _ => one_pos
  I₁ := 1
  I₁_pos := one_pos
  scaleUp := fun _ _ _ _ => 1
  scaleUp_pos := fun _ _ _ _ => one_pos
  wUp := fun _ _ _ _ _ => 1
  wUp_pos := fun _ _ _ _ _ => one_pos
  splitUp := fun st ci ex _ _ => min (posOr (circleRawAlignmentBetaOneThreshold ci.E (ex.β₃ / 3) ex.Δ))
    (min (posOr (edgeRawSignAlignmentThreshold ex.Δ ex.β₂ ci.E))
    (min (posOr (edgeCoordinateComparisonThreshold ex.Δ ex.β₂ ci.θe))
    (min (posOr (edgeGraphApproximationThreshold ex.Δ ex.β₂ (st.e 1)))
      (posOr (edgeLineFieldApproximationThreshold ex.Δ ex.β₂ (st.Γ 1) (st.Sig 1) (st.e 1))))))
  splitUp_pos := fun _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  β₁Up := fun st ci ex _ _ _ => min (posOr (circleRawAlignmentBetaOneThreshold ci.E (ex.β₃ / 3) ex.Δ))
    (min (posOr (edgeRawSignAlignmentThreshold ex.Δ ex.β₂ ci.E))
    (min (posOr (edgeCoordinateComparisonThreshold ex.Δ ex.β₂ ci.θe))
    (min (posOr (edgeGraphApproximationThreshold ex.Δ ex.β₂ (st.e 1)))
    (min (posOr (edgeLineFieldApproximationThreshold ex.Δ ex.β₂ (st.Γ 1) (st.Sig 1) (st.e 1)))
    (min (posOr (slimRawAlignmentThreshold ex.Δ ex.β₂ ci.E))
    (min (posOr (slimZeroComparisonThreshold ex.Δ ex.β₂ ci.θs (ci.θs ^ 2 / (2 * 10 ^ 6))))
    (min (posOr (slimGraphApproximationThreshold ex.Δ ex.β₂ (st.e 2)))
      (posOr (slimPlaneApproximationThreshold ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2))))))))))
  β₁Up_pos := fun _ _ _ _ _ _ => by simp only [lt_min_iff, posOr_pos, and_self]
  T₀Low := fun _ _ _ _ _ _ _ => 0
  volumeScale := fun _ _ _ _ _ _ _ T₀ => T₀
  T₀_le_volumeScale := fun _ _ _ _ _ _ _ _ => le_rfl
  LmaxLow := fun st ci ex _ _ _ => max (4 * (10 + 2 * (2000000 * ex.Δ) + ex.Δ / 3))
    (max (circleRawAlignmentBetaTwoScale ci.E (ex.β₃ / 3))⁻¹
    (max (edgeRawSignAlignmentLmaxLowerBound ex.Δ ex.β₂ ci.E)
    (max (edgeComparisonConstant ex.Δ ex.β₂ ci.θe)
    (max (edgeGraphApproximationLmaxLowerBound ex.Δ ex.β₂ (st.e 1))
    (max (edgeLineFieldApproximationLmaxLowerBound ex.Δ ex.β₂ (st.Γ 1) (st.Sig 1) (st.e 1))
    (max (slimRawAlignmentLmaxLowerBound ex.Δ ex.β₂ ci.E)
    (max (zeroDerivativeComparisonConstant ex.Δ ex.β₂ ci.θs (ci.θs ^ 2 / (2 * 10 ^ 6)))
    (max (slimGraphApproximationLmaxLowerBound ex.Δ ex.β₂ (st.e 2))
      (slimPlaneApproximationLmaxLowerBound ex.Δ ex.β₂ (st.Γ 2) (st.Sig 2) (st.e 2))))))))))
  tailLow := fun _ _ _ _ _ _ _ => 0
  H := fun m => (m : ℝ)
  H_tendsto := tendsto_natCast_atTop_atTop

section

open Set Function Metric Filter Manifold
open scoped _root_.ContDiff _root_.Manifold _root_.Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

def partialRowsScaleStrategy (D : ClosedEarlyData) : ClosedCollapseThresholds D :=
  { partialRowsStrategy D with
    ΔLow := fun _ ci _ _ => 504000 * (4000 / ci.γc) ^ 2
    errorsUp := fun st ci ex => min ((partialRowsStrategy D).errorsUp st ci ex)
      (posOr (ci.γc / 8000))
    errorsUp_pos := fun st ci ex =>
      lt_min ((partialRowsStrategy D).errorsUp_pos st ci ex) (posOr_pos _)
    sectionUp := fun st ci ex co => min ((partialRowsStrategy D).sectionUp st ci ex co)
      (posOr ((ci.γc / 4000) ^ 2 / 3780))
    sectionUp_pos := fun st ci ex co =>
      lt_min ((partialRowsStrategy D).sectionUp_pos st ci ex co) (posOr_pos _)
    scaleUp := fun _ ci ex _ => min 1 (posOr (ci.γc / (1200000 * ex.Δ)))
    scaleUp_pos := fun _ _ _ _ => lt_min one_pos (posOr_pos _) }

theorem ClosedStrategyRefines.partialRows_of_refines {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    (h : ClosedStrategyRefines T (partialRowsScaleStrategy D)) :
    ClosedStrategyRefines T (partialRowsStrategy D) where
  Nb_eq := h.Nb_eq
  cw_eq := h.cw_eq
  I₁_eq := h.I₁_eq
  LmaxLow_eq := h.LmaxLow_eq
  endpointUp_eq := h.endpointUp_eq
  circleUp_le := h.circleUp_le
  threeSplittingExclusionBound_le := h.threeSplittingExclusionBound_le
  β₂Up_le := h.β₂Up_le
  ΔLow_ge := fun st ci β₃ β₂ =>
    (mul_nonneg (by norm_num) (sq_nonneg (4000 / ci.γc))).trans (h.ΔLow_ge st ci β₃ β₂)
  errorsUp_le := fun st ci ex => (h.errorsUp_le st ci ex).trans (min_le_left _ _)
  sectionUp_le := fun st ci ex co => (h.sectionUp_le st ci ex co).trans (min_le_left _ _)
  coarseBorderScale_le := h.coarseBorderScale_le
  σcolUp_le := h.σcolUp_le
  scaleUp_le := fun st ci ex er => (h.scaleUp_le st ci ex er).trans (min_le_left _ _)
  wUp_le := h.wUp_le
  splitUp_le := h.splitUp_le
  β₁Up_le := h.β₁Up_le
  T₀Low_ge := h.T₀Low_ge
  tailLow_ge := h.tailLow_ge

theorem closedScaleBudget_of_refines {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    (hTU : ClosedStrategyRefines T (partialRowsScaleStrategy D)) (R : ClosedCollapseRegister D T) :
    ClosedScaleBudget R := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hγc0 : 0 < R.later.circle.γc := R.later.γc_pos
  have hτ0 : 0 < R.later.err.bd.τ := R.later.τ_pos
  have hεU := R.later.ε_lt.trans_le ((hTU.errorsUp_le _ _ _).trans (min_le_right _ _))
  have hε : R.later.err.co.ε < R.later.circle.γc / 8000 :=
    hεU.trans_eq (posOr_eq (by positivity))
  have hroot : 504000 * (4000 / R.later.circle.γc) ^ 2 < R.later.excl.Δ :=
    ((hTU.ΔLow_ge _ _ _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans_lt
      R.later.Δ_gt
  have hΛU := R.later.Λ_lt.trans_le ((hTU.scaleUp_le _ _ _ _).trans (min_le_right _ _))
  have hΛ : R.later.scale.Λ < R.later.circle.γc / (1200000 * R.later.excl.Δ) :=
    hΛU.trans_eq (posOr_eq (by positivity))
  have hτU := (R.later.τ_lt.trans_le (min_le_right _ _)).trans_le
    ((hTU.sectionUp_le _ _ _ _).trans (min_le_right _ _))
  have hτ : R.later.err.bd.τ < (R.later.circle.γc / 4000) ^ 2 / 3780 :=
    hτU.trans_eq (posOr_eq (by positivity))
  have hL := R.later.regScale_L
  unfold closedLongLength at hL
  have h2 := R.later.regScale_two
  have h100 := R.later.hundred_mul_Δ_mul_scale_lt
  refine ⟨by linarith only [h2], ?_, (h100.trans (by norm_num)).le,
    c14_staged_budget hγc0 hε hroot hΛ hτ0.le hτ,
    R.later.scale_lt_s'.trans_eq (by norm_num), h100.le⟩
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hL]

end

def PartialClosedRowOuts {K : ℕ} {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    (R : ClosedCollapseRegister D T) {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) : Prop :=
  circleCoordDifferentialAlmostIsometry P.toLocalChartAtlas ∧
  circleRawAlignment P.toLocalChartAtlas R.later.circle.E ∧
  edgeRawSignAlignment P.toLocalChartFamilyE R.later.circle.E ∧
  edgeCoordinateComparison P.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θe ∧
  edgeGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 1) ∧
  edgePlaneApproximation P (R.stage.Γ 1) (R.stage.Sig 1) (R.stage.e 1) ∧
  slimComparison P.toLocalChartAtlasWithResidual ∧
  slimRawSignAlignment P.toLocalChartFamilyQ R.later.circle.E ∧
  slimZeroComparison P.toLocalChartAtlasWithSlimValueAndZeroShell R.later.circle.θs
    (R.later.circle.θs ^ 2 / (2 * 10 ^ 6)) ∧
  slimGraphApproximation P.toLocalChartAtlasWithSlimValueAndZeroShell (R.stage.e 2) ∧
  slimPlaneApproximation P (R.stage.Γ 2) (R.stage.Sig 2) (R.stage.e 2)

theorem ClosedRowOuts.toPartial {K : ℕ} {D : ClosedEarlyData} {T : ClosedCollapseThresholds D}
    {R : ClosedCollapseRegister D T} {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {M : Boundary.ClosedModel W g} {δ εr Λz : ℝ}
    {F : WitnessedClosedFamilyInstance K R M δ εr Λz} (h : ClosedRowOuts F) :
    PartialClosedRowOuts R F.family := by
  obtain ⟨h1, h2, -, -, -, -, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  unfold PartialClosedRowOuts
  exact ⟨h1, h2, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem partialRowOuts_of_refines {D : ClosedEarlyData} (hC : ∀ j, gafGraphConst j ≤ D.C j)
    {T : ClosedCollapseThresholds D} (hTU : ClosedStrategyRefines T (partialRowsStrategy D))
    (R : ClosedCollapseRegister D T) {K : ℕ} {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {δ εr Λz : ℝ} (hεr : εr < R.later.err.co.ε₀)
    (hΛz : 20 * Λz ≤ R.later.split.T₀)
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ R.later.scale.Λ R.β R.later.excl.Δ
      R.later.err.co.qs K R.later.err.co.qe R.later.err.bd.μ R.later.split.b R.later.err.s
      R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc R.later.circle.βc
      R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀ R.later.split.T₀
      R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz) :
    PartialClosedRowOuts R P := by
  have hΔ0 : 0 < R.later.excl.Δ := R.later.Δ_pos
  have hΔ1 : 1 ≤ R.later.excl.Δ :=
    ((by norm_num : (1 : ℝ) < 100).trans R.later.hundred_lt_Δ).le
  have hβ₂0 := R.later.β₂_pos
  have hβ₂6 : R.later.excl.β₂ < 1 / 1000000 := R.later.β₂_lt_one_millionth.trans_eq (by norm_num)
  have hβ₂1 : R.later.excl.β₂ < 1 := hβ₂6.trans (by norm_num)
  have hβ₃0 := R.later.β₃_pos
  have hβ₃ : R.later.excl.β₃ < 1 / 2 := R.later.β₃_lt.trans_le hTU.threeSplittingExclusionBound_le
  have hΛ0 : 0 ≤ R.later.scale.Λ := R.later.Λ_pos.le
  have hLΛ : 1000000 * R.later.excl.Δ * R.later.scale.Λ < 1 / 100000 := by
    have h := R.later.regScale_L
    unfold closedLongLength at h
    linarith
  have hT1600 : 1600 * (1000000 * R.later.excl.Δ) ≤ R.later.split.T₀ := by
    have h := (le_max_left _ _).trans R.later.T₀_ge
    unfold closedLongLength at h
    linarith
  have he40 : R.later.err.co.e₀ < 1 / 40 := R.later.e₀_lt_fortieth
  have hμ : R.later.err.bd.μ ≤ 1 / 100 := (R.later.μ_lt_hundred_millionth.trans (by norm_num)).le
  have hτ : R.later.err.bd.τ ≤ 1 / 100 := (R.later.τ_lt_hundred_millionth.trans (by norm_num)).le
  have hs6 : R.later.err.s < 1 / 1000000 := R.later.s_lt_one_millionth.trans_eq (by norm_num)
  have hσs0 := R.later.qs_pos
  have hζ0 := R.later.ζ_pos
  have hE0 := R.later.E_pos
  have hθe0 := R.later.θe_pos
  have hθe1 : R.later.circle.θe < 1 := R.later.θe_lt_hundredth.trans (by norm_num)
  have hθs0 := R.later.θs_pos
  have hrange2 := R.stage.stage_range hC 2
  have hrange1 := R.stage.stage_range hC 1
  have hθs1 : R.later.circle.θs < 1 := by
    have h := R.later.θs_lt
    have hC2 : sgpGraphBound ≤ D.C 2 := hC 2
    have h4 := four_le_sgpGraphBound
    have he2 := hrange2.2.2.2.2.2.2.1
    have hD : 0 < 10 * D.C 2 := by linarith
    calc R.later.circle.θs < R.stage.e 2 / (10 * D.C 2) := h
      _ < 1 := by rw [div_lt_one hD]; linarith
  have hκ : 0 < R.stage.e 1 / (20 * egpGraphConst) :=
    div_pos hrange1.2.2.2.2.2.1 (mul_pos (by norm_num) edgeGraphBound_pos)
  have hβ₂U : R.later.excl.β₂ < (partialRowsStrategy D).β₂Up R.stage R.later.circle
      R.later.excl.β₃ := (R.later.β₂_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₂Up_le _ _ _)
  simp only [partialRowsStrategy, lt_min_iff] at hβ₂U
  obtain ⟨hβ₂7, hβ₂σ, hβ₂η⟩ := hβ₂U
  have hζU := R.later.ζ_lt.trans_le (hTU.errorsUp_le _ _ _)
  have hqsU := (R.later.qs_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hqeU := (R.later.qe_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hveU := (R.later.ve_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hε₀U := (R.later.ε₀_lt.trans_le (min_le_right _ _)).trans_le (hTU.errorsUp_le _ _ _)
  have hve := R.later.ve_lt.trans_le (min_le_left _ _)
  simp only [partialRowsStrategy, lt_min_iff] at hζU hqsU hqeU hveU hε₀U
  obtain ⟨hζA1, hζA2, hζA2b, -, hζB1, -, -, hζC1, -, -, hζD1, -, -, hζK1, -, -⟩ := hζU
  obtain ⟨hqsA1, -, -, -, hqsB1, -, -, hqsC1, -, -, hqsD1, -, -, hqsK1, -, -⟩ := hqsU
  obtain ⟨hqeA1, -, -, -, -, -, -, -, -, -, -, -, -, hqeK1, -, -⟩ := hqeU
  obtain ⟨-, -, -, -, -, hveB2, -, -, hveC2, -, -, hveD2, -, -, hveK2, -⟩ := hveU
  obtain ⟨-, -, -, hε₀A3, -, -, hε₀B3, -, -, hε₀C3, -, -, hε₀D3, -, -, hε₀K3⟩ := hε₀U
  have hμU := (R.later.μ_lt.trans_le (min_le_right _ _)).trans_le (hTU.sectionUp_le _ _ _ _)
  simp only [partialRowsStrategy, lt_min_iff] at hμU
  obtain ⟨hμA, hμK⟩ := hμU
  have hbU := (R.later.b_lt.trans_le (min_le_left _ _)).trans_le (hTU.splitUp_le _ _ _ _ _)
  simp only [partialRowsStrategy, lt_min_iff] at hbU
  obtain ⟨hbT2, hbE3, hbE4, hbE6, hbE7⟩ := hbU
  have hβ₁U := (R.later.β₁_lt.trans_le (min_le_left _ _)).trans_le (hTU.β₁Up_le _ _ _ _ _ _)
  simp only [partialRowsStrategy, lt_min_iff] at hβ₁U
  obtain ⟨h1T2, h1E3, h1E4, h1E6, h1E7, h1S2, h1S3, h1S4, h1S6⟩ := hβ₁U
  have hLU := R.later.Lmax_gt
  rw [hTU.LmaxLow_eq] at hLU
  simp only [partialRowsStrategy, max_lt_iff] at hLU
  obtain ⟨-, hL4, hLσ, hLE3, hLE4, hLE6, hLE7, hLS2, hLS3, hLS4, hLS6⟩ := hLU
  have hp : ∀ {x y : ℝ}, 0 < y → x < posOr y → x < y := fun hy h =>
    h.trans_eq (posOr_eq hy)
  have hΔL : 0 < 1000000 * R.later.excl.Δ := by positivity
  unfold PartialClosedRowOuts
  refine ⟨gram_out P.toLocalChartAtlas R.later.γ_pos.le
    (R.β_two.trans_le hβ₂7.le), ?_, ?_, ?_, ?_, ?_,
    slim_comparison_row_out P.toLocalChartAtlasWithResidual hΛ0 hΔ1 hLΛ he40 hT1600 hσs0.le
      R.later.qs_le_hundredth, ?_, ?_, ?_, ?_⟩
  · have hc : 0 < R.later.circle.E ∧ 0 < R.later.excl.β₃ / 3 ∧ R.later.excl.β₃ / 3 < 1 :=
      ⟨hE0, by positivity, by linarith only [hβ₃]⟩
    obtain ⟨sσ, -, s2⟩ := Classical.choose_spec (circle_row_out hc.1 hc.2.1 hc.2.2)
    have s2' := Classical.choose_spec s2
    have s3 := Classical.choose_spec (s2'.2 _ hΔ1)
    have hc1 : 0 < R.later.circle.E ∧ 0 < R.later.excl.β₃ / 3 ∧ R.later.excl.β₃ / 3 < 1 ∧
        1 ≤ R.later.excl.Δ := ⟨hc.1, hc.2.1, hc.2.2, hΔ1⟩
    have hν3 : 3 * (R.later.excl.β₃ / 3) ≤ R.β 3 := by
      rw [R.β_three]
      linarith only []
    have hβ3 : R.β 3 < 1 := by
      rw [R.β_three]
      linarith only [hβ₃]
    have h3σ : 3 * R.later.excl.β₂ < posOr (circleRawAlignmentBetaTwoScale R.later.circle.E
        (R.later.excl.β₃ / 3)) := (lt_div_iff₀' three_pos).mp hβ₂σ
    have hσ : 3 * R.later.excl.β₂ <
        Classical.choose (circle_row_out hc.1 hc.2.1 hc.2.2) :=
      lt_of_lt_posOr_dite hc sσ h3σ
    have hη : R.later.excl.β₂ < Classical.choose s2 := lt_of_lt_posOr_dite hc s2'.1 hβ₂η
    have hη1 : R.later.split.β₁ < Classical.choose (s2'.2 _ hΔ1) :=
      lt_of_lt_posOr_dite hc1 s3.1 h1T2
    have hb1 : R.later.split.b < Classical.choose (s2'.2 _ hΔ1) :=
      lt_of_lt_posOr_dite hc1 s3.1 hbT2
    have hσL : (Classical.choose (circle_row_out hc.1 hc.2.1 hc.2.2))⁻¹ ≤ R.later.Lmax :=
      inv_le_of_dite_le hc hLσ.le
    exact s3.2 P.toLocalChartAtlas hΛ0 hμ hτ hLΛ hL4.le he40 hT1600 hν3 hβ3
      (R.β_two ▸ hσ.le) (R.β_two ▸ hη.le) (R.β_one.trans_le hη1.le) hb1.le hσL
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        0 < R.later.circle.E := ⟨hΔ1, hβ₂0, hβ₂6, hE0⟩
    have s := choose₂_spec (row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartFamilyE (lt_of_lt_posOr_dite hc s.2.1 hbE3).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E3).le)
      (le_of_dite_le hc hLE3.le) hΛ0 hLΛ hμ hτ
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        0 < R.later.circle.θe ∧ R.later.circle.θe < 1 := ⟨hΔ1, hβ₂0, hβ₂6, hθe0, hθe1⟩
    have s := choose₂_spec (exists_edge_coordinate_comparison_parameters hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2)
    have hA1 : 0 < R.later.circle.θe ^ 2 / 10 ^ 8 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell (lt_of_lt_posOr_dite hc s.2.1 hbE4).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E4).le)
      (le_of_dite_le hc hLE4.le) hΛ0 hLΛ hμ hτ (hp hA1 hqeA1).le
      ((lt_div_iff₀ hΔ0).mp (hp (by positivity) hμA)) hσs0 (hp hA1 hqsA1).le hve he40 hT1600
      hΛz hζ0 (hp hA1 hζA1).le (hp (by positivity) hζA2).le
      (hεr.trans (hp (by positivity) hε₀A3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        0 < R.stage.e 1 ∧ R.stage.e 1 < 1 / 100 :=
      ⟨hΔ1, hβ₂0, hβ₂6, hrange1.2.2.2.2.2.1, hrange1.2.2.2.2.2.2.1⟩
    have s := choose₂_spec (exists_edge_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2)
    have hK1 : 0 < (R.stage.e 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell (lt_of_lt_posOr_dite hc s.2.1 hbE6).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E6).le)
      (le_of_dite_le hc hLE6.le) hΛ0 hLΛ hμ hτ (hp hK1 hqeK1).le
      ((lt_div_iff₀ hΔ0).mp (hp (by positivity) hμK)) hσs0 (hp hK1 hqsK1).le
      (hp (by positivity) hveK2) he40 hT1600 hΛz hζ0 (hp hK1 hζK1).le
      (hp (by positivity) hζA2).le (hεr.trans (hp (by positivity) hε₀K3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 / 1000000 ∧
        R.stage.Γ 1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < R.stage.Sig 1 ∧
        R.stage.Sig 1 < min (R.stage.Γ 1 / 200) (R.stage.Γ 1 ^ 3 / (100 * egpGraphConst)) ∧
        0 < R.stage.e 1 ∧
        R.stage.e 1 < min (1 / 100) (min (R.stage.Γ 1 * R.stage.Sig 1 / 100)
          (R.stage.Sig 1 / 1000)) := ⟨hΔ1, hβ₂0, hβ₂6, R.stage.range hC⟩
    have s := choose₂_spec (edge_plane_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2)
    have hK1 : 0 < (R.stage.e 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P (lt_of_lt_posOr_dite hc s.2.1 hbE7).le hs6
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1E7).le)
      (le_of_dite_le hc hLE7.le) hΛ0 hLΛ hμ hτ (hp hK1 hqeK1).le
      ((lt_div_iff₀ hΔ0).mp (hp (by positivity) hμK)) hσs0 (hp hK1 hqsK1).le
      (hp (by positivity) hveK2) he40 hT1600 hΛz hζ0 (hp hK1 hζK1).le
      (hp (by positivity) hζA2).le (hεr.trans (hp (by positivity) hε₀K3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.later.circle.E := ⟨hΔ1, hβ₂0, hβ₂1, hE0⟩
    have s := choose₂_spec (slim_raw_alignment_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2)
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartFamilyQ R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1S2).le)
      (le_of_dite_le hc hLS2.le) hΛ0 hLΛ
  · have hθ2 : 0 < R.later.circle.θs ^ 2 := by positivity
    have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.later.circle.θs ∧ R.later.circle.θs < 1 ∧
        0 < R.later.circle.θs ^ 2 / (2 * 10 ^ 6) ∧
        R.later.circle.θs ^ 2 / (2 * 10 ^ 6) < R.later.circle.θs ^ 2 / 10 ^ 6 :=
      ⟨hΔ1, hβ₂0, hβ₂1, hθs0, hθs1, by positivity, by linarith only [hθ2]⟩
    have s := choose₂_spec (zero_row_out hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2)
    have hB1 : 0 < R.later.circle.θs ^ 2 / 10 ^ 6 := by positivity
    exact s.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s.2.1 h1S3).le)
      (le_of_dite_le hc hLS3.le) hΛ0 hLΛ he40 hT1600 hΛz hσs0 (hp hB1 hqsB1)
      (hp (by positivity) hveB2) hζ0 (hp hB1 hζB1) (hp (by positivity) hζA2b)
      (hεr.trans (hp (by positivity) hε₀B3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.stage.e 2 ∧ R.stage.e 2 < 1 / 100 :=
      ⟨hΔ1, hβ₂0, hβ₂1, hrange2.2.2.2.2.2.1, hrange2.2.2.2.2.2.2.1⟩
    have s := Classical.choose_spec (exists_slim_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2)
    have s' := choose₂_spec s.2.2
    have e : slimGraphApproximationTheta R.later.excl.Δ R.later.excl.β₂ (R.stage.e 2) =
        Classical.choose (exists_slim_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2) :=
      dite_eq_left hc
    rw [e] at hqsC1 hveC2 hζC1 hε₀C3
    have hC1 : 0 < Classical.choose (exists_slim_graph_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
        hc.2.2.2.2) ^ 2 / 10 ^ 6 := by have := s.1; positivity
    exact s'.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P.toLocalChartAtlasWithSlimValueAndZeroShell R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s'.2.1 h1S4).le)
      (le_of_dite_le hc hLS4.le) hΛ0 hLΛ he40 hT1600 hΛz hσs0 (hp hC1 hqsC1)
      (hp (by have := s.1; positivity) hveC2) hζ0 (hp hC1 hζC1) (hp (by positivity) hζA2b)
      (hεr.trans (hp (by have := s.1; positivity) hε₀C3))
  · have hc : 1 ≤ R.later.excl.Δ ∧ 0 < R.later.excl.β₂ ∧ R.later.excl.β₂ < 1 ∧
        0 < R.stage.Γ 2 ∧ R.stage.Γ 2 < 1 ∧ 0 < R.stage.Sig 2 ∧
        R.stage.Sig 2 < R.stage.Γ 2 / 200 ∧
        R.stage.Sig 2 < R.stage.Γ 2 ^ 3 / (100 * sgpGraphBound) ∧ 0 < R.stage.e 2 ∧
        R.stage.e 2 < 1 / 100 ∧ R.stage.e 2 < R.stage.Γ 2 * R.stage.Sig 2 / 100 :=
      ⟨hΔ1, hβ₂0, hβ₂1, R.stage.stage_two_range hC⟩
    have s := Classical.choose_spec (exists_slim_plane_approximation hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2)
    have s' := choose₂_spec s.2.2
    have e : slimPlaneApproximationTheta R.later.excl.Δ R.later.excl.β₂ (R.stage.Γ 2) (R.stage.Sig 2)
        (R.stage.e 2) = Classical.choose (exists_slim_plane_approximation hc.1 hc.2.1 hc.2.2.1
          hc.2.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1
          hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2) :=
      dite_eq_left hc
    rw [e] at hqsD1 hveD2 hζD1 hε₀D3
    have hD1 := s.1
    exact s'.2.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      P R.β_two
      (R.β_one.trans_le (lt_of_lt_posOr_dite hc s'.2.1 h1S6).le)
      (le_of_dite_le hc hLS6.le) hΛ0 hLΛ he40 hT1600 hΛz hσs0 (hp (by positivity) hqsD1)
      (hp (by positivity) hveD2) hζ0 (hp (by positivity) hζD1) (hp (by positivity) hζA2b)
      (hεr.trans (hp (by positivity) hε₀D3))

end DifferentialGeometry.Geometry.Collapse

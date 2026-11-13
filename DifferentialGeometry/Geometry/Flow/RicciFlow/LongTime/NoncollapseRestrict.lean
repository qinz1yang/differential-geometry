module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordHistoryRestriction.BasicPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsingPresentation.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefixTransport

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem noncollapsedBefore_of_extension {H J : RetainedCoreHistory.{u}}
    (hp : H.toHistory.IsPrefixOf J.toHistory) {κ ρ t₀ : ℝ} (ht : H.horizon ≤ t₀)
    (hnc : J.NoncollapsedBefore κ ρ t₀) : H.NoncollapsedBefore κ ρ H.horizon :=
  (noncollapsedBefore_iff_of_samePresentation hp.presentation κ ρ H.horizon).mp
    (J.noncollapsedBefore_restrict ⟨H.horizon, H.horizon_nonneg, hp.horizon_le⟩ hnc ht)

theorem noncollapsedBefore_iff_of_isPrefixOf {H J : RetainedCoreHistory.{u}}
    (hp : H.toHistory.IsPrefixOf J.toHistory) {κ ρ : ℝ} :
    H.NoncollapsedBefore κ ρ H.horizon ↔ J.NoncollapsedBefore κ ρ H.horizon :=
  ⟨DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.noncollapsedBefore_of_isPrefixOf hp le_rfl,
    noncollapsedBefore_of_extension hp le_rfl⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

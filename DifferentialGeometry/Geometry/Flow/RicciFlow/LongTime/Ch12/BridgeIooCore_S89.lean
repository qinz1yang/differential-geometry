import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.ForwardWindowDef_S45
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.RmSurvivor_S56
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SeedsKL84CapExclude_S74
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.TrackedLift_S70
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain
import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_nominal_bound_S89 {K : ObservedHistory.{u}} {i : Fin K.eventCount}
    {p : CutoffParameters} (R : GeometricCutoffRecord K i p) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ h, R.nominalRadius h ≤ r0 := by
  by_cases hne : Nonempty (K.event i).transition.trace.tubes.Index
  · exact ⟨R.nominalRadius hne, R.nominal_pos hne, fun _ => le_of_eq rfl⟩
  · exact ⟨1, one_pos, fun h => absurd h hne⟩

theorem exists_regularCrossing_of_scalar_nonpos_S89 {K : ObservedHistory.{u}}
    {i : Fin K.eventCount} {p : CutoffParameters} (R : GeometricCutoffRecord K i p)
    (hscale : ∀ (b : (K.event i).RetainedBoundaryIndex) (z : ThreeBall),
      (R.static b).neck.scale / 2 ≤
        metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z))
    (hrc : p.recenterConstant * p.delta (K.time i.succ) ≤ 1 / 2)
    (q : (K.stage i.succ).Carrier) (hq : metricScalarAt (K.initialMetric i.succ) q ≤ 0) :
    ∃ z : (K.stage i.castSucc).Carrier, (K.event i).RegularCrossing z q := by
  obtain ⟨r0, hr0, hnom⟩ := exists_nominal_bound_S89 R
  refine exists_regularCrossing_of_scalar_lt_S74 R (C₁ := 1) (r0 := r0) one_pos hr0 hscale hrc
    (fun h => by rw [one_mul]; exact hnom h) q ?_
  rw [K.event_output i]
  exact lt_of_le_of_lt hq (by positivity)

theorem exists_extend_survivor_S89 {K : ObservedHistory.{u}} {i : Fin K.eventCount}
    {last : Fin (K.eventCount + 1)} (ordered : i.succ ≤ last)
    (x : K.backwardSurvivorDomain i.succ last ordered)
    (hz : ∃ z : (K.stage i.castSucc).Carrier, (K.event i).RegularCrossing z
      (K.backwardSurvivorMap i.succ last ordered i.succ le_rfl ordered x)) :
    ∃ y : K.backwardSurvivorDomain i.castSucc last (i.castSucc_lt_succ.le.trans ordered),
      y.val = x.val ∧ ∀ (ρ : Fin (K.eventCount + 1)) (hj : i.succ ≤ ρ) (hl : ρ ≤ last),
        K.backwardSurvivorMap i.castSucc last (i.castSucc_lt_succ.le.trans ordered) ρ
          ((i.castSucc_lt_succ.le).trans hj) hl y =
        K.backwardSurvivorMap i.succ last ordered ρ hj hl x := by
  obtain ⟨z, hz⟩ := hz
  let A : BackwardPointTrace K i.succ last ordered x.val := Classical.choice x.property
  have hq : K.backwardSurvivorMap i.succ last ordered i.succ le_rfl ordered x =
      A.point i.succ le_rfl ordered := rfl
  rw [hq] at hz
  let A' := A.prepend z hz
  let y : K.backwardSurvivorDomain i.castSucc last (i.castSucc_lt_succ.le.trans ordered) :=
    ⟨x.val, ⟨A'⟩⟩
  refine ⟨y, rfl, fun ρ hj hl => ?_⟩
  have h1 : K.backwardSurvivorMap i.castSucc last (i.castSucc_lt_succ.le.trans ordered) ρ
      ((i.castSucc_lt_succ.le).trans hj) hl y = A'.point ρ ((i.castSucc_lt_succ.le).trans hj) hl :=
    K.backwardSurvivorMap_eq_point _ _ _ ρ _ hl y A'
  have h2 : K.backwardSurvivorMap i.succ last ordered ρ hj hl x = A.point ρ hj hl :=
    K.backwardSurvivorMap_eq_point _ _ _ ρ hj hl x A
  rw [h1, h2]
  have hne : ρ ≠ i.castSucc := fun h => by
    have := i.castSucc_lt_succ
    rw [← h] at this
    exact absurd hj (not_le.mpr this)
  change (if hki : ρ = i.castSucc then hki ▸ z else A.point ρ _ hl) = A.point ρ hj hl
  simp only [dite_eq_right hne]

end DifferentialGeometry.RicciFlow.LongTime

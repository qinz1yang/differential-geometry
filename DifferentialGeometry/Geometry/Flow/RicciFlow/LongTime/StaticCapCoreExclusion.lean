module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapHistory
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapCoordinates
public import DifferentialGeometry.Topology.Manifold.ImmersionInterior
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem range_mem_nhds_of_isLocalDiffeomorphAt
    {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {x : M} (h : IsLocalDiffeomorphAt I J ∞ f x) :
    Set.range f ∈ 𝓝 (f x) := by
  have hloc : IsLocalDiffeomorphOn I J ∞ f {x} := by
    intro y
    simpa [Set.mem_singleton_iff.mp y.2] using h
  have hnhds := (IsLocalDiffeomorphOn.isLocalHomeomorphOn hloc).map_nhds_eq (Set.mem_singleton x)
  rw [← hnhds]
  exact Filter.range_mem_map

theorem exists_removedBand_near_boundarySphere {M : Type*} [TopologicalSpace M]
    (T : TubeSystem M) (b : T.Boundary) (y : Sphere 2) {U : Set M}
    (hU : U ∈ 𝓝 (T.boundarySphere b y)) : ∃ p ∈ U, p ∉ T.core := by
  let lvl : ℝ := (TubeSystem.boundaryLevel b.2 : ℝ)
  have hlvl : lvl = 1 ∨ lvl = -1 := by
    rcases b with ⟨a, side⟩
    cases side
    · right; rfl
    · left; rfl
  let φ : ℝ → Icc (-2 : ℝ) 2 := fun s =>
    ⟨max (-2) (min 2 ((1 - s) * lvl)), le_max_left _ _,
      max_le (by norm_num) (min_le_left _ _)⟩
  have hφc : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.max (continuous_const.min
      ((continuous_const.sub continuous_id).mul continuous_const))
  have hφ0 : φ 0 = TubeSystem.boundaryLevel b.2 := by
    apply Subtype.ext
    change max (-2) (min 2 ((1 - 0) * lvl)) = lvl
    rcases hlvl with h | h <;> rw [h] <;> norm_num
  let g : ℝ → M := fun s => T.tube b.1 (y, φ s)
  have hgc : Continuous g := (T.tube b.1).continuous.comp (continuous_const.prodMk hφc)
  have hg0 : g 0 = T.boundarySphere b y := by
    change T.tube b.1 (y, φ 0) = T.tube b.1 (y, TubeSystem.boundaryLevel b.2)
    rw [hφ0]
  have hpre : g ⁻¹' U ∈ 𝓝 (0 : ℝ) := hgc.continuousAt.preimage_mem_nhds (hg0 ▸ hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let s : ℝ := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs1 : s ≤ 1 / 2 := min_le_right _ _
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsU : g s ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hsδ)
  refine ⟨g s, hsU, ?_⟩
  intro hcore
  apply hcore
  have hval : (φ s : ℝ) = (1 - s) * lvl := by
    change max (-2) (min 2 ((1 - s) * lvl)) = (1 - s) * lvl
    rcases hlvl with h | h <;> rw [h]
    · rw [min_eq_right (by linarith only [hs0]), max_eq_right (by linarith only [hs1])]
    · rw [min_eq_right (by linarith only [hs1]), max_eq_right (by linarith only [hs0])]
  refine Set.mem_iUnion.mpr ⟨b.1, ⟨(y, φ s), ?_, rfl⟩⟩
  change (-1 : ℝ) < (φ s : ℝ) ∧ (φ s : ℝ) < 1
  rw [hval]
  rcases hlvl with h | h <;> rw [h] <;> constructor <;> linarith only [hs0, hs1]

theorem window_ne_of_regularCrossing_of_radial
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    {fixed : StaticCapScaffold} {D η : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m η b) (hrad : S.witness.HasRadialCoordinates)
    (z : standardCapWindow D) (hz : ‖z.val‖ ≤ StandardCap.transitionEnd)
    {pm : P.Carrier} {pp : Q.Carrier} (hcross : E.RegularCrossing pm pp) :
    S.window z ≠ pp := by
  intro hzpp
  let _ := E.oldCharts
  let _ := E.oldSmooth
  obtain ⟨w, hw, -, hwq⟩ := hcross
  have hc : z.val ∈ standardCapClosedCore := by
    rw [standardCapClosedCore, Metric.mem_closedBall, dist_zero_right,
      Geometry.Neck.StandardCap.standardCapL_eq_transitionEnd]
    exact hz
  have h1 : S.witness.window z = S.witness.capChart ⟨z.val, hc⟩ := hrad.1 z.val z.2 hc
  obtain ⟨k, hk⟩ : S.witness.capChart ⟨z.val, hc⟩ ∈ Set.range S.witness.cap := by
    rw [← S.witness.capChart_range]
    exact Set.mem_range_self _
  have h2 : E.transition.trace.presentation (E.transition.trace.capping.cap b.1 k) =
      E.transition.trace.presentation (E.transition.trace.capping.coreInclusion w.1) := by
    rw [S.cap_eq k, E.oldOutput_eq w, hk, ← h1]
    congr 1
    exact hzpp.trans hwq.symm
  have h3 := E.transition.trace.presentation.injective h2
  have hmem : E.transition.trace.capping.coreInclusion w.1 ∈
      Set.range E.transition.trace.capping.coreInclusion ∩
        Set.range (E.transition.trace.capping.cap b.1) := ⟨⟨_, rfl⟩, ⟨k, h3⟩⟩
  rw [E.transition.trace.capping.core_cap_intersection b.1] at hmem
  obtain ⟨y, hy⟩ := hmem
  have hwy : E.transition.trace.tubes.coreBoundarySphere b.1 y = w.1 :=
    E.transition.trace.capping.coreEmbedding.injective hy
  have hloc :=
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_isInteriorPoint_of_isImmersion
      E.old_induced.isImmersion hw rfl
  have hnhds := range_mem_nhds_of_isLocalDiffeomorphAt hloc
  have hpt : (w.1.1 : P.Carrier) = E.transition.trace.tubes.boundarySphere b.1 y := by
    rw [← hwy]
    rfl
  rw [hpt] at hnhds
  obtain ⟨p, ⟨x, rfl⟩, hpcore⟩ :=
    exists_removedBand_near_boundarySphere E.transition.trace.tubes b.1 y hnhds
  exact hpcore x.1.2

end DifferentialGeometry.RicciFlow.LongTime

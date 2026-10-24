import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowStage
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorBoundaryHomeo
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryExteriorBoundaryWindow
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {K : ℕ} {slices : ℕ → RegularSlice F.observation}

theorem hresBoundary {L : LateCutFamily F K slices}
    (E : PersistentCuspExterior L.cores) (i : Fin L.cores.count)
    (q : Fin (E.truncation i).count) (x : Torus) (hb : ¬ L.cores.start < E.start) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : Ici E.start, s.1 < E.start + ε →
      (FundamentalGroup.map (portLoopRegionMap E i q s.1 s.2) x).ker =
        (FundamentalGroup.map (portLoopRegionMap E i q E.start le_rfl) x).ker := by
  classical
  have hEs : E.start = L.cores.start := le_antisymm (not_lt.mp hb) E.after_cores
  have hcomp : ∀ j, IsCompact (range (E.truncation j).inclusion) := fun j =>
    isCompact_range (E.truncation j).inclusion.continuous
  have hdom : ∀ j, range (E.truncation j).inclusion ⊆ L.cores.domain j L.cores.start := by
    intro j y hy
    rw [← hEs]
    exact L.cores.advertised_ball j E.start E.after_cores (E.in_ball j E.start le_rfl hy)
  obtain ⟨N, Fs, Ls, hFL, c, U, D, hc, hUo, hSU, hUd, hJh, hst⟩ :=
    exists_boundaryWindow L.cores (fun j => range (E.truncation j).inclusion) hcomp hdom
  have hsJ : L.cores.start ∈ Ico L.cores.start c := ⟨le_rfl, hc⟩
  obtain ⟨δ, hδ, hconst⟩ := exists_right_const_activeStage (F.observation.history N)
    (hJh _ hsJ).1 (hJh _ hsJ).2
  refine ⟨min (c - L.cores.start) δ, lt_min (sub_pos.mpr hc) hδ, fun s hs => ?_⟩
  have hs1 : s.1 < L.cores.start + min (c - L.cores.start) δ := by have h := hs; linarith [hEs]
  have hsc : L.cores.start ≤ s.1 := hEs ▸ s.2
  have hsJ' : s.1 ∈ Ico L.cores.start c := ⟨hsc, by linarith [min_le_left (c - L.cores.start) δ]⟩
  have hE0 : E.start ∈ Ico L.cores.start c := hEs ▸ hsJ
  have hseq := hconst s.1 (hJh _ hsJ').1 (hJh _ hsJ').2 hsc
    (by linarith [min_le_right (c - L.cores.start) δ])
  have hact : (F.observation.history N).activeStage ⟨E.start, (hJh _ hE0).1, (hJh _ hE0).2⟩ =
      (F.observation.history N).activeStage ⟨L.cores.start, (hJh _ hsJ).1, (hJh _ hsJ).2⟩ := by
    have : (⟨E.start, (hJh _ hE0).1, (hJh _ hE0).2⟩ : Icc (0 : ℝ) (F.observation.history N).horizon) =
        ⟨L.cores.start, (hJh _ hsJ).1, (hJh _ hsJ).2⟩ := Subtype.ext hEs
    rw [this]
  obtain ⟨e, he⟩ := exists_regionHomeo_of_boundaryWindow E N Fs Ls hFL c U D hUo hSU hUd hJh
    hst E.start s.1 le_rfl hEs s.2 hE0 hsJ' (hact.trans hseq.symm)
  have : portLoopRegionMap E i q s.1 s.2 =
      (e : C(E.region E.start, E.region s.1)).comp
        (portLoopRegionMap E i q E.start le_rfl) :=
    ContinuousMap.ext fun z => (he i q z).symm
  rw [this, kernel_comp_homeomorph]

end DifferentialGeometry.RicciFlow.LongTime

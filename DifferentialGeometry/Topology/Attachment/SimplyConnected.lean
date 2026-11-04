module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

open scoped unitInterval

namespace DifferentialGeometry.Topology

private theorem one_cell_boundary_circle_eq_zero (u : CellBoundary 1) :
    (((u.1 0 + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  have hsq : (u.1 0) ^ 2 = 1 := by
    simpa [u.property] using (EuclideanSpace.real_norm_sq_eq u.1).symm
  rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h, AddCircle.coe_period]

private noncomputable def oneCellCircleMap {F X : Type*} [TopologicalSpace F]
    [TopologicalSpace X] (φ : CellBoundary 1 × F → X) :
    C(AdjunctionSpace (fun p : CellBoundary 1 × F => (cellBoundaryInclusion 1 p.1, p.2)) φ,
      AddCircle (1 : ℝ)) := by
  let i : CellBoundary 1 × F → ClosedCell 1 × F :=
    fun p => (cellBoundaryInclusion 1 p.1, p.2)
  let toCircle : (ClosedCell 1 × F) ⊕ X → AddCircle (1 : ℝ) :=
    Sum.elim
      (fun z => (((z.1.1 0 + 1) / 2 : ℝ) : AddCircle (1 : ℝ)))
      (fun _ => 0)
  have hrel : ∀ a b, adjunctionRel i φ a b → toCircle a = toCircle b := by
    rintro a b ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact one_cell_boundary_circle_eq_zero u.1
    · exact (one_cell_boundary_circle_eq_zero u.1).symm
  refine ⟨Quot.lift toCircle hrel, continuous_adjunction_lift i φ hrel ?_⟩
  change Continuous toCircle
  rw [continuous_sum_dom]
  constructor
  · have h : Continuous (fun z : ClosedCell 1 × F => (((z.1.1 0 + 1) / 2 : ℝ))) := by
      fun_prop
    exact continuous_quot_mk.comp h
  · exact continuous_const

private theorem oneCellCircleMap_cell {F X : Type*} [TopologicalSpace F]
    [TopologicalSpace X] (φ : CellBoundary 1 × F → X) (z : ClosedCell 1 × F) :
    oneCellCircleMap φ
        (adjunctionCell (fun p : CellBoundary 1 × F => (cellBoundaryInclusion 1 p.1, p.2)) φ z) =
      (((z.1.1 0 + 1) / 2 : ℝ) : AddCircle (1 : ℝ)) := rfl

private theorem oneCellCircleMap_lower {F X : Type*} [TopologicalSpace F]
    [TopologicalSpace X] (φ : CellBoundary 1 × F → X) (x : X) :
    oneCellCircleMap φ
        (adjunctionLower (i := fun p : CellBoundary 1 × F => (cellBoundaryInclusion 1 p.1, p.2)) φ x) =
      0 := rfl

theorem not_simplyConnectedSpace_adjunction_of_joined_feet {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] (φ : CellBoundary 1 × F → X) (y₀ : F) {u v : CellBoundary 1}
    (huv : u ≠ v) (hjoined : Joined (φ (u, y₀)) (φ (v, y₀))) :
    ¬ SimplyConnectedSpace
      (AdjunctionSpace (fun p : CellBoundary 1 × F => (cellBoundaryInclusion 1 p.1, p.2)) φ) := by
  classical
  intro hsimply
  let _ := hsimply
  let i : CellBoundary 1 × F → ClosedCell 1 × F :=
    fun p => (cellBoundaryInclusion 1 p.1, p.2)
  let _ : PathConnectedSpace (ClosedCell 1) := by
    have heq : {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have hpc : IsPathConnected {x : EuclideanSpace ℝ (Fin 1) | ‖x‖ ≤ 1} := by
      rw [heq]
      exact Metric.isPathConnected_closedBall zero_le_one
    exact isPathConnected_iff_pathConnectedSpace.mp hpc
  let η : Path (cellBoundaryInclusion 1 u) (cellBoundaryInclusion 1 v) :=
    PathConnectedSpace.somePath _ _
  let core : ClosedCell 1 → ClosedCell 1 × F := fun x => (x, y₀)
  have hcore : Continuous core := continuous_id.prodMk continuous_const
  let γ : Path (adjunctionLower (i := i) φ (φ (u, y₀)))
      (adjunctionLower (i := i) φ (φ (v, y₀))) :=
    (η.map ((continuous_adjunctionCell i φ).comp hcore)).cast
      (adjunction_coherence i φ (u, y₀)).symm
      (adjunction_coherence i φ (v, y₀)).symm
  let β := hjoined.somePath.map (continuous_adjunctionLower (i := i) φ)
  let a : C(I, ℝ) := ⟨fun t => ((η t).1 0 + 1) / 2, by
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp
      (continuous_subtype_val.comp η.continuous)).add continuous_const).div_const 2⟩
  let b : C(I, ℝ) := ContinuousMap.const I ((u.1 0 + 1) / 2)
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have ha : (⟨((↑) : ℝ → AddCircle (1 : ℝ)), cov.continuous⟩ : C(ℝ, AddCircle (1 : ℝ))).comp a =
      (oneCellCircleMap φ).comp γ.toContinuousMap := by
    ext t
    exact (oneCellCircleMap_cell φ (core (η t))).symm
  have hb : (⟨((↑) : ℝ → AddCircle (1 : ℝ)), cov.continuous⟩ : C(ℝ, AddCircle (1 : ℝ))).comp b =
      (oneCellCircleMap φ).comp β.toContinuousMap := by
    ext t
    exact (one_cell_boundary_circle_eq_zero u).trans
      (oneCellCircleMap_lower φ (hjoined.somePath t)).symm
  have hmaps := ContinuousMap.HomotopicRel.comp_continuousMap
    (SimplyConnectedSpace.paths_homotopic γ β) (oneCellCircleMap φ)
  rw [← ha, ← hb] at hmaps
  have hlift : a.HomotopicRel b {0, 1} := (cov.homotopicRel_iff_comp (f₀ := a) (f₁ := b)
    (S := ({0, 1} : Set I))
    ⟨0, Or.inl rfl, by
      change ((η 0).1 0 + 1) / 2 = (u.1 0 + 1) / 2
      rw [η.source]
      rfl⟩).mpr hmaps
  have hend := hlift.fst_eq_snd (x := 1) (Or.inr rfl)
  have hcoord : v.1 0 = u.1 0 := by
    change ((η 1).1 0 + 1) / 2 = (u.1 0 + 1) / 2 at hend
    rw [η.target] at hend
    change (v.1 0 + 1) / 2 = (u.1 0 + 1) / 2 at hend
    linarith
  apply huv
  apply Subtype.ext
  ext j
  have hj : j = 0 := Subsingleton.elim _ _
  simpa only [hj] using hcoord.symm

end DifferentialGeometry.Topology

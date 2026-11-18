module

public import DifferentialGeometry.Topology.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.Handle.Manifold

@[expose] public section

open Set Function
set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology.Manifold.OneManifold

theorem range_eq_univ_of_injective_of_compact_connected {P Q : Type*}
    [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) P] [CompactSpace P] [Nonempty P]
    [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) Q] [T2Space Q] [ConnectedSpace Q]
    {c : P → Q} (hc : Continuous c) (hcinj : Function.Injective c) :
    Set.range c = Set.univ :=
  Set.range_eq_univ.mpr
    (DifferentialGeometry.Topology.surjective_of_continuous_injective
      (E := EuclideanSpace ℝ (Fin 1)) hc hcinj)

theorem range_eq_of_range_subset_of_isEmbedding {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {P Q X : Type*} [TopologicalSpace P]
    [ChartedSpace F P] [CompactSpace P] [Nonempty P] [TopologicalSpace Q] [ChartedSpace F Q]
    [T2Space Q] [ConnectedSpace Q] [TopologicalSpace X] {c : P → X} {d : Q → X}
    (hc : Continuous c) (hcinj : Function.Injective c) (hd : Topology.IsEmbedding d)
    (hsub : range c ⊆ range d) : range c = range d := by
  let e := hd.toHomeomorph
  let h : P → Q := fun x => e.symm ⟨c x, hsub (mem_range_self x)⟩
  have hcont : Continuous h :=
    e.symm.continuous.comp (hc.subtype_mk fun x => hsub (mem_range_self x))
  have hinj : Function.Injective h := by
    intro x y hxy
    have := congrArg (fun z => (e z : X)) hxy
    simp only [h, Homeomorph.apply_symm_apply] at this
    exact hcinj this
  have hsurj := DifferentialGeometry.Topology.surjective_of_continuous_injective
    (E := F) hcont hinj
  apply Subset.antisymm hsub
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hsurj y
  refine ⟨x, ?_⟩
  have h1 := congrArg (fun z => (e z : X)) hx
  have h2 : ((e y : range d) : X) = d y := rfl
  simp only [h, Homeomorph.apply_symm_apply] at h1
  rw [h1, h2]

end DifferentialGeometry.Topology.Manifold.OneManifold

namespace DifferentialGeometry.Topology.Manifold.OneManifold

theorem circle_range_eq_cellBoundary_range {Y : Type*} [TopologicalSpace Y] {f : Circle → Y}
    {d : CellBoundary 2 → Y} (hf : Topology.IsEmbedding f) (hd : Topology.IsEmbedding d)
    (hsub : range f ⊆ range d) : range f = range d := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (CellBoundary 2) :=
    DifferentialGeometry.Topology.Handle.cellBoundaryChartedSpace 2
  have hconn : ConnectedSpace (CellBoundary 2) := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank', finrank_euclideanSpace_fin]
      norm_num
    have h : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isConnected_sphere hrank 0 zero_le_one
    have h' : IsConnected {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1} := by
      convert h using 1
      ext x
      simp
    exact isConnected_iff_connectedSpace.mp h'
  let _ := hconn
  exact DifferentialGeometry.Topology.Manifold.OneManifold.range_eq_of_range_subset_of_isEmbedding
    (F := EuclideanSpace ℝ (Fin 1)) (P := Circle) (Q := CellBoundary 2)
    hf.continuous hf.injective hd hsub

end DifferentialGeometry.Topology.Manifold.OneManifold

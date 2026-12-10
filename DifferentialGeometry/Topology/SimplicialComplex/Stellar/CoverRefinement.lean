module

public import DifferentialGeometry.Topology.SimplicialComplex.Stellar.GridSubdivision
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.OptimalMap
public import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.FineSubdivision
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.PLApproximationTopology
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

public section

namespace DifferentialGeometry.Topology.SimplicialComplex

open Set Metric _root_.Geometry _root_.Topology
open scoped ContinuousMap

variable {E M ι : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M]

theorem exists_edge_stellar_refinement_subordinate_to_open_cover
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : C(K.space, M))
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x : K.space, ∃ i, g x ∈ U i) {d : ℕ}
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ (P : SimplicialComplex ℝ E) (I : Finset ι),
      P.faces.Finite ∧ P.space = K.space ∧
        DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines P K ∧
      (∀ s ∈ P.faces, s.card ≤ d + 1) ∧
        DifferentialGeometry.Topology.SimplicialComplex.Stellar.EdgeStellarRefinement K P ∧
      ∀ s ∈ P.faces, ∃ i ∈ I, ∀ x : K.space,
        x.1 ∈ convexHull ℝ (s : Set E) → g x ∈ U i := by
  classical
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (DifferentialGeometry.Topology.PiecewiseLinear.Approximation.isCompact_space_of_finite_faces K hK)
  let V : ι → Set K.space := fun i => g ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage g.continuous
  have hCov : (univ : Set K.space) ⊆ ⋃ i, V i :=
    fun x _ => by obtain ⟨i, hi⟩ := hcover x; exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover V hV hCov
  have hCovI : (univ : Set K.space) ⊆ ⋃ i : I, V i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hx)
    obtain ⟨hiI, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiI⟩, hxi⟩
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i : I => hV i) hCovI
  obtain ⟨P, hP, hspace, href, hdim, hmesh, hstellar⟩ :=
    DifferentialGeometry.Topology.SimplicialComplex.Stellar.exists_fine_edge_stellar_refinement K hK hd hδ
  refine ⟨P, I, hP, hspace, href, hdim, hstellar, ?_⟩
  intro s hs
  obtain ⟨a, ha⟩ := P.nonempty_of_mem_faces hs
  have haK : a ∈ K.space := hspace ▸ P.subset_space hs ha
  obtain ⟨i, hi⟩ := hδcover ⟨a, haK⟩ (mem_univ _)
  refine ⟨i.1, i.2, fun x hx => hi ?_⟩
  apply mem_ball.mpr
  change dist x.1 a < δ
  exact (dist_le_diam_of_mem (s.finite_toSet.isCompact_convexHull ℝ).isBounded
    hx (subset_convexHull ℝ _ ha)).trans_lt (hmesh s hs)

end DifferentialGeometry.Topology.SimplicialComplex

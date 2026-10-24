import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import DifferentialGeometry.Topology.PiecewiseLinear.Barycentric
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexBoundary

set_option autoImplicit false
noncomputable section

open Set
open scoped Topology

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def openFace (s : Finset E) : Set E := interior (convexHull ℝ (s : Set E)) \ (s : Set E)

theorem notMem_openSimplex_of_mem {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E))
    (hcard : 2 ≤ s.card) {v : E} (hv : v ∈ s) :
    v ∉ DifferentialGeometry.Topology.PiecewiseLinear.openSimplex s := by
  classical
  intro hx
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  let d : E → ℝ := fun u => if u = v then 1 else 0
  have hd1 : ∑ u ∈ s, d u = 1 := by
    rw [Finset.sum_eq_single v (fun b _ hbv => by simp [d, hbv]) (fun hv' => absurd hv hv')]
    simp [d]
  have hdx : ∑ u ∈ s, d u • u = v := by
    rw [Finset.sum_eq_single v (fun b _ hbv => by simp [d, hbv]) (fun hv' => absurd hv hv')]
    simp [d]
  have heq := DifferentialGeometry.Topology.PiecewiseLinear.eq_on_of_sum_smul_eq hs hw1 hd1
    (hwx.trans hdx.symm)
  have hpos : 0 < (s.erase v).card := by
    rw [Finset.card_erase_of_mem hv]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  have hus : u ∈ s := Finset.mem_of_mem_erase hu
  have huv : u ≠ v := Finset.ne_of_mem_erase hu
  have h1 := heq u hus
  have hdu : d u = 0 := by simp [d, huv]
  rw [hdu] at h1
  have h2 := hw0 u hus
  rw [h1] at h2
  exact lt_irrefl _ h2

theorem openFace_eq_openSimplex [FiniteDimensional ℝ E] {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hc : s.card = Module.finrank ℝ E + 1)
    (hcard : 2 ≤ s.card) :
    openFace s = DifferentialGeometry.Topology.PiecewiseLinear.openSimplex s := by
  rw [openFace, DifferentialGeometry.Topology.PiecewiseLinear.interior_convexHull_eq_openSimplex hs hc]
  ext x
  constructor
  · exact fun hx => hx.1
  · intro hx
    exact ⟨hx, fun hxs => notMem_openSimplex_of_mem hs hcard hxs hx⟩

theorem isOpen_openFace (s : Finset E) : IsOpen (openFace s) :=
  isOpen_interior.sdiff s.finite_toSet.isClosed

def openFaces (K : Geometry.SimplicialComplex ℝ E) (d : ℕ) : Set E :=
  ⋃ s ∈ {s ∈ K.faces | s.card = d + 1}, DifferentialGeometry.Topology.PiecewiseLinear.openSimplex s

theorem openFaces_eq_iUnion_openFace [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    {d : ℕ} (hfull : d + 1 = Module.finrank ℝ E + 1) (hd : 0 < d) :
    openFaces K d = ⋃ s ∈ {s ∈ K.faces | s.card = d + 1}, openFace s := by
  refine iUnion₂_congr fun s hs => ?_
  have hc : s.card = d + 1 := hs.2
  exact (openFace_eq_openSimplex (K.indep hs.1) (hc.trans hfull) (by omega)).symm

theorem isOpen_openFaces [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E) {d : ℕ}
    (hfull : d + 1 = Module.finrank ℝ E + 1) (hd : 0 < d) : IsOpen (openFaces K d) := by
  rw [openFaces_eq_iUnion_openFace K hfull hd]
  exact isOpen_biUnion fun s _ => isOpen_openFace s

theorem openSimplex_subset_openFaces {K : Geometry.SimplicialComplex ℝ E} {s : Finset E} {d : ℕ}
    (hs : s ∈ K.faces) (hc : s.card = d + 1) :
    DifferentialGeometry.Topology.PiecewiseLinear.openSimplex s ⊆ openFaces K d :=
  fun _ hx => mem_iUnion₂.mpr ⟨s, ⟨hs, hc⟩, hx⟩

theorem openFace_subset_openFaces [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}
    {s : Finset E} {d : ℕ} (hs : s ∈ K.faces) (hc : s.card = d + 1)
    (hfull : d + 1 = Module.finrank ℝ E + 1) (hd : 0 < d) : openFace s ⊆ openFaces K d := by
  rw [openFace_eq_openSimplex (K.indep hs) (hc.trans hfull) (by omega)]
  exact openSimplex_subset_openFaces hs hc

theorem openFaces_subset_space (K : Geometry.SimplicialComplex ℝ E) (d : ℕ) :
    openFaces K d ⊆ K.space :=
  iUnion₂_subset fun s hs =>
    (DifferentialGeometry.Topology.PiecewiseLinear.openSimplex_subset_convexHull s).trans
      (K.convexHull_subset_space hs.1)

theorem openFace_subset_space {K : Geometry.SimplicialComplex ℝ E} {s : Finset E}
    (hs : s ∈ K.faces) : openFace s ⊆ K.space :=
  (sdiff_subset.trans interior_subset).trans (K.convexHull_subset_space hs)

end Geometry.SimplicialComplex

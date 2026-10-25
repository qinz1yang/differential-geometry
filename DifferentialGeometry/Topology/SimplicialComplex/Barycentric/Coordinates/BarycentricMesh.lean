import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Instances.Real.Lemmas
import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricChain
import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricWeights
import DifferentialGeometry.Analysis.Convex.CentroidMesh

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Topology Filter

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq ι] in
theorem centroid_sub_eq_inv_smul_sum (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (y : E) :
    s.centroid ℝ v - y = (s.card : ℝ)⁻¹ • ∑ i ∈ s, (v i - y) :=
  DifferentialGeometry.Analysis.Convex.centroid_sub_eq_inv_smul_sum s hs v y

omit [DecidableEq ι] in
theorem dist_centroid_le (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (y : E) {D : ℝ}
    (hD : ∀ i ∈ s, dist (v i) y ≤ D) : dist (s.centroid ℝ v) y ≤ D :=
  DifferentialGeometry.Analysis.Convex.dist_centroid_le s hs v y hD

omit [DecidableEq ι] in
theorem dist_centroids_le_of_subset {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (v : ι → E) {D : ℝ} (hD : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D) :
    dist (s.centroid ℝ v) (t.centroid ℝ v) ≤
      (((t.card : ℝ) - (s.card : ℝ)) / (t.card : ℝ)) * D :=
  DifferentialGeometry.Analysis.Convex.dist_centroids_le_of_subset hs hst v hD

omit [DecidableEq ι] in
theorem dist_centroids_le_meshFactor {s t : Finset ι} (hs : s.Nonempty) (hst : s ⊆ t)
    (v : ι → E) {D : ℝ} (hD : ∀ i ∈ t, ∀ j ∈ t, dist (v i) (v j) ≤ D)
    {d : ℕ} (hd : t.card ≤ d + 1) :
    dist (s.centroid ℝ v) (t.centroid ℝ v) ≤ (d : ℝ) / (d + 1) * D :=
  DifferentialGeometry.Analysis.Convex.dist_centroids_le_mesh_factor hs hst v hD hd

omit [DecidableEq ι] in
theorem isFaceChain.dist_centroids_le {C : Finset (Finset ι)} (hC : isFaceChain C)
    (v : ι → E) {T : Finset ι} {d : ℕ} (hd : T.card ≤ d + 1)
    (hT : ∀ s ∈ C, s ⊆ T) {D : ℝ}
    (hD : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D)
    {s t : Finset ι} (hs : s ∈ C) (ht : t ∈ C) :
    dist (s.centroid ℝ v) (t.centroid ℝ v) ≤ (d : ℝ) / (d + 1) * D :=
  DifferentialGeometry.Analysis.Convex.dist_centroids_le_of_chain hC.1 hC.2 v hd hT hD hs ht

omit [DecidableEq ι] in
theorem isFaceChain.diam_convexHull_centroids_le {C : Finset (Finset ι)} (hC : isFaceChain C)
    (v : ι → E) {T : Finset ι} {d : ℕ} (hd : T.card ≤ d + 1)
    (hT : ∀ s ∈ C, s ⊆ T) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    diam (convexHull ℝ ((fun s : Finset ι => s.centroid ℝ v) '' (C : Set (Finset ι)))) ≤
      (d : ℝ) / (d + 1) * D :=
  ConvexHull.diam_centroids_le C hC.1 hC.2 v hd hT hD0 hD

omit [DecidableEq ι] in
theorem isFaceChain.diam_convexHull_centroids_le_finrank [FiniteDimensional ℝ E]
    {C : Finset (Finset ι)} (hC : isFaceChain C) (v : ι → E) {T : Finset ι}
    (hv : AffineIndependent ℝ (fun i : T => v i)) (hT : ∀ s ∈ C, s ⊆ T)
    {D : ℝ} (hD0 : 0 ≤ D) (hD : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    diam (convexHull ℝ ((fun s : Finset ι => s.centroid ℝ v) '' (C : Set (Finset ι)))) ≤
      (Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E + 1) * D := by
  classical
  apply hC.diam_convexHull_centroids_le v _ hT hD0 hD
  simpa only [Fintype.card_coe] using hv.card_le_finrank_succ.trans
    (Nat.add_le_add_right (Submodule.finrank_le _) 1)

theorem tendsto_barycentric_mesh_bound (d : ℕ) (D : ℝ) :
    Tendsto (fun n : ℕ => ((d : ℝ) / (d + 1)) ^ n * D) atTop (𝓝 0) := by
  have hr0 : (0 : ℝ) ≤ (d : ℝ) / (d + 1) := by positivity
  have hr1 : (d : ℝ) / (d + 1) < 1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const D

theorem tendsto_mesh_of_barycentric_contraction (d : ℕ) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n)
    (hstep : ∀ n, a (n + 1) ≤ (d : ℝ) / (d + 1) * a n) :
    Tendsto a atTop (𝓝 0) := by
  have hbound (n : ℕ) : a n ≤ ((d : ℝ) / (d + 1)) ^ n * a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        a (n + 1) ≤ (d : ℝ) / (d + 1) * a n := hstep n
        _ ≤ (d : ℝ) / (d + 1) * (((d : ℝ) / (d + 1)) ^ n * a 0) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ((d : ℝ) / (d + 1)) ^ (n + 1) * a 0 := by rw [pow_succ]; ring
  exact squeeze_zero ha hbound (tendsto_barycentric_mesh_bound d (a 0))

theorem exists_barycentric_mesh_bound_lt (d : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ((d : ℝ) / (d + 1)) ^ n * D < ε :=
  eventually_atTop.mp ((tendsto_barycentric_mesh_bound d D).eventually (gt_mem_nhds hε))

end DifferentialGeometry.Topology.Engulfing

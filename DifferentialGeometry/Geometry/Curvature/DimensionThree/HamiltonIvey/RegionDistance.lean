module

public import DifferentialGeometry.Analysis.Convex.MovingSetDistance
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Region
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle Filter Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped _root_.Topology RealInnerProductSpace BigOperators
open scoped Matrix.Norms.Frobenius

theorem hamiltonIveyRegion_seqClosedGraph
    {K T : ℝ} (hK : 0 < K) :
    ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc 0 T → ∀ q : EuclideanSpace ℝ (Fin 3 × Fin 3),
      ∀ (τn : ℕ → ℝ) (qn : ℕ → EuclideanSpace ℝ (Fin 3 × Fin 3)),
        Tendsto τn atTop (𝓝 τ₀) →
        Tendsto qn atTop (𝓝 q) →
          (∀ᶠ n in atTop, τn n ∈ Set.Icc 0 T ∧
            qn n ∈ hamiltonIveyConvexMatrixRegionEuclidean K (τn n)) → q ∈
            hamiltonIveyConvexMatrixRegionEuclidean K τ₀ := by
  intro τ₀ hτ₀ q τn qn hτn hqn hmem
  have hφ : ContinuousOn (fun p : ℝ × ℝ => hamiltonIveyConvexBarrier K p.1 p.2)
      (Set.Icc 0 T ×ˢ Set.Ici (0 : ℝ)) :=
    continuousOn_hamiltonIveyConvexBarrier_time_nonneg hK
  have hclosed : IsClosed {p : ℝ × Matrix (Fin 3) (Fin 3) ℝ |
      p.1 ∈ Set.Icc 0 T ∧ p.2.IsHermitian ∧
      p.2.trace ≥ hamiltonIveyConvexBarrier K p.1
        (max (-minimumRayleighQuotient3 p.2) 0)} :=
    isClosed_setOf_trace_ge_barrier
      (T := T) (φ := fun τ X => hamiltonIveyConvexBarrier K τ X) hφ
  let F : ℕ → ℝ × Matrix (Fin 3) (Fin 3) ℝ :=
    fun n => (τn n, euclideanToMatrix (qn n))
  have hcontE : Continuous
      (euclideanToMatrix : EuclideanSpace ℝ (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) ℝ) :=
    (matrixEuclideanLinearIsometryEquiv (m := Fin 3) (n := Fin 3)).symm.continuous
  have hAn : Tendsto (fun n : ℕ => euclideanToMatrix (qn n)) atTop
      (𝓝 (euclideanToMatrix q)) :=
    (hcontE.tendsto q).comp hqn
  have hFlim : Tendsto F atTop (𝓝 (τ₀, euclideanToMatrix q)) := by
    simpa [F, nhds_prod_eq] using hτn.prodMk hAn
  have hFmem : ∀ᶠ n in atTop, F n ∈ {p : ℝ × Matrix (Fin 3) (Fin 3) ℝ |
      p.1 ∈ Set.Icc 0 T ∧ p.2.IsHermitian ∧
      p.2.trace ≥ hamiltonIveyConvexBarrier K p.1
        (max (-minimumRayleighQuotient3 p.2) 0)} := by
    filter_upwards [hmem] with n hn
    have hn' : euclideanToMatrix (qn n) ∈ hamiltonIveyConvexMatrixRegion K (τn n) :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K (τn n) (qn n)).1 hn.2
    exact ⟨hn.1, hn'.1, hn'.2⟩
  have hS := hclosed.mem_of_tendsto hFlim hFmem
  rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
  exact ⟨hS.2.1, hS.2.2⟩

theorem hamiltonIveyRegion_approx
    {K T : ℝ} (hK : 0 < K) :
    ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc 0 T → ∀ q : EuclideanSpace ℝ (Fin 3 × Fin 3),
      q ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ₀ → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, τ ∈ Set.Icc 0 T → |τ - τ₀| < δ →
          ∃ q' : EuclideanSpace ℝ (Fin 3 × Fin 3),
            q' ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ ∧ dist q' q < ε := by
  intro τ₀ hτ₀ q hqC ε hε
  let A : Matrix (Fin 3) (Fin 3) ℝ := euclideanToMatrix q
  have hA : A.IsHermitian := by
    have hmem : A ∈ hamiltonIveyConvexMatrixRegion K τ₀ :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ₀ q).1 hqC
    rw [hamiltonIveyConvexMatrixRegion] at hmem
    exact hmem.1
  let X : ℝ := max (-minimumRayleighQuotient3 A) 0
  have hXge : 0 ≤ X := le_max_right _ _
  have hbar : hamiltonIveyConvexBarrier K τ₀ X ≤ A.trace := by
    have hmem : A ∈ hamiltonIveyConvexMatrixRegion K τ₀ :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ₀ q).1 hqC
    rw [hamiltonIveyConvexMatrixRegion] at hmem
    simpa [X] using hmem.2
  have hBslice : ContinuousOn (fun τ : ℝ => hamiltonIveyConvexBarrier K τ X)
      (Set.Icc 0 T) := by
    have hfull := continuousOn_hamiltonIveyConvexBarrier_time_nonneg (K := K) (T := T) hK
    have hmap : ContinuousOn (fun τ : ℝ => (τ, X)) (Set.Icc 0 T) := by fun_prop
    have hsub : Set.MapsTo (fun τ : ℝ => (τ, X)) (Set.Icc 0 T)
        (Set.Icc 0 T ×ˢ Set.Ici (0 : ℝ)) := by
      intro τ hτ
      exact ⟨hτ, hXge⟩
    exact hfull.comp hmap hsub
  have hε9 : 0 < ε / 9 := by positivity
  have hc0 := hBslice.continuousWithinAt hτ₀
  rw [Metric.continuousWithinAt_iff] at hc0
  rcases hc0 (ε / 9) hε9 with ⟨δ₀, hδ₀pos, hδ₀⟩
  refine ⟨δ₀, hδ₀pos, ?_⟩
  intro τ hτ hτδ
  have hclose : |hamiltonIveyConvexBarrier K τ X -
      hamiltonIveyConvexBarrier K τ₀ X| < ε / 9 := by
    have hd := hδ₀ (x := τ) hτ (by simpa [Real.dist_eq, abs_sub_comm] using hτδ)
    simpa [Real.dist_eq, abs_sub_comm] using hd
  let c : ℝ := max (hamiltonIveyConvexBarrier K τ X - A.trace) 0
  have hc : c < ε / 9 := by
    have h1 : hamiltonIveyConvexBarrier K τ X - A.trace ≤
        |hamiltonIveyConvexBarrier K τ X - hamiltonIveyConvexBarrier K τ₀ X| := by
      have h2 : hamiltonIveyConvexBarrier K τ X - A.trace ≤
          hamiltonIveyConvexBarrier K τ X - hamiltonIveyConvexBarrier K τ₀ X := by
        linarith
      exact h2.trans (le_abs_self _)
    dsimp [c]
    rw [max_lt_iff]
    exact ⟨h1.trans_lt hclose, by positivity⟩
  obtain ⟨q', hq'herm, hq'C, hq'dist⟩ :=
    exists_mem_setOf_trace_ge_barrier_dist_le
      (φ := fun τ X => hamiltonIveyConvexBarrier K τ X) (tau' := τ) hA
  have hq'mem : matrixToEuclidean q' ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ := by
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    exact ⟨hq'herm, hq'C⟩
  refine ⟨matrixToEuclidean q', hq'mem, ?_⟩
  have hqeq : q = matrixToEuclidean A := (matrixToEuclidean_euclideanToMatrix q).symm
  have hdist : dist (matrixToEuclidean q') (matrixToEuclidean A) =
      ‖matrixToEuclidean (q' - A)‖ := by
    rw [dist_eq_norm, ← matrixToEuclidean_sub]
  rw [hqeq, hdist]
  have hbound : ‖matrixToEuclidean (q' - A)‖ ≤ 9 * c := by
    simpa [c, X] using hq'dist
  have hlt : 9 * c < ε := by nlinarith
  exact hbound.trans_lt hlt

theorem continuousOn_infDist_hamiltonIveyRegion
    {K T : ℝ} (hK : 0 < K) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3 × Fin 3) =>
      Metric.infDist q.2 (hamiltonIveyConvexMatrixRegionEuclidean K q.1))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)))) :=
  continuousOn_infDist_of_seqClosedGraph_of_approx (a := 0) (b := T)
    (C := fun τ => hamiltonIveyConvexMatrixRegionEuclidean K τ)
    (hCne := fun _ hτ => nonempty_hamiltonIveyConvexMatrixRegionEuclidean hK hτ.1)
    (hgraph := hamiltonIveyRegion_seqClosedGraph hK)
    (happrox := hamiltonIveyRegion_approx hK)

theorem continuousOn_infDist_hamiltonIveyRegion_comp_shift
    {M : Type*} [TopologicalSpace M]
    {t0 T K : ℝ} (hK : 0 < K)
    (A : ℝ → M → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (hjoint : ContinuousOn
      (fun q : Real × M => A q.1 q.2)
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M))) :
    ContinuousOn
      (fun q : Real × M => Metric.infDist (A q.1 q.2)
        (hamiltonIveyConvexMatrixRegionEuclidean K (q.1 - t0)))
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M)) := by
  have hg : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3 × Fin 3) =>
      Metric.infDist q.2 (hamiltonIveyConvexMatrixRegionEuclidean K q.1))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)))) :=
    continuousOn_infDist_hamiltonIveyRegion hK
  have hh : ContinuousOn
      (fun q : ℝ × M => (q.1 - t0, A q.1 q.2))
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M)) := by
    have hfst : ContinuousOn (fun q : ℝ × M => q.1 - t0)
        (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M)) := by fun_prop
    exact hfst.prodMk hjoint
  have hmaps : Set.MapsTo
      (fun q : ℝ × M => (q.1 - t0, A q.1 q.2))
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)))) := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
  refine (hg.comp hh hmaps).congr ?_
  intro q hq
  rfl

theorem infDist_matrixToEuclidean_orthogonal_conj
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ)
    (A O : Matrix (Fin 3) (Fin 3) ℝ) (hOorth : O * O.transpose = 1) :
    Metric.infDist (matrixToEuclidean A) (hamiltonIveyConvexMatrixRegionEuclidean K τ) =
    Metric.infDist (matrixToEuclidean (O.transpose * A * O)) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let T : EuclideanSpace ℝ (Fin 3 × Fin 3) → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun v => matrixToEuclidean (O.transpose * euclideanToMatrix v * O)
  let U : EuclideanSpace ℝ (Fin 3 × Fin 3) → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun v => matrixToEuclidean (O * euclideanToMatrix v * O.transpose)
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) := hamiltonIveyConvexMatrixRegionEuclidean K τ
  have hOorth2 : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hOorth
  have hT_inner : ∀ v w, inner ℝ (T v) (T w) = inner ℝ v w := by
    intro v w
    have h := inner_matrixToEuclidean_orthogonal_conj (euclideanToMatrix v) (euclideanToMatrix w) O hOorth
    simpa [T, matrixToEuclidean_euclideanToMatrix] using h.symm
  have hU_inner : ∀ v w, inner ℝ (U v) (U w) = inner ℝ v w := by
    intro v w
    have h := inner_matrixToEuclidean_orthogonal_conj (euclideanToMatrix v) (euclideanToMatrix w) O.transpose hOorth2
    simpa [U, matrixToEuclidean_euclideanToMatrix] using h.symm
  have hT_sub : ∀ v, v ∈ S → T v ∈ S := by
    intro v hv
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    change euclideanToMatrix (matrixToEuclidean (O.transpose * euclideanToMatrix v * O)) ∈
      hamiltonIveyConvexMatrixRegion K τ
    rw [euclideanToMatrix_matrixToEuclidean]
    have hvmat : euclideanToMatrix v ∈ hamiltonIveyConvexMatrixRegion K τ :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ v).1 hv
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj (K := K) (τ := τ)
      (A := euclideanToMatrix v) (Q := O) hOorth2 hOorth).1 hvmat
  have hU_sub : ∀ v, v ∈ S → U v ∈ S := by
    intro v hv
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    change euclideanToMatrix (matrixToEuclidean (O * euclideanToMatrix v * O.transpose)) ∈
      hamiltonIveyConvexMatrixRegion K τ
    rw [euclideanToMatrix_matrixToEuclidean]
    have hvmat : euclideanToMatrix v ∈ hamiltonIveyConvexMatrixRegion K τ :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ v).1 hv
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj (K := K) (τ := τ)
      (A := euclideanToMatrix v) (Q := O.transpose) hOorth hOorth2).1 hvmat
  have hTU : ∀ v, T (U v) = v := by
    intro v
    dsimp [T, U]
    rw [euclideanToMatrix_matrixToEuclidean]
    have hmm : O.transpose * (O * euclideanToMatrix v * O.transpose) * O = euclideanToMatrix v := by
      rw [show O.transpose * (O * euclideanToMatrix v * O.transpose) * O =
          (O.transpose * O) * euclideanToMatrix v * (O.transpose * O) by
        repeat rw [Matrix.mul_assoc]]
      rw [hOorth2]
      simp
    rw [hmm]
    exact matrixToEuclidean_euclideanToMatrix v
  have hnormT : ∀ u, ‖T u‖ = ‖u‖ := by
    intro u
    have hsq : ‖T u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) (T u), norm_sq_eq_re_inner (𝕜 := ℝ) u]
      simpa using (hT_inner u u)
    have h := (sq_eq_sq_iff_abs_eq_abs (‖T u‖) (‖u‖)).mp hsq
    rw [abs_of_nonneg (norm_nonneg (T u)), abs_of_nonneg (norm_nonneg u)] at h
    exact h
  have hdistT : ∀ v w, dist (T v) (T w) = dist v w := by
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖T v - T w‖ ^ 2 = ‖v - w‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) (T v - T w), norm_sq_eq_re_inner (𝕜 := ℝ) (v - w)]
      calc
        inner ℝ (T v - T w) (T v - T w)
            = inner ℝ (T v) (T v) - inner ℝ (T v) (T w) - inner ℝ (T w) (T v) + inner ℝ (T w) (T w) := by
              rw [inner_sub_left (T v) (T w) (T v - T w)]
              rw [inner_sub_right (T v) (T v) (T w)]
              rw [inner_sub_right (T w) (T v) (T w)]
              ring
        _ = inner ℝ v v - inner ℝ v w - inner ℝ w v + inner ℝ w w := by
              rw [hT_inner v v, hT_inner v w, hT_inner w v, hT_inner w w]
        _ = inner ℝ (v - w) (v - w) := by
              rw [inner_sub_left v w (v - w)]
              rw [inner_sub_right v v w]
              rw [inner_sub_right w v w]
              ring
    have h := (sq_eq_sq_iff_abs_eq_abs (‖T v - T w‖) (‖v - w‖)).mp hsq
    rw [abs_of_nonneg (norm_nonneg (T v - T w)), abs_of_nonneg (norm_nonneg (v - w))] at h
    exact h
  have hne : S.Nonempty := nonempty_hamiltonIveyConvexMatrixRegionEuclidean hK hτ
  have hle1 : Metric.infDist (T (matrixToEuclidean A)) S ≤ Metric.infDist (matrixToEuclidean A) S := by
    apply (Metric.le_infDist hne).mpr
    intro y hy
    have hyT : T y ∈ S := hT_sub y hy
    have h1 : Metric.infDist (T (matrixToEuclidean A)) S ≤ dist (T (matrixToEuclidean A)) (T y) :=
      Metric.infDist_le_dist_of_mem hyT
    calc
      Metric.infDist (T (matrixToEuclidean A)) S ≤ dist (T (matrixToEuclidean A)) (T y) := h1
      _ = dist (matrixToEuclidean A) y := hdistT (matrixToEuclidean A) y
  have hle2 : Metric.infDist (matrixToEuclidean A) S ≤ Metric.infDist (T (matrixToEuclidean A)) S := by
    apply (Metric.le_infDist hne).mpr
    intro y hy
    have hyU : U y ∈ S := hU_sub y hy
    have h1 : Metric.infDist (matrixToEuclidean A) S ≤ dist (matrixToEuclidean A) (U y) :=
      Metric.infDist_le_dist_of_mem hyU
    have h2 : dist (matrixToEuclidean A) (U y) = dist (T (matrixToEuclidean A)) y := by
      have hd := hdistT (matrixToEuclidean A) (U y)
      rw [hTU y] at hd
      exact hd.symm
    calc
      Metric.infDist (matrixToEuclidean A) S ≤ dist (matrixToEuclidean A) (U y) := h1
      _ = dist (T (matrixToEuclidean A)) y := h2
  simpa [T, S, euclideanToMatrix_matrixToEuclidean] using le_antisymm hle2 hle1

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end

import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.HeineCantor
import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import DifferentialGeometry.Topology.PiecewiseLinear.Polytope
import DifferentialGeometry.Topology.PiecewiseLinear.StdChart
import DifferentialGeometry.Topology.PiecewiseLinear.Triangulation

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_isPLHomeomorphOn_image_subset_interior_dist_lt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {d : ℕ} (hd : 0 < d) (hdim : Module.finrank ℝ E = d) {C : Set E} (hC : IsPLBall d C)
    {h : E → E} (hh : ContinuousOn h C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : E → E, IsPLHomeomorphOn p C (p '' C) ∧ p '' C ⊆ interior C ∧
      ∀ x ∈ C, dist (h (p x)) (h x) < δ := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have hCball : IsPLBall (n + 1) C := hC
  obtain ⟨f, hf⟩ := hC
  let S : Set (Fin (n + 2) → ℝ) := Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2))
  have hfS : IsPLHomeomorphOn f S C := hf
  obtain ⟨K, hKfin, hKC⟩ := (IsPLBall.isPolyhedron hCball).exists_simplicialComplex
  have _ : Finite K.faces := hKfin.to_subtype
  have hC' : IsPLBall (n + 1) K.space := hKC.symm ▸ hCball
  have hKman : IsCombinatorialManifoldWithBoundary (n + 1) K :=
    IsPLBall.isCombinatorialManifoldWithBoundary (n := n) hC'
  have hfrK : frontier K.space = (boundaryComplex (n + 1) K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim K hKman
  have hfr : frontier C = (boundaryComplex (n + 1) K).space := by
    rw [← hKC]
    exact hfrK
  have hfopen : f '' openSimplex (stdVertices n) = interior C := by
    rw [hfS.image_openSimplex_eq_sdiff_boundaryComplex K hKC, ← hfr, self_sdiff_frontier]
  have hcont : ContinuousOn (h ∘ f) S :=
    hh.comp hfS.isPiecewiseAffineOn.continuousOn hfS.bijOn.mapsTo
  have hScompact : IsCompact S :=
    Convexity.StdSimplex.isCompact_coordinateSet ℝ (Fin (n + 2))
  have huc : UniformContinuousOn (h ∘ f) S :=
    hScompact.uniformContinuousOn_of_continuous hcont
  obtain ⟨η, hη, hηdist⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
  let t : ℝ := min (η / 2) (1 / 4)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_le : t ≤ 1 / 2 := (min_le_right _ _).trans (by norm_num)
  have ht_eta : t < η := (min_le_left _ _).trans_lt (by linarith)
  have h1t : 1 - t ≠ 0 := by linarith
  let c : Fin (n + 2) → ℝ := stdCenter n
  let u : ℝˣ := Units.mk0 (1 - t) h1t
  let T : (Fin (n + 2) → ℝ) ≃ᵃ[ℝ] (Fin (n + 2) → ℝ) :=
    AffineEquiv.homothetyUnitsMulHom c u
  let q : E → (Fin (n + 2) → ℝ) := Function.invFunOn f S
  let p : E → E := f ∘ T ∘ q
  have hc : (∀ i, 0 < c i) ∧ ∑ i, c i = 1 := by
    simpa [c] using (mem_openSimplex_stdVertices_iff n).mp (stdCenter_mem_openSimplex n)
  have hT_apply (x : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
      T x i = (1 - t) * x i + t * c i := by
    change (AffineEquiv.homothetyUnitsMulHom c u :
      (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)) x i = _
    rw [AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply]
    simp [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hTopen : T '' S ⊆ openSimplex (stdVertices n) := by
    rintro y ⟨x, hx, rfl⟩
    rw [mem_openSimplex_stdVertices_iff]
    constructor
    · intro i
      have h1 : 0 ≤ (1 - t) * x i := mul_nonneg (by linarith) (hx.1 i)
      have h2 : 0 < t * c i := mul_pos ht (hc.1 i)
      have h3 := hT_apply x i
      linarith
    · calc ∑ i, T x i = ∑ i, ((1 - t) * x i + t * c i) := by simp [hT_apply]
        _ = (1 - t) * ∑ i, x i + t * ∑ i, c i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by rw [hx.2, hc.2]; ring
  have hTS : T '' S ⊆ S := by
    intro y hy
    have hy' := hTopen hy
    rw [mem_openSimplex_stdVertices_iff] at hy'
    change (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1
    exact ⟨fun i => (hy'.1 i).le, hy'.2⟩
  have hHP : IsHPolytope (T '' S) :=
    (isHPolytope_stdSimplex (Fin (n + 2))).image_affineEquiv T
  have hPoly : IsPolyhedron (T '' S) := hHP.isPolyhedron
  have hTpl : IsPiecewiseAffineOn (T : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)) S :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope T.toAffineMap
      (isHPolytope_stdSimplex (Fin (n + 2)))
  have hTinj : InjOn (T : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)) S := T.injective.injOn
  have hTinv : IsPiecewiseAffineOn (Function.invFunOn T S) (T '' S) := by
    have hsymm : IsPiecewiseAffineOn (T.symm : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ))
        (T '' S) :=
      isPiecewiseAffineOn_of_affine_of_isHPolytope T.symm.toAffineMap hHP
    refine hsymm.congr ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [T.symm_apply_apply]
    exact T.injective (Function.invFunOn_eq ⟨x, hx, rfl⟩)
  have hg : IsPLHomeomorphOn T S (T '' S) :=
    ⟨hTinj.bijOn_image, hTpl, hTinv⟩
  have hq : IsPLHomeomorphOn q C S := hfS.symm
  have hfr' : IsPLHomeomorphOn f (T '' S) (f '' (T '' S)) :=
    hfS.restrict hPoly hTS
  have hp : IsPLHomeomorphOn p C (p '' C) := by
    have h2 := (hq.trans hg).trans hfr'
    simpa only [p, image_comp, hq.image_eq] using h2
  have hTdist (y : Fin (n + 2) → ℝ) (hy : y ∈ S) : dist (T y) y < η := by
    have hdiff : T y - y = t • (c - y) := by
      funext i
      simp only [hT_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    have hcy : ‖c - y‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs]
      simp only [Pi.sub_apply]
      have hc1 : c i ≤ 1 := by
        have hge : (1 : ℝ) ≤ (n : ℝ) + 2 := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        simpa [c, stdCenter] using inv_le_one_of_one_le₀ hge
      have hy1 : y i ≤ 1 := by
        have hle := Finset.single_le_sum (s := Finset.univ) (f := y)
          (fun j _ => hy.1 j) (Finset.mem_univ i)
        simpa [hy.2] using hle
      exact abs_le.mpr ⟨by linarith [hc.1 i, hy1], by linarith [hc1, hy.1 i]⟩
    calc t * ‖c - y‖ ≤ t * 1 := by gcongr
      _ = t := mul_one t
      _ < η := ht_eta
  refine ⟨p, hp, ?_, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    have hqx : q x ∈ S := hq.bijOn.mapsTo hx
    have hopen : T (q x) ∈ openSimplex (stdVertices n) := hTopen ⟨q x, hqx, rfl⟩
    have himg : f (T (q x)) ∈ f '' openSimplex (stdVertices n) := mem_image_of_mem f hopen
    rw [hfopen] at himg
    simpa only [p, Function.comp_apply] using himg
  · intro x hx
    have hqx : q x ∈ S := hq.bijOn.mapsTo hx
    have hfx : f (q x) = x := hfS.bijOn.invOn_invFunOn.2 hx
    have hTxS : T (q x) ∈ S := hTS ⟨q x, hqx, rfl⟩
    have hdist : dist (T (q x)) (q x) < η := hTdist (q x) hqx
    have hmain := hηdist (T (q x)) hTxS (q x) hqx hdist
    simp only [Function.comp_apply] at hmain
    rw [hfx] at hmain
    simpa only [p, Function.comp_apply] using hmain

end DifferentialGeometry.Topology.PiecewiseLinear

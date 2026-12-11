/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuan Liao
-/
module

public import DifferentialGeometry.Topology.Homeomorph.DisjointFamily
public import DifferentialGeometry.Topology.Manifold.FramedCornerSmoothing
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

section CornerBandSmoothing

open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

def cornerShear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, |p.1| + p.2)
  invFun p := (p.1, p.2 - |p.1|)
  left_inv p := by simp
  right_inv p := by
    refine Prod.ext (by rfl) ?_
    change |p.1| + (p.2 - |p.1|) = p.2
    ring
  continuous_toFun := continuous_fst.prodMk (continuous_fst.abs.add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst.abs)

theorem cornerShear_apply (p : ℝ × ℝ) : cornerShear p = (p.1, |p.1| + p.2) := rfl

theorem cornerShear_symm_apply (p : ℝ × ℝ) :
    cornerShear.symm p = (p.1, p.2 - |p.1|) := rfl

theorem isPLHomeomorphOn_cornerShear : IsPLHomeomorphOn cornerShear univ univ := by
  have hf : IsPiecewiseAffineOn (Prod.fst : ℝ × ℝ → ℝ) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ ℝ ℝ).toAffineMap isOpen_univ
  have hg : IsPiecewiseAffineOn (Prod.snd : ℝ × ℝ → ℝ) univ :=
    isPiecewiseAffineOn_of_affine (LinearMap.snd ℝ ℝ ℝ).toAffineMap isOpen_univ
  have hpl : IsPiecewiseAffineOn cornerShear univ := hf.prod_mk (hf.abs.add hg)
  have hinv : IsPiecewiseAffineOn cornerShear.symm univ :=
    IsPiecewiseAffineOn.symm (e := cornerShear.toOpenPartialHomeomorph) hpl
  have hbij : BijOn cornerShear univ univ :=
    ⟨mapsTo_univ _ _, cornerShear.injective.injOn, fun y _ =>
      ⟨cornerShear.symm y, mem_univ _, cornerShear.apply_symm_apply y⟩⟩
  refine ⟨hbij, hpl, hinv.congr fun y hy => ?_⟩
  apply cornerShear.injective
  exact (hbij.invOn_invFunOn.2 hy).trans (cornerShear.apply_symm_apply y).symm

theorem not_differentiableAt_cornerShear :
    ¬ DifferentiableAt ℝ cornerShear (0 : ℝ × ℝ) := by
  intro h
  have hp : DifferentiableAt ℝ (fun x : ℝ => (x, (0 : ℝ))) 0 :=
    differentiableAt_id.prodMk (differentiableAt_const 0)
  have ha : DifferentiableAt ℝ (fun x : ℝ => (cornerShear (x, 0)).2) 0 :=
    h.snd.comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 hp
  apply not_differentiableAt_abs_zero
  simpa only [Function.comp_def, cornerShear_apply, add_zero] using ha

theorem exists_isotopy_smoothing_cornerShear {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η / 8 ∧
      ∃ H : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
        Continuous (fun z : ℝ × (ℝ × ℝ) => H z.1 z.2) ∧
        Continuous (fun z : ℝ × (ℝ × ℝ) => (H z.1).symm z.2) ∧
        H 0 = Homeomorph.refl (ℝ × ℝ) ∧
        (∀ t, EqOn (H t) id (ball (0 : ℝ × ℝ) η)ᶜ ∧
          EqOn (H t).symm id (ball (0 : ℝ × ℝ) η)ᶜ) ∧
        (∀ t p, dist (H t p) p < η) ∧
        ∃ d : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
          (∀ p, d p = (p.1, Real.smoothAbs δ p.1 + p.2)) ∧
          (∀ p, |p.2| ≤ η / 8 → H 1 (cornerShear p) = d p) ∧
          (∀ A ⊆ {p : ℝ × ℝ | |p.2| ≤ η / 8}, H 1 '' (cornerShear '' A) = d '' A) ∧
          H 1 ≠ Homeomorph.refl (ℝ × ℝ) := by
  obtain ⟨δ, hδ, hδη, H, hH, hHi, hH0, hfix, hdist, d, hd, hframe, hne⟩ :=
    Manifold.exists_isotopy_smoothing_framed_corner hη
  refine ⟨δ, hδ, hδη, H, hH, hHi, hH0, hfix, hdist, d, hd,
    fun p hp => hframe p.1 p.2 hp, ?_, hne⟩
  intro A hA
  rw [image_image]
  apply image_congr
  intro p hp
  exact hframe p.1 p.2 (hA hp)

end DifferentialGeometry.Topology.PiecewiseLinear
end CornerBandSmoothing

section TriangleCornerSmoothing

open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def triangleAffineCycle : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toFun p := (1 - 3 * p.2 / 2 - p.1 / 2, 1 - p.2 / 2 + p.1 / 2)
  invFun p := (3 * p.2 / 2 - p.1 / 2 - 1, 1 - p.2 / 2 - p.1 / 2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  contMDiff_toFun := (show ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    (1 - 3 * p.2 / 2 - p.1 / 2, 1 - p.2 / 2 + p.1 / 2)) by fun_prop).contMDiff
  contMDiff_invFun := (show ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
    (3 * p.2 / 2 - p.1 / 2 - 1, 1 - p.2 / 2 - p.1 / 2)) by fun_prop).contMDiff

noncomputable def triangleVertexChart (i : Fin 3) : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) :=
  ![Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ∞,
    triangleAffineCycle, triangleAffineCycle.symm] i

theorem triangleVertexChart_apply (i : Fin 3) (p : ℝ × ℝ) :
    triangleVertexChart i p = ![p,
      (1 - 3 * p.2 / 2 - p.1 / 2, 1 - p.2 / 2 + p.1 / 2),
      (3 * p.2 / 2 - p.1 / 2 - 1, 1 - p.2 / 2 - p.1 / 2)] i := by
  fin_cases i <;> rfl

def standardTriangleBoundary : Set (ℝ × ℝ) :=
  {p | p.1 ≤ p.2 ∧ -p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
    (p.2 = p.1 ∨ p.2 = -p.1 ∨ p.2 = 1)}

theorem triangleVertexChart_mem_standardTriangleBoundary_iff (i : Fin 3) (p : ℝ × ℝ) :
    triangleVertexChart i p ∈ standardTriangleBoundary ↔ p ∈ standardTriangleBoundary := by
  rw [triangleVertexChart_apply]
  fin_cases i
  · rfl
  all_goals
    norm_num [standardTriangleBoundary]
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄ | h₄ | h₄⟩ <;>
      refine ⟨by linarith, by linarith, by linarith, ?_⟩
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
      exact Or.inr (Or.inr (by linarith))

theorem mem_standardTriangleBoundary_iff_of_snd_lt {p : ℝ × ℝ} (hp : p.2 < 1) :
    p ∈ standardTriangleBoundary ↔ p.2 = |p.1| := by
  change (p.1 ≤ p.2 ∧ -p.1 ≤ p.2 ∧ p.2 ≤ 1 ∧
    (p.2 = p.1 ∨ p.2 = -p.1 ∨ p.2 = 1)) ↔ p.2 = |p.1|
  rcases le_total 0 p.1 with hx | hx
  · rw [abs_of_nonneg hx]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄ | h₄ | h₄⟩ <;> linarith
    · intro h
      exact ⟨by linarith, by linarith, hp.le, Or.inl h⟩
  · rw [abs_of_nonpos hx]
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄ | h₄ | h₄⟩ <;> linarith
    · intro h
      exact ⟨by linarith, by linarith, hp.le, Or.inr (Or.inl h)⟩

theorem pairwise_disjoint_triangleVertexChart_preimage_ball {r : ℝ} (hr : r ≤ 1 / 4) :
    Pairwise fun i j : Fin 3 =>
      Disjoint (triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) r)
        (triangleVertexChart j ⁻¹' ball (0 : ℝ × ℝ) r) := by
  intro i j hij
  apply disjoint_left.mpr
  intro p hi hj
  have hi' : |(triangleVertexChart i p).1| < r ∧
      |(triangleVertexChart i p).2| < r := by
    simpa only [mem_preimage, mem_ball, dist_zero_right, Prod.norm_def,
      Real.norm_eq_abs, max_lt_iff] using hi
  have hj' : |(triangleVertexChart j p).1| < r ∧
      |(triangleVertexChart j p).2| < r := by
    simpa only [mem_preimage, mem_ball, dist_zero_right, Prod.norm_def,
      Real.norm_eq_abs, max_lt_iff] using hj
  obtain ⟨hix₁, hix₂⟩ := abs_lt.mp hi'.1
  obtain ⟨hiy₁, hiy₂⟩ := abs_lt.mp hi'.2
  obtain ⟨hjx₁, hjx₂⟩ := abs_lt.mp hj'.1
  obtain ⟨hjy₁, hjy₂⟩ := abs_lt.mp hj'.2
  fin_cases i <;> fin_cases j <;>
    norm_num [triangleVertexChart_apply] at * <;> linarith

theorem exists_isotopy_smoothing_triangle_corners {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 8) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η / 8 ∧
      ∃ G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
        Continuous (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) ∧
        Continuous (fun q : ℝ × (ℝ × ℝ) => (G q.1).symm q.2) ∧
        G 0 = Homeomorph.refl (ℝ × ℝ) ∧
        (∀ t, EqOn (G t) id
          (⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η)ᶜ ∧
          EqOn (G t).symm id
            (⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η)ᶜ) ∧
        ∃ d : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
          (∀ p, d p = (p.1, Real.smoothAbs δ p.1 + p.2)) ∧
          (∀ i : Fin 3, ∀ p : ℝ × ℝ, |p.2| ≤ η / 8 →
            cornerShear p ∈ ball (0 : ℝ × ℝ) (2 * η) →
            G 1 ((triangleVertexChart i).symm (cornerShear p)) =
              (triangleVertexChart i).symm (d p)) ∧
          (∀ i : Fin 3, MapsTo (G 1)
            (triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η))
            (triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η)) ∧
            MapsTo (G 1).symm
              (triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η))
              (triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η))) ∧
          ∀ i : Fin 3, ∀ p ∈ triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η),
            p ∈ standardTriangleBoundary →
            G 1 p = (triangleVertexChart i).symm (d ((triangleVertexChart i p).1, 0)) := by
  obtain ⟨δ, hδ, hδη, H, hH, hHi, hH0, hfix, _, d, hd, hframe, _, _⟩ :=
    exists_isotopy_smoothing_cornerShear hη
  let f (i : Fin 3) (t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    ((triangleVertexChart i).toHomeomorph.trans (H t)).trans
      (triangleVertexChart i).symm.toHomeomorph
  let U (i : Fin 3) : Set (ℝ × ℝ) :=
    triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η)
  have hf (i : Fin 3) : Continuous (fun q : ℝ × (ℝ × ℝ) => f i q.1 q.2) :=
    (triangleVertexChart i).symm.continuous.comp
      (hH.comp (continuous_fst.prodMk ((triangleVertexChart i).continuous.comp continuous_snd)))
  have hfi (i : Fin 3) : Continuous (fun q : ℝ × (ℝ × ℝ) => (f i q.1).symm q.2) :=
    (triangleVertexChart i).symm.continuous.comp
      (hHi.comp (continuous_fst.prodMk ((triangleVertexChart i).continuous.comp continuous_snd)))
  have hfsmall (i : Fin 3) (t : ℝ) {p : ℝ × ℝ}
      (hp : triangleVertexChart i p ∉ ball (0 : ℝ × ℝ) η) : f i t p = p := by
    change (triangleVertexChart i).symm (H t (triangleVertexChart i p)) = p
    rw [(hfix t).1 hp, id_eq, Diffeomorph.symm_apply_apply]
  have hffix (i : Fin 3) (t : ℝ) : EqOn (f i t) id (U i)ᶜ := by
    intro p hp
    exact hfsmall i t (fun h => hp (ball_subset_ball (by linarith : η ≤ 2 * η) h))
  obtain ⟨G, hG, hGi, hGF, hGfix, hGid⟩ :=
    Homeomorph.exists_gluing_family_of_pairwise_disjoint f U hf hfi hffix
      (pairwise_disjoint_triangleVertexChart_preimage_ball (by linarith))
  have hframeG (i : Fin 3) (p : ℝ × ℝ) (hu : |p.2| ≤ η / 8)
      (hp : cornerShear p ∈ ball (0 : ℝ × ℝ) (2 * η)) :
      G 1 ((triangleVertexChart i).symm (cornerShear p)) =
        (triangleVertexChart i).symm (d p) := by
    have hm : (triangleVertexChart i).symm (cornerShear p) ∈ U i := by
      change triangleVertexChart i ((triangleVertexChart i).symm (cornerShear p)) ∈
        ball (0 : ℝ × ℝ) (2 * η)
      rwa [Diffeomorph.apply_symm_apply]
    rw [hGF i 1 hm]
    change (triangleVertexChart i).symm
      (H 1 (triangleVertexChart i ((triangleVertexChart i).symm (cornerShear p)))) = _
    rw [Diffeomorph.apply_symm_apply, hframe p hu]
  have hfixed (t : ℝ) : EqOn (G t) id
      (⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η)ᶜ := by
    intro p hp
    by_cases hpU : p ∈ ⋃ i, U i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hpU
      rw [hGF i t hi]
      exact hfsmall i t (fun hi => hp (mem_iUnion.mpr ⟨i, hi⟩))
    · exact (hGfix t).1 hpU
  refine ⟨δ, hδ, hδη, G, hG, hGi, hGid 0 ?_, ?_, d, hd, hframeG, ?_, ?_⟩
  · intro i
    apply Homeomorph.ext
    intro p
    change (triangleVertexChart i).symm (H 0 (triangleVertexChart i p)) = p
    rw [hH0, Homeomorph.refl_apply, id_eq, Diffeomorph.symm_apply_apply]
  · intro t
    refine ⟨hfixed t, fun p hp => ?_⟩
    apply (G t).injective
    rw [(G t).apply_symm_apply, id_eq, hfixed t hp]
    rfl
  · intro i
    constructor
    · intro p hp
      by_contra hn
      have heq : f i 1 (G 1 p) = G 1 p := hffix i 1 hn
      have hpre : G 1 p = p := (f i 1).injective (heq.trans (hGF i 1 hp))
      exact hn (hpre.symm ▸ hp)
    · intro p hp
      have hx : (f i 1).symm p ∈ U i := by
        by_contra hn
        have hh := hffix i 1 hn
        rw [(f i 1).apply_symm_apply, id_eq] at hh
        exact hn (hh ▸ hp)
      have heq : G 1 ((f i 1).symm p) = p :=
        (hGF i 1 hx).trans ((f i 1).apply_symm_apply p)
      have hh := congrArg (G 1).symm heq
      rw [(G 1).symm_apply_apply] at hh
      exact hh ▸ hx
  · intro i p hp hB
    have hsmall : (triangleVertexChart i p).2 < 1 := by
      have hnorm := (norm_snd_le (triangleVertexChart i p)).trans_lt
        (show ‖triangleVertexChart i p‖ < 2 * η by
          simpa only [mem_preimage, mem_ball, dist_zero_right] using hp)
      have hle := le_abs_self (triangleVertexChart i p).2
      rw [Real.norm_eq_abs] at hnorm
      linarith
    have hgraph := (mem_standardTriangleBoundary_iff_of_snd_lt hsmall).mp
      ((triangleVertexChart_mem_standardTriangleBoundary_iff i p).mpr hB)
    have heq : cornerShear ((triangleVertexChart i p).1, 0) = triangleVertexChart i p := by
      apply Prod.ext
      · rfl
      · change |(triangleVertexChart i p).1| + 0 = (triangleVertexChart i p).2
        rw [add_zero, hgraph]
    have hh := hframeG i ((triangleVertexChart i p).1, 0)
      (by simp only [abs_zero]; positivity) (heq.symm ▸ hp)
    rwa [heq, Diffeomorph.symm_apply_apply] at hh

theorem exists_triangleVertexChart_snd_eq_one {p : ℝ × ℝ}
    (hp : p ∈ standardTriangleBoundary) (hn : ∀ i : Fin 3, triangleVertexChart i p ≠ 0) :
    ∃ i : Fin 3, (triangleVertexChart i p).2 = 1 ∧ |(triangleVertexChart i p).1| < 1 := by
  have hleft : p ≠ (-1, 1) := by
    intro h
    apply hn 1
    rw [h, triangleVertexChart_apply]
    norm_num
  have hright : p ≠ (1, 1) := by
    intro h
    apply hn 2
    change (3 * p.2 / 2 - p.1 / 2 - 1, 1 - p.2 / 2 - p.1 / 2) = 0
    rw [h]
    norm_num
  have hzero : p ≠ (0, 0) := hn 0
  obtain ⟨h₁, h₂, h₃, h₄ | h₄ | h₄⟩ := hp
  · have hx : 0 < p.1 := by
      by_contra h
      have he : p = (0, 0) := Prod.ext (by linarith) (by linarith)
      exact hzero he
    have hx' : p.1 < 1 := by
      by_contra h
      exact hright (Prod.ext (by linarith) (by linarith))
    refine ⟨1, ?_, ?_⟩ <;> rw [triangleVertexChart_apply] <;> norm_num
    · linarith
    · rw [abs_lt]
      constructor <;> linarith
  · have hx : p.1 < 0 := by
      by_contra h
      exact hzero (Prod.ext (by linarith) (by linarith))
    have hx' : -1 < p.1 := by
      by_contra h
      exact hleft (Prod.ext (by linarith) (by linarith))
    refine ⟨2, ?_, ?_⟩
    · change 1 - p.2 / 2 - p.1 / 2 = 1
      linarith
    · change |3 * p.2 / 2 - p.1 / 2 - 1| < 1
      rw [abs_lt]
      constructor <;> linarith
  · refine ⟨0, h₄, ?_⟩
    change |p.1| < 1
    rw [abs_lt]
    constructor
    · by_contra h
      exact hleft (Prod.ext (by linarith) h₄)
    · by_contra h
      exact hright (Prod.ext (by linarith) h₄)

theorem exists_isotopy_smoothing_triangle_boundary {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 8) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η / 8 ∧
      ∃ G : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
        Continuous (fun q : ℝ × (ℝ × ℝ) => G q.1 q.2) ∧
        Continuous (fun q : ℝ × (ℝ × ℝ) => (G q.1).symm q.2) ∧
        G 0 = Homeomorph.refl (ℝ × ℝ) ∧
        (∀ t, EqOn (G t) id
          (⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η)ᶜ ∧
          EqOn (G t).symm id
            (⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η)ᶜ) ∧
        ∃ d : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ),
          (∀ p, d p = (p.1, Real.smoothAbs δ p.1 + p.2)) ∧
          (∀ i : Fin 3, ∀ p : ℝ × ℝ, |p.2| ≤ η / 8 →
            cornerShear p ∈ ball (0 : ℝ × ℝ) (2 * η) →
            G 1 ((triangleVertexChart i).symm (cornerShear p)) =
              (triangleVertexChart i).symm (d p)) ∧
          ∀ p ∈ G 1 '' standardTriangleBoundary,
            ∃ e : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ), ∃ V : Set (ℝ × ℝ),
              IsOpen V ∧ p ∈ V ∧
              ∀ q ∈ V, (q ∈ G 1 '' standardTriangleBoundary ↔ (e q).2 = 0) := by
  obtain ⟨δ, hδ, hδη, G, hG, hGi, hG0, hfix, d, hd, hframe, hmaps, hboundary⟩ :=
    exists_isotopy_smoothing_triangle_corners hη hηsmall
  refine ⟨δ, hδ, hδη, G, hG, hGi, hG0, hfix, d, hd, hframe, ?_⟩
  let U (i : Fin 3) : Set (ℝ × ℝ) :=
    triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) (2 * η)
  let F : Set (ℝ × ℝ) :=
    ⋃ i : Fin 3, triangleVertexChart i ⁻¹' closedBall (0 : ℝ × ℝ) η
  have hF : IsClosed F := isClosed_iUnion_of_finite fun i =>
    isClosed_closedBall.preimage (triangleVertexChart i).continuous
  have hfixF (q : ℝ × ℝ) (hq : q ∉ F) :
      G 1 q = q ∧ (G 1).symm q = q := by
    have hout : q ∉ ⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hq (mem_iUnion.mpr ⟨i, ball_subset_closedBall hi⟩)
    exact ⟨(hfix 1).1 hout, (hfix 1).2 hout⟩
  intro p hp
  by_cases hpU : p ∈ ⋃ i, U i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hpU
    refine ⟨(triangleVertexChart i).trans d.symm, U i,
      isOpen_ball.preimage (triangleVertexChart i).continuous, hi, ?_⟩
    intro q hq
    change q ∈ G 1 '' standardTriangleBoundary ↔
      (d.symm (triangleVertexChart i q)).2 = 0
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxU : x ∈ U i := by
        simpa only [Homeomorph.symm_apply_apply] using (hmaps i).2 hq
      rw [hboundary i x hxU hx, Diffeomorph.apply_symm_apply,
        Diffeomorph.symm_apply_apply]
    · intro hz
      let x := (d.symm (triangleVertexChart i q)).1
      have hxd : (triangleVertexChart i q).1 = x := by
        have hh := congrArg Prod.fst (hd (d.symm (triangleVertexChart i q)))
        rwa [Diffeomorph.apply_symm_apply] at hh
      have hx : |x| < 2 * η := by
        rw [← hxd]
        exact (norm_fst_le (triangleVertexChart i q)).trans_lt (by
          simpa only [U, mem_preimage, mem_ball, dist_zero_right] using hq)
      have hxball : cornerShear (x, 0) ∈ ball (0 : ℝ × ℝ) (2 * η) := by
        simpa only [cornerShear_apply, add_zero, mem_ball, dist_zero_right,
          Prod.norm_def, Real.norm_eq_abs, abs_abs, max_self] using hx
      have hxB : cornerShear (x, 0) ∈ standardTriangleBoundary := by
        apply (mem_standardTriangleBoundary_iff_of_snd_lt (by
          change |x| + 0 < 1
          linarith)).mpr
        exact add_zero _
      have heq : (x, 0) = d.symm (triangleVertexChart i q) := Prod.ext rfl hz.symm
      refine ⟨(triangleVertexChart i).symm (cornerShear (x, 0)), ?_, ?_⟩
      · apply (triangleVertexChart_mem_standardTriangleBoundary_iff i _).mp
        rwa [Diffeomorph.apply_symm_apply]
      · rw [hframe i (x, 0) (by simp only [abs_zero]; positivity) hxball,
          heq, Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply]
  · have hpF : p ∉ F := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hpU (mem_iUnion.mpr ⟨i, closedBall_subset_ball (by linarith : η < 2 * η) hi⟩)
    have hpB : p ∈ standardTriangleBoundary := by
      obtain ⟨x, hx, hxp⟩ := hp
      have hh := congrArg (G 1).symm hxp
      rw [(G 1).symm_apply_apply, (hfixF p hpF).2] at hh
      exact hh ▸ hx
    have hn (i : Fin 3) : triangleVertexChart i p ≠ 0 := by
      intro hi
      apply hpU
      refine mem_iUnion.mpr ⟨i, ?_⟩
      change triangleVertexChart i p ∈ ball (0 : ℝ × ℝ) (2 * η)
      rw [hi, mem_ball, dist_self]
      positivity
    obtain ⟨i, hi, hi'⟩ := exists_triangleVertexChart_snd_eq_one hpB hn
    let a : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := Diffeomorph.graphShear
      (show ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) from contDiff_const) contDiff_zero_fun
    let V : Set (ℝ × ℝ) := Fᶜ ∩
      {q | |(triangleVertexChart i q).1| < (triangleVertexChart i q).2}
    refine ⟨(triangleVertexChart i).trans a, V, hF.isOpen_compl.inter
      (isOpen_lt (triangleVertexChart i).continuous.fst.abs
        (triangleVertexChart i).continuous.snd), ⟨hpF, by
          change |(triangleVertexChart i p).1| < (triangleVertexChart i p).2
          rwa [hi]⟩, ?_⟩
    intro q hq
    have hqB : q ∈ G 1 '' standardTriangleBoundary ↔ q ∈ standardTriangleBoundary := by
      constructor
      · rintro ⟨x, hx, hxq⟩
        have hh := congrArg (G 1).symm hxq
        rw [(G 1).symm_apply_apply, (hfixF q hq.1).2] at hh
        exact hh ▸ hx
      · intro h
        exact ⟨q, h, (hfixF q hq.1).1⟩
    rw [hqB, ← triangleVertexChart_mem_standardTriangleBoundary_iff i q]
    change triangleVertexChart i q ∈ standardTriangleBoundary ↔
      (a (triangleVertexChart i q)).2 = 0
    rw [show (a (triangleVertexChart i q)).2 = (triangleVertexChart i q).2 - 1 by
      dsimp only [a]
      rw [Diffeomorph.graphShear_apply, add_zero], sub_eq_zero]
    have hstrict : |(triangleVertexChart i q).1| < (triangleVertexChart i q).2 := hq.2
    have hx := le_abs_self (triangleVertexChart i q).1
    have hnx := neg_le_abs (triangleVertexChart i q).1
    constructor
    · rintro ⟨_, _, _, h | h | h⟩ <;> linarith
    · intro h
      exact ⟨by linarith, by linarith, h.le, Or.inr (Or.inr h)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end TriangleCornerSmoothing

open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem standardTriangleBoundary_eq_image :
    standardTriangleBoundary =
      (fun p : Fin 3 → ℝ => (p 2 - p 1, p 1 + p 2)) '' stdSimplexBoundary 2 := by
  apply Subset.antisymm
  · intro p hp
    let w : Fin 3 → ℝ := ![1 - p.2, (p.2 - p.1) / 2, (p.2 + p.1) / 2]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
    refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> norm_num [w] <;> linarith
    · change ∑ i, w i = 1
      rw [Fin.sum_univ_three]
      change (1 - p.2) + (p.2 - p.1) / 2 + (p.2 + p.1) / 2 = 1
      ring
    · rcases h₄ with h | h | h
      · refine ⟨1, ?_⟩
        change (p.2 - p.1) / 2 = 0
        rw [h, sub_self, zero_div]
      · refine ⟨2, ?_⟩
        change (p.2 + p.1) / 2 = 0
        rw [h, neg_add_cancel, zero_div]
      · refine ⟨0, ?_⟩
        change 1 - p.2 = 0
        rw [h, sub_self]
    · change ((p.2 + p.1) / 2 - (p.2 - p.1) / 2,
        (p.2 - p.1) / 2 + (p.2 + p.1) / 2) = p
      apply Prod.ext <;> dsimp <;> ring
  · rintro _ ⟨w, ⟨hw, i, hi⟩, rfl⟩
    have h₀ := hw.1 0
    have h₁ := hw.1 1
    have h₂ := hw.1 2
    have hsum : w 0 + w 1 + w 2 = 1 := by
      have hh : (∑ i : Fin 3, w i) = 1 := hw.2
      rwa [Fin.sum_univ_three] at hh
    change w 2 - w 1 ≤ w 1 + w 2 ∧ -(w 2 - w 1) ≤ w 1 + w 2 ∧
      w 1 + w 2 ≤ 1 ∧ (w 1 + w 2 = w 2 - w 1 ∨
        w 1 + w 2 = -(w 2 - w 1) ∨ w 1 + w 2 = 1)
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    fin_cases i
    · change w 0 = 0 at hi
      exact Or.inr (Or.inr (by linarith))
    · change w 1 = 0 at hi
      exact Or.inl (by linarith)
    · change w 2 = 0 at hi
      exact Or.inr (Or.inl (by linarith))

theorem exists_isotopy_smoothing_triangle_annulus {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 8) :
    ∃ δ : ℝ, 0 < δ ∧ δ < η / 8 ∧
      ∃ K : ℝ → ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ),
        Continuous (fun q : ℝ × ((ℝ × ℝ) × ℝ) => K q.1 q.2) ∧
        Continuous (fun q : ℝ × ((ℝ × ℝ) × ℝ) => (K q.1).symm q.2) ∧
        K 0 = Homeomorph.refl ((ℝ × ℝ) × ℝ) ∧
        (∀ t p, (K t p).2 = p.2) ∧
        (∀ t, EqOn (K t) id
          ((⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η) ×ˢ
            ball (1 / 2 : ℝ) 1)ᶜ) ∧
        (∃ J : Set ((ℝ × ℝ) × ℝ), IsCompact J ∧
          ∀ t, EqOn (K t) id Jᶜ ∧ EqOn (K t).symm id Jᶜ) ∧
        ∃ d : Fin 3 → ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ),
          (∀ i p, d i p =
            ((triangleVertexChart i).symm
              (p.1.1, Real.smoothAbs δ p.1.1 + p.1.2), p.2)) ∧
          (∀ i : Fin 3, ∀ p : ℝ × ℝ, ∀ z ∈ Icc (0 : ℝ) 1,
            |p.2| ≤ η / 8 → cornerShear p ∈ ball (0 : ℝ × ℝ) (2 * η) →
            K 1 ((triangleVertexChart i).symm (cornerShear p), z) = d i (p, z)) ∧
          ∀ p ∈ K 1 '' (standardTriangleBoundary ×ˢ Icc (0 : ℝ) 1),
            ∃ e : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ),
              (∀ q, (e q).2 = q.2) ∧ ∃ V : Set ((ℝ × ℝ) × ℝ),
                IsOpen V ∧ p ∈ V ∧ ∀ q ∈ V,
                  (q ∈ K 1 '' (standardTriangleBoundary ×ˢ Icc (0 : ℝ) 1) ↔
                    (e q).1.2 = 0 ∧ (e q).2 ∈ Icc (0 : ℝ) 1) := by
  obtain ⟨δ, hδ, hδη, G, hG, hGi, hG0, hfix, d, hd, hframe, hcharts⟩ :=
    exists_isotopy_smoothing_triangle_boundary hη hηsmall
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hK : Continuous (fun q : ℝ × ((ℝ × ℝ) × ℝ) =>
      (G (q.1 * b q.2.2) q.2.1, q.2.2)) :=
    (hG.comp ((continuous_fst.mul (b.continuous.comp continuous_snd.snd)).prodMk
      continuous_snd.fst)).prodMk continuous_snd.snd
  have hKi : Continuous (fun q : ℝ × ((ℝ × ℝ) × ℝ) =>
      ((G (q.1 * b q.2.2)).symm q.2.1, q.2.2)) :=
    (hGi.comp ((continuous_fst.mul (b.continuous.comp continuous_snd.snd)).prodMk
      continuous_snd.fst)).prodMk continuous_snd.snd
  let K (t : ℝ) : ((ℝ × ℝ) × ℝ) ≃ₜ ((ℝ × ℝ) × ℝ) :=
    { toFun := fun p => (G (t * b p.2) p.1, p.2)
      invFun := fun p => ((G (t * b p.2)).symm p.1, p.2)
      left_inv := fun _ => by simp only [Homeomorph.symm_apply_apply]
      right_inv := fun _ => by simp only [Homeomorph.apply_symm_apply]
      continuous_toFun := hK.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hKi.comp (continuous_const.prodMk continuous_id) }
  have hb (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : b z = 1 := by
    apply b.one_of_mem_closedBall
    change dist z (1 / 2) ≤ 1 / 2
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hz.1, hz.2]
  have hformula (p : ℝ × ℝ) (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      K 1 (p, z) = (G 1 p, z) := by
    change (G (1 * b z) p, z) = _
    rw [hb z hz, one_mul]
  have hfixed (t : ℝ) : EqOn (K t) id
      ((⋃ i : Fin 3, triangleVertexChart i ⁻¹' ball (0 : ℝ × ℝ) η) ×ˢ
        ball (1 / 2 : ℝ) 1)ᶜ := by
    intro p hp
    change (G (t * b p.2) p.1, p.2) = p
    by_cases hz : p.2 ∈ ball (1 / 2 : ℝ) 1
    · rw [(hfix _).1 (fun hx => hp ⟨hx, hz⟩)]
      rfl
    · have hzero : b p.2 = 0 := b.zero_of_le_dist (le_of_not_gt hz)
      rw [hzero, mul_zero, hG0]
      rfl
  let J : Set ((ℝ × ℝ) × ℝ) :=
    (⋃ i : Fin 3, triangleVertexChart i ⁻¹' closedBall (0 : ℝ × ℝ) η) ×ˢ
      closedBall (1 / 2 : ℝ) 1
  have hJ : IsCompact J := (isCompact_iUnion fun i =>
    (triangleVertexChart i).toHomeomorph.isCompact_preimage.mpr
      (isCompact_closedBall (0 : ℝ × ℝ) η)).prod (isCompact_closedBall (1 / 2 : ℝ) 1)
  have hJfix (t : ℝ) : EqOn (K t) id Jᶜ := by
    apply (hfixed t).mono
    apply compl_subset_compl.mpr
    rintro p ⟨hp, hz⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact ⟨mem_iUnion.mpr ⟨i, ball_subset_closedBall hi⟩, ball_subset_closedBall hz⟩
  let d₃ (i : Fin 3) : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ) :=
    { toEquiv := (d.trans (triangleVertexChart i).symm).toEquiv.prodCongr (Equiv.refl ℝ)
      contMDiff_toFun := (((d.trans (triangleVertexChart i).symm).contDiff.comp
        contDiff_fst).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := (((d.trans (triangleVertexChart i).symm).symm.contDiff.comp
        contDiff_fst).prodMk contDiff_snd).contMDiff }
  have himage (q : (ℝ × ℝ) × ℝ) :
      q ∈ K 1 '' (standardTriangleBoundary ×ˢ Icc (0 : ℝ) 1) ↔
        q.1 ∈ G 1 '' standardTriangleBoundary ∧ q.2 ∈ Icc (0 : ℝ) 1 := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hformula x.1 x.2 hx.2]
      exact ⟨⟨x.1, hx.1, rfl⟩, hx.2⟩
    · rintro ⟨⟨x, hx, hxeq⟩, hz⟩
      exact ⟨(x, q.2), ⟨hx, hz⟩, by rw [hformula x q.2 hz, hxeq]⟩
  refine ⟨δ, hδ, hδη, K, hK, hKi, ?_, fun _ _ => rfl, hfixed,
    ⟨J, hJ, ?_⟩, d₃, ?_, ?_, ?_⟩
  · apply Homeomorph.ext
    intro p
    change (G (0 * b p.2) p.1, p.2) = p
    rw [zero_mul, hG0]
    rfl
  · intro t
    refine ⟨hJfix t, fun p hp => ?_⟩
    apply (K t).injective
    rw [(K t).apply_symm_apply, id_eq, hJfix t hp]
    rfl
  · intro i p
    change ((triangleVertexChart i).symm (d p.1), p.2) = _
    rw [hd]
  · intro i p z hz hu hp
    rw [hformula _ z hz, hframe i p hu hp]
    rfl
  · intro p hp
    obtain ⟨e, V, hV, hpV, he⟩ := hcharts p.1 ((himage p).mp hp).1
    let e₃ : ((ℝ × ℝ) × ℝ) ≃ₘ[ℝ] ((ℝ × ℝ) × ℝ) :=
      { toEquiv := e.toEquiv.prodCongr (Equiv.refl ℝ)
        contMDiff_toFun := ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
        contMDiff_invFun := ((e.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
    refine ⟨e₃, fun _ => rfl, Prod.fst ⁻¹' V, hV.preimage continuous_fst, hpV, ?_⟩
    intro q hq
    exact (himage q).trans (and_congr_left (fun _ => he q.1 hq))

end DifferentialGeometry.Topology.PiecewiseLinear

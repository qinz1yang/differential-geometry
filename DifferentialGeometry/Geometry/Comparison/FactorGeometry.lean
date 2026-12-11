module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Metric.L2Product
public import DifferentialGeometry.Geometry.Comparison.GlobalOneDimensionalModels
public import DifferentialGeometry.Geometry.Comparison.OneDimensionalRecognition

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

theorem l2_product_fst_eq_of_dist_add_eq (e : X ≃ᵢ WithLp 2 (E × Y))
    {u : E} {a b z : X} (ha : (e a).fst = u) (hb : (e b).fst = u)
    (hz : dist a z + dist z b = dist a b) : (e z).fst = u := by
  have hrep (w : X) (hw : (e w).fst = u) :
      e w = WithLp.toLp 2 (u, (e w).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext hw rfl
  have hd : dist (e a) (e z) + dist (e z) (e b) = dist (e a) (e b) := by
    simpa only [e.dist_eq] using hz
  rw [hrep a ha, hrep b hb, (WithLp.isometry_prodMk_left u).dist_eq (e a).snd (e b).snd] at hd
  exact WithLp.fst_eq_of_dist_add_eq u (e a).snd (e b).snd (e z) hd

theorem exists_segment_l2_product_factor (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E)
    (hsegments : ∀ a b : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t)
    (a b : Y) : ∃ f : Icc (0 : ℝ) 1 → Y,
      Continuous f ∧ f ⟨0, by norm_num⟩ = a ∧ f ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (f s) (f t) = dist a b * dist s t := by
  let g : Y → X := fun y => e.symm (WithLp.toLp 2 (u, y))
  have hg : Isometry g := e.symm.isometry.comp (WithLp.isometry_prodMk_left u)
  obtain ⟨f, hf, hzero, hone, hd⟩ := hsegments (g a) (g b)
  have hfst (t : Icc (0 : ℝ) 1) : (e (f t)).fst = u := by
    apply e.l2_product_fst_eq_of_dist_add_eq (a := g a) (b := g b) (by simp [g]) (by simp [g])
    have h₁ := hd ⟨0, by norm_num⟩ t
    have h₂ := hd t ⟨1, by norm_num⟩
    rw [hzero] at h₁
    rw [hone] at h₂
    simp only [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg,
      abs_of_nonneg t.property.1] at h₁
    simp only [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr t.property.2),
      neg_sub] at h₂
    linarith
  have hrep (t : Icc (0 : ℝ) 1) : e (f t) = WithLp.toLp 2 (u, (e (f t)).snd) := by
    apply (WithLp.equiv 2 _).injective
    exact Prod.ext (hfst t) rfl
  refine ⟨fun t => (e (f t)).snd,
    (WithLp.continuous_snd 2 E Y).comp (e.continuous.comp hf), ?_, ?_, ?_⟩
  · change (e (f ⟨0, by norm_num⟩)).snd = a
    rw [hzero]
    simp [g]
  · change (e (f ⟨1, by norm_num⟩)).snd = b
    rw [hone]
    simp [g]
  · intro s t
    have h := e.dist_eq (f s) (f t)
    rw [hrep s, hrep t, (WithLp.isometry_prodMk_left u).dist_eq (e (f s)).snd (e (f t)).snd,
      hd, hg.dist_eq] at h
    exact h

theorem dimH_l2_product_factor_le (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E) :
    dimH (univ : Set Y) ≤ dimH (univ : Set X) := by
  have hi := e.symm.isometry.comp (WithLp.isometry_prodMk_left (Y := Y) u)
  rw [← hi.dimH_image]
  exact dimH_mono (subset_univ _)

theorem euclidean_rank_le_dimH {k : ℕ}
    (e : X ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)) (y : Y) :
    (k : ENNReal) ≤ dimH (univ : Set X) := by
  have hi := e.symm.isometry.comp
    (WithLp.isometry_prodMk_right (E := EuclideanSpace ℝ (Fin k)) y)
  have hdim := hi.dimH_image (univ : Set (EuclideanSpace ℝ (Fin k)))
  rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin] at hdim
  rw [← hdim]
  exact dimH_mono (subset_univ _)

end IsometryEquiv

namespace DifferentialGeometry.Geometry.Comparison

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem fourPointComparison.of_isometry {κ : ℝ} (h : fourPointComparison κ (univ : Set X))
    {f : Y → X} (hf : Isometry f) : fourPointComparison κ (univ : Set Y) := by
  intro p hp a ha b hb c hc hap hbp hcp
  have hh := h (f p) (mem_univ _) (f a) (mem_univ _) (f b) (mem_univ _) (f c) (mem_univ _)
    (fun he => hap (hf.injective he)) (fun he => hbp (hf.injective he))
    (fun he => hcp (hf.injective he))
  simpa only [hf.dist_eq] using hh

theorem fourPointComparison_l2_product_factor {E : Type*} [MetricSpace E] {κ : ℝ}
    (h : fourPointComparison κ (univ : Set X))
    (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E) : fourPointComparison κ (univ : Set Y) :=
  h.of_isometry (e.symm.isometry.comp (WithLp.isometry_prodMk_left u))

end DifferentialGeometry.Geometry.Comparison

section

set_option autoImplicit false

open Set Metric

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

theorem exists_product_model_of_dimH_factor_le_one [CompleteSpace X]
    (e : X ≃ᵢ WithLp 2 (E × Y))
    (hsegments : ∀ x y : X, ∃ f : unitInterval → X,
      Continuous f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : DifferentialGeometry.Geometry.Comparison.fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set Y) ≤ 1) (p : X) :
    (∃ F : X ≃ᵢ E, ∀ x, F x = (e x).fst) ∨
    (∃ F : X ≃ᵢ WithLp 2 (E × ℝ), (F p).snd = 0 ∧ ∀ x, (F x).fst = (e x).fst) ∨
    (∃ a : ℝ, 0 ≤ a ∧ ∃ F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)),
      ((F p).snd : ℝ) = a ∧ ∀ x, (F x).fst = (e x).fst) ∨
    (∃ L : ℝ, 0 < L ∧ ∃ a ∈ Icc (0 : ℝ) L,
      ∃ F : X ≃ᵢ WithLp 2 (E × Icc (0 : ℝ) L),
        ((F p).snd : ℝ) = a ∧ ∀ x, (F x).fst = (e x).fst) ∨
    (∃ L : ℝ, 0 < L ∧ ∃ F : X ≃ᵢ WithLp 2 (E × AddCircle L),
      (F p).snd = 0 ∧ ∀ x, (F x).fst = (e x).fst) := by
  let := e.completeSpace_l2_product_factor (e p).fst
  rcases DifferentialGeometry.Geometry.Comparison.exists_pointed_one_dimensional_model
      (arbitrarily_short_curves_of_metric_segments
        (e.exists_segment_l2_product_factor (e p).fst hsegments))
      (DifferentialGeometry.Geometry.Comparison.fourPointComparison_l2_product_factor hcomp e (e p).fst) hdim (e p).snd with
    ⟨φ, _⟩ | ⟨φ, hφ⟩ | ⟨a, ha, φ, hφ⟩ | ⟨L, hL, a, ha, φ, hφ⟩ | ⟨L, hL, φ, hφ⟩
  · let F : X ≃ᵢ E :=
      (e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)).trans
        (withLpProdUnique 2 E (EuclideanSpace ℝ (Fin 0)))
    exact Or.inl ⟨F, fun _ => rfl⟩
  · let F : X ≃ᵢ WithLp 2 (E × ℝ) :=
      e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)
    exact Or.inr (Or.inl ⟨F, hφ, fun _ => rfl⟩)
  · let F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)) :=
      e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)
    exact Or.inr (Or.inr (Or.inl ⟨a, ha, F, hφ, fun _ => rfl⟩))
  · let F : X ≃ᵢ WithLp 2 (E × Icc (0 : ℝ) L) :=
      e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨L, hL, a, ha, F, hφ, fun _ => rfl⟩)))
  · let F : X ≃ᵢ WithLp 2 (E × AddCircle L) :=
      e.trans (withLpProdCongr 2 (IsometryEquiv.refl E) φ)
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨L, hL, F, hφ, fun _ => rfl⟩)))

end IsometryEquiv

end

section

set_option autoImplicit false

open Set Metric

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

theorem singleton_or_pointed_interval_charts_l2_product_factor [CompleteSpace X] [Nonempty Y]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (u : E)
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : DifferentialGeometry.Geometry.Comparison.fourPointComparison 0 (univ : Set X)) (hdim : dimH (univ : Set Y) ≤ 1) :
    Nonempty (Y ≃ᵢ PUnit) ∨ ∀ p : Y, ∃ r : ℝ, ∃ hr : 0 < r,
      (∃ e : Ioo (-r) r ≃ᵢ ball p r, (e ⟨0, by constructor <;> linarith⟩ : Y) = p) ∨
      (∃ e : Ico (0 : ℝ) r ≃ᵢ ball p r, (e ⟨0, le_rfl, hr⟩ : Y) = p) := by
  let := e.completeSpace_l2_product_factor u
  exact DifferentialGeometry.Geometry.Comparison.singleton_or_pointed_interval_charts_of_dimH_le_one
    (e.exists_segment_l2_product_factor u hsegments)
    (DifferentialGeometry.Geometry.Comparison.fourPointComparison_l2_product_factor hcomp e u) hdim

end IsometryEquiv

end

section

set_option autoImplicit false

open Set Metric

namespace IsometryEquiv

variable {X E Y : Type*} [MetricSpace X] [MetricSpace E] [MetricSpace Y]

private noncomputable def factorIsometryEquivOfFstEq {Z : Type*} [MetricSpace Z]
    (e : X ≃ᵢ WithLp 2 (E × Y)) (F : X ≃ᵢ WithLp 2 (E × Z)) (p : X)
    (hF : ∀ x, (F x).fst = (e x).fst) : Y ≃ᵢ Z := by
  let u := (e p).fst
  let g : {x : X // (e x).fst = u} ≃ᵢ {x : X // (F x).fst = u} :=
    { toFun := fun x => ⟨x.1, by rw [hF x.1]; exact x.2⟩
      invFun := fun x => ⟨x.1, by rw [← hF x.1]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      isometry_toFun := fun _ _ => rfl }
  exact (e.l2ProductSlice u).trans (g.trans (F.l2ProductSlice u).symm)

theorem exists_line_or_ray_product_of_noncompact_factor [CompleteSpace X]
    (e : X ≃ᵢ WithLp 2 (E × Y))
    (hsegments : ∀ x y : X, ∃ f : Icc (0 : ℝ) 1 → X,
      Continuous f ∧ f ⟨0, by norm_num⟩ = x ∧ f ⟨1, by norm_num⟩ = y ∧
      ∀ s t, dist (f s) (f t) = dist x y * dist s t)
    (hcomp : DifferentialGeometry.Geometry.Comparison.fourPointComparison 0 (univ : Set X))
    (hdim : dimH (univ : Set Y) ≤ 1) (hnot : ¬ IsCompact (univ : Set Y)) (p : X) :
    (∃ F : X ≃ᵢ WithLp 2 (E × ℝ), (F p).snd = 0 ∧ ∀ x, (F x).fst = (e x).fst) ∨
    (∃ a : ℝ, 0 ≤ a ∧ ∃ F : X ≃ᵢ WithLp 2 (E × Ici (0 : ℝ)),
      ((F p).snd : ℝ) = a ∧ ∀ x, (F x).fst = (e x).fst) := by
  rcases e.exists_product_model_of_dimH_factor_le_one hsegments hcomp hdim p with
    ⟨F, hF⟩ | ⟨F, hF0, hF⟩ | ⟨a, ha, F, hFa, hF⟩ |
      ⟨L, hL, a, ha, F, hFa, hF⟩ | ⟨L, hL, F, hF0, hF⟩
  · let F' : X ≃ᵢ WithLp 2 (E × EuclideanSpace ℝ (Fin 0)) :=
      F.trans (withLpProdUnique 2 E (EuclideanSpace ℝ (Fin 0))).symm
    have hF' : ∀ x, (F' x).fst = (e x).fst := by
      intro x
      simp only [F', IsometryEquiv.trans_apply,
        IsometryEquiv.withLpProdUnique_symm_apply, WithLp.toLp_fst]
      exact hF x
    have hY : Y ≃ᵢ EuclideanSpace ℝ (Fin 0) := factorIsometryEquivOfFstEq e F' p hF'
    have hc : IsCompact (univ : Set Y) := by
      let : CompactSpace Y := hY.symm.toHomeomorph.compactSpace
      exact isCompact_univ
    exact absurd hc hnot
  · exact Or.inl ⟨F, hF0, hF⟩
  · exact Or.inr ⟨a, ha, F, hFa, hF⟩
  · have hY : Y ≃ᵢ Icc (0 : ℝ) L := factorIsometryEquivOfFstEq e F p hF
    have hc : IsCompact (univ : Set Y) := by
      let : CompactSpace Y := hY.symm.toHomeomorph.compactSpace
      exact isCompact_univ
    exact absurd hc hnot
  · let : Fact (0 < L) := ⟨hL⟩
    have hY : Y ≃ᵢ AddCircle L := factorIsometryEquivOfFstEq e F p hF
    have hc : IsCompact (univ : Set Y) := by
      let : CompactSpace Y := hY.symm.toHomeomorph.compactSpace
      exact isCompact_univ
    exact absurd hc hnot

end IsometryEquiv

end

module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarHeight
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspFirstExit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}

theorem NearlyCuspidalBoundary.not_mem_image_of_mem_component
    (B : NearlyCuspidalBoundary W g K δ) {i j : Fin B.count} (hij : i ≠ j) {y : W.Carrier}
    (hy : y ∈ B.component j) : y ∉ (B.collar i).toFun '' cuspDomain := by
  rintro ⟨p, hp, rfl⟩
  have hbd : (B.collar i).toFun p ∈ W.model.boundary W.Carrier := by
    rw [← B.covers]
    exact mem_iUnion.mpr ⟨j, hy⟩
  have hz : p.2.val 0 = 0 := ((B.collar i).boundary_preimage hp).mp hbd
  have hpi : (B.collar i).toFun p ∈ B.component i := by
    refine (Set.ext_iff.mp (B.collar i).boundary_image _).mp ⟨p.1, ?_⟩
    change (B.collar i).toFun (p.1, halfZero) = (B.collar i).toFun p
    rw [← cusp_eq_halfZero_of_height_eq_zero hz]
  exact (Set.disjoint_left.mp (B.disjoint hij)) hpi hy

theorem NearlyCuspidalBoundary.one_le_edist_of_disjoint_collar_images (B : NearlyCuspidalBoundary W g K δ)
    (hδ : δ ≤ 1 / 2) {i j : Fin B.count}
    (hdisj : Disjoint ((B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92})
      ((B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92}))
    {x y : W.Carrier} (hx : x ∈ (B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2})
    (hy : y ∈ (B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92}) :
    ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  obtain ⟨p, hp, rfl⟩ := hx
  have hp' : p.2.val 0 ≤ 181 / 2 := hp
  have hy' : y ∉ (B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92} :=
    fun h => Set.disjoint_left.mp hdisj h hy
  have h := (B.collar i).ofReal_le_riemannianEDistOf_of_not_mem_image_height_lt
    (h := 92) (by norm_num [cuspDepth]) (by linarith) hy'
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h
  have hs : 7 / 10 ≤ Real.sqrt (1 - δ) := by
    rw [show (7 / 10 : ℝ) = Real.sqrt ((7 / 10) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith

theorem NearlyCuspidalBoundary.disjoint_sublevels_and_one_le_edist_of_disjoint_collar_images (B : NearlyCuspidalBoundary W g K δ) (hδ : δ ≤ 1 / 2)
    {i j : Fin B.count}
    (hdisj : Disjoint ((B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92})
      ((B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 < 92}))
    {Fi Fj : W.Carrier → ℝ}
    (hFi : ∀ y, Fi y ≤ 90 → y ∈ (B.collar i).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2})
    (hFj : ∀ y, Fj y ≤ 90 → y ∈ (B.collar j).toFun '' {p : CuspHalfSpace | p.2.val 0 ≤ 181 / 2}) :
    Disjoint {x | Fi x ≤ 90} {y | Fj y ≤ 90} ∧
      ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
  have hsep : ∀ x y, Fi x ≤ 90 → Fj y ≤ 90 → ENNReal.ofReal 1 ≤ riemannianEDistOf g x y := by
    intro x y hx hy
    obtain ⟨q, hq, rfl⟩ := hFj y hy
    have hq' : q.2.val 0 ≤ 181 / 2 := hq
    exact B.one_le_edist_of_disjoint_collar_images hδ hdisj (hFi x hx) ⟨q, (by linarith : q.2.val 0 < 92), rfl⟩
  refine ⟨Set.disjoint_left.mpr fun x hx hx' => ?_, hsep⟩
  have h := hsep x x hx hx'
  rw [riemannianEDistOf_self] at h
  have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal 1 := by norm_num
  exact absurd (h1.trans_le h) (lt_irrefl 0)

theorem CuspEmbedding.sublevel_subset {X : Set W.Carrier} (e : CuspEmbedding W g K δ X)
    (hK : 1 ≤ K) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 1000) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) :
    ∃ (η F : W.Carrier → ℝ) (a : ℝ) (har : a < 90), ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ContMDiff W.model 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 → |η (e.toFun p) - p.2.val 0| < ε) ∧
      (∀ y, F y ≤ 90 → ∃ p ∈ cuspDomain, e.toFun p = y ∧ p.2.val 0 ≤ 90 + ε) ∧
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) {x : W.Carrier // F x ≤ 90},
        letI := cs
        IsManifold (𝓡∂ 3) ∞ {x : W.Carrier // F x ≤ 90} ∧
        (∀ y : {x : W.Carrier // F x ≤ 90}, (𝓡∂ 3).IsBoundaryPoint y ↔
          (y.1 ∈ X ∨ F y.1 = 90)) ∧
        haveI : Fact (a < 90) := ⟨har⟩
        ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc a 90)
            {x : W.Carrier // F x ≤ 90} ∞,
          (∀ p, F (D p).1 = p.2.1) ∧ ∀ p, (D p).1 ∈ X ↔ p.2.1 = a := by
  obtain ⟨η, F, a, har, hη, hF, hb, -, hchar, cs, hman, -, hbd, D, hD⟩ :=
    e.exists_smooth_height_and_sublevel_diffeomorph_with_c2_bounds hK hδ0 hδ hε hε1
  refine ⟨η, F, a, har, hη, hF, fun p hp h2 h98 => (hb p hp h2 h98).1, ?_, cs, hman, hbd, D, hD⟩
  intro y hy
  obtain ⟨p, hp, rfl, hcase⟩ := (hchar y).mp hy
  refine ⟨p, hp, rfl, ?_⟩
  rcases hcase with h2 | ⟨h98, hη90⟩
  · linarith
  · rcases le_or_gt (p.2.val 0) 2 with h2 | h2
    · linarith
    · have h := (hb p hp h2.le h98).1
      linarith [(abs_lt.mp h).1]

end DifferentialGeometry.Geometry.Collapse

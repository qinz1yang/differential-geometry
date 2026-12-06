/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.BallDensity
public import DifferentialGeometry.Topology.PiecewiseLinear.DiskUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.PolytopeSection
public import DifferentialGeometry.Topology.PiecewiseLinear.Product
public import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
public import DifferentialGeometry.Topology.PlanarJordan.GraphApproximation

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def planePoint (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

theorem planePoint_apply_zero (x y : ℝ) : planePoint x y 0 = x := rfl

theorem planePoint_apply_one (x y : ℝ) : planePoint x y 1 = y := rfl

def graphRegion (a : ℝ → ℝ) (s t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 1 ∈ Icc s t ∧ 0 ≤ w 0 ∧ w 0 ≤ a (w 1)}

def graphArc (a : ℝ → ℝ) (s t : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {w | w 1 ∈ Icc s t ∧ w 0 = a (w 1)}

theorem coordPair_apply (w : EuclideanSpace ℝ (Fin 2)) :
    (((EuclideanSpace.projₗ (0 : Fin 2)).prod
      (EuclideanSpace.projₗ (1 : Fin 2))).toAffineMap) w = (w 0, w 1) := rfl

theorem isHPolytope_coordBox (b c s t : ℝ) :
    IsHPolytope {w : EuclideanSpace ℝ (Fin 2) | w 0 ∈ Icc b c ∧ w 1 ∈ Icc s t} := by
  have hP : IsHPolytope
      ((((EuclideanSpace.projₗ (0 : Fin 2)).prod
        (EuclideanSpace.projₗ (1 : Fin 2))).toAffineMap) ⁻¹' (Icc b c ×ˢ Icc s t)) := by
    refine ((isHPolytope_Icc (a := b) (b := c)).prod
      (isHPolytope_Icc (a := s) (b := t))).preimage_affineMap_of_injective _ ?_
    intro w v h
    rw [coordPair_apply, coordPair_apply, Prod.mk.injEq] at h
    refine PiLp.ext ?_
    rw [Fin.forall_fin_two]
    exact ⟨h.1, h.2⟩
  convert hP using 1
  ext w
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem isHPolytope_graphRegion_of_affineOn {a : ℝ → ℝ} {s t p q : ℝ}
    (haff : ∀ v ∈ Icc s t, a v = p * v + q) : IsHPolytope (graphRegion a s t) := by
  have hcut := (isHPolytope_coordBox 0 (max (p * s + q) (p * t + q)) s t).inter_affine_le
    (LinearMap.toAffineMap (EuclideanSpace.projₗ (0 : Fin 2) -
      p • EuclideanSpace.projₗ (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)) q
  convert hcut using 1
  ext w
  constructor
  · rintro ⟨⟨hs, ht⟩, h0, h1⟩
    rw [haff (w 1) ⟨hs, ht⟩] at h1
    refine ⟨⟨⟨h0, ?_⟩, hs, ht⟩, ?_⟩
    · rcases le_or_gt 0 p with hp | hp
      · have hmul : 0 ≤ p * (t - w 1) := mul_nonneg hp (by linarith)
        exact le_trans (by linarith) (le_max_right _ _)
      · have hmul : 0 ≤ (-p) * (w 1 - s) := mul_nonneg (by linarith) (by linarith)
        exact le_trans (by linarith) (le_max_left _ _)
    · change w 0 - p * w 1 ≤ q
      linarith
  · rintro ⟨⟨⟨h0, -⟩, hs, ht⟩, hc⟩
    have hc' : w 0 - p * w 1 ≤ q := hc
    refine ⟨⟨hs, ht⟩, h0, ?_⟩
    rw [haff (w 1) ⟨hs, ht⟩]
    linarith

theorem isOpen_openGraphRegion (s t p q : ℝ) :
    IsOpen {w : EuclideanSpace ℝ (Fin 2) | s < w 1 ∧ w 1 < t ∧ 0 < w 0 ∧ w 0 < p * w 1 + q} := by
  have hc0 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun w : EuclideanSpace ℝ (Fin 2) => w 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const hc1).inter ((isOpen_lt hc1 continuous_const).inter
    ((isOpen_lt continuous_const hc0).inter
      (isOpen_lt hc0 ((continuous_const.mul hc1).add continuous_const))))

theorem interior_graphRegion_nonempty {a : ℝ → ℝ} {s t p q u : ℝ}
    (haff : ∀ v ∈ Icc s t, a v = p * v + q) (hu : u ∈ Ioo s t) (hau : 0 < a u) :
    (interior (graphRegion a s t)).Nonempty := by
  have hau' : a u = p * u + q := haff u ⟨hu.1.le, hu.2.le⟩
  refine ⟨planePoint (a u / 2) u, interior_maximal ?_ (isOpen_openGraphRegion s t p q) ?_⟩
  · rintro w ⟨h1, h2, h3, h4⟩
    refine ⟨⟨h1.le, h2.le⟩, h3.le, ?_⟩
    rw [haff (w 1) ⟨h1.le, h2.le⟩]
    exact h4.le
  · refine ⟨hu.1, hu.2, ?_, ?_⟩
    · change (0 : ℝ) < a u / 2
      linarith
    · change a u / 2 < p * u + q
      linarith

theorem isPLBall_two_graphRegion_of_affineOn {a : ℝ → ℝ} {s t p q u : ℝ}
    (haff : ∀ v ∈ Icc s t, a v = p * v + q) (hu : u ∈ Ioo s t) (hau : 0 < a u) :
    IsPLBall 2 (graphRegion a s t) := by
  have h := (isHPolytope_graphRegion_of_affineOn haff).isPLBall
    (interior_graphRegion_nonempty haff hu hau)
  rwa [finrank_euclideanSpace_fin] at h

theorem forall_add_single_mem_of_mem_interior {C : Set (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ interior C) (i : Fin 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, |δ| < ε → w + PiLp.single 2 i δ ∈ C := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
  refine ⟨ε, hε, fun δ hδ => interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single]
  simpa using hδ

theorem notMem_interior_of_forall_le {C : Set (EuclideanSpace ℝ (Fin 2))} {i : Fin 2} {r : ℝ}
    (hC : ∀ x ∈ C, x i ≤ r) {w : EuclideanSpace ℝ (Fin 2)} (hw : r ≤ w i) : w ∉ interior C := by
  intro hmem
  obtain ⟨ε, hε, hall⟩ := forall_add_single_mem_of_mem_interior hmem i
  have h := hC _ (hall (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith))
  rw [PiLp.add_apply, PiLp.single_eq_same] at h
  linarith

theorem notMem_interior_of_forall_ge {C : Set (EuclideanSpace ℝ (Fin 2))} {i : Fin 2} {r : ℝ}
    (hC : ∀ x ∈ C, r ≤ x i) {w : EuclideanSpace ℝ (Fin 2)} (hw : w i ≤ r) : w ∉ interior C := by
  intro hmem
  obtain ⟨ε, hε, hall⟩ := forall_add_single_mem_of_mem_interior hmem i
  have h := hC _ (hall (-(ε / 2)) (by rw [abs_of_neg (by linarith)]; linarith))
  rw [PiLp.add_apply, PiLp.single_eq_same] at h
  linarith

theorem union_graphRegion {a : ℝ → ℝ} {s t v : ℝ} (hst : s ≤ t) (htv : t ≤ v) :
    graphRegion a s t ∪ graphRegion a t v = graphRegion a s v := by
  ext w
  constructor
  · rintro (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
    · exact ⟨⟨h1, h2.trans htv⟩, h3, h4⟩
    · exact ⟨⟨hst.trans h1, h2⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    rcases le_or_gt (w 1) t with h | h
    · exact Or.inl ⟨⟨h1, h⟩, h3, h4⟩
    · exact Or.inr ⟨⟨h.le, h2⟩, h3, h4⟩

theorem inter_graphRegion {a : ℝ → ℝ} {s t v : ℝ} (hst : s ≤ t) (htv : t ≤ v) (hat : 0 < a t) :
    graphRegion a s t ∩ graphRegion a t v =
      segment ℝ (planePoint 0 t) (planePoint (a t) t) := by
  ext w
  constructor
  · rintro ⟨⟨⟨-, ht1⟩, h0, h1⟩, ⟨⟨ht2, -⟩, -, -⟩⟩
    have hw1 : w 1 = t := le_antisymm ht1 ht2
    rw [hw1] at h1
    refine ⟨1 - w 0 / a t, w 0 / a t, ?_, ?_, by ring, ?_⟩
    · have : w 0 / a t ≤ 1 := (div_le_one hat).mpr h1
      linarith
    · exact div_nonneg h0 hat.le
    · refine PiLp.ext ?_
      rw [Fin.forall_fin_two]
      constructor
      · change (1 - w 0 / a t) * (0 : ℝ) + w 0 / a t * a t = w 0
        field_simp
        ring
      · change (1 - w 0 / a t) * t + w 0 / a t * t = w 1
        rw [hw1]
        ring
  · rintro ⟨α, β, hα, hβ, hαβ, heq⟩
    have h0 : w 0 = β * a t := by
      rw [← heq]
      change α * (0 : ℝ) + β * a t = β * a t
      ring
    have h1 : w 1 = t := by
      rw [← heq]
      change α * t + β * t = t
      rw [← add_mul, hαβ, one_mul]
    have hβ1 : β ≤ 1 := by linarith
    have hle : w 0 ≤ a t := by
      rw [h0]
      nlinarith
    exact ⟨⟨⟨h1 ▸ hst, h1.le⟩, h0 ▸ mul_nonneg hβ hat.le, by rw [h1]; exact hle⟩,
      ⟨⟨h1.ge, h1 ▸ htv⟩, h0 ▸ mul_nonneg hβ hat.le, by rw [h1]; exact hle⟩⟩

theorem isPLBall_two_graphRegion_union {a : ℝ → ℝ} {s t v : ℝ} (hst : s ≤ t) (htv : t ≤ v)
    (hat : 0 < a t) (hC : IsPLBall 2 (graphRegion a s t))
    (hD : IsPLBall 2 (graphRegion a t v)) : IsPLBall 2 (graphRegion a s v) := by
  have hne : planePoint 0 t ≠ planePoint (a t) t := by
    intro h
    have h' := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h
    rw [planePoint_apply_zero, planePoint_apply_zero] at h'
    exact absurd h'.symm (ne_of_gt hat)
  have hI : IsPLBall 1 (graphRegion a s t ∩ graphRegion a t v) := by
    rw [inter_graphRegion hst htv hat]
    exact isPLBall_segment hne
  have hIC : graphRegion a s t ∩ graphRegion a t v ⊆ frontier (graphRegion a s t) := by
    rintro w ⟨hw1, hw2⟩
    exact (mem_frontier_iff_notMem_interior hw1).mpr
      (notMem_interior_of_forall_le (fun x hx => by exact hx.1.2) hw2.1.1)
  have hID : graphRegion a s t ∩ graphRegion a t v ⊆ frontier (graphRegion a t v) := by
    rintro w ⟨hw1, hw2⟩
    exact (mem_frontier_iff_notMem_interior hw2).mpr
      (notMem_interior_of_forall_ge (fun x hx => by exact hx.1.1) hw1.1.2)
  rw [← union_graphRegion hst htv]
  exact (isPLBall_union_and_finite_frontier_inter hC hD hI hIC hID).1

theorem lt_of_subdivision {N : ℕ} {σ : ℕ → ℝ} (hσ : ∀ k ≤ N, σ k < σ (k + 1)) :
    σ 0 < σ (N + 1) := by
  induction N with
  | zero => exact hσ 0 le_rfl
  | succ n ih => exact lt_trans (ih fun k hk => hσ k (by omega)) (hσ (n + 1) le_rfl)

theorem isPLBall_two_graphRegion_of_subdivision {N : ℕ} {σ : ℕ → ℝ} {a : ℝ → ℝ}
    (hσ : ∀ k ≤ N, σ k < σ (k + 1))
    (haff : ∀ k ≤ N, ∃ p q : ℝ, ∀ u ∈ Icc (σ k) (σ (k + 1)), a u = p * u + q)
    (hpos : ∀ u ∈ Ioo (σ 0) (σ (N + 1)), 0 < a u) :
    IsPLBall 2 (graphRegion a (σ 0) (σ (N + 1))) := by
  induction N with
  | zero =>
    obtain ⟨p, q, hpq⟩ := haff 0 le_rfl
    have hlt : σ 0 < σ (0 + 1) := hσ 0 le_rfl
    exact isPLBall_two_graphRegion_of_affineOn (u := (σ 0 + σ (0 + 1)) / 2) hpq
      ⟨by linarith, by linarith⟩ (hpos _ ⟨by linarith, by linarith⟩)
  | succ n ih =>
    have hmid : σ 0 < σ (n + 1) := lt_of_subdivision fun k hk => hσ k (by omega)
    have hlast : σ (n + 1) < σ (n + 1 + 1) := hσ (n + 1) le_rfl
    have hIH : IsPLBall 2 (graphRegion a (σ 0) (σ (n + 1))) :=
      ih (fun k hk => hσ k (by omega)) (fun k hk => haff k (by omega))
        fun u hu => hpos u ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨p, q, hpq⟩ := haff (n + 1) le_rfl
    have hD : IsPLBall 2 (graphRegion a (σ (n + 1)) (σ (n + 1 + 1))) :=
      isPLBall_two_graphRegion_of_affineOn (u := (σ (n + 1) + σ (n + 1 + 1)) / 2) hpq
        ⟨by linarith, by linarith⟩ (hpos _ ⟨by linarith, by linarith⟩)
    exact isPLBall_two_graphRegion_union hmid.le hlast.le (hpos _ ⟨hmid, hlast⟩) hIH hD

theorem IsPLBall.closure_inside_frontier {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsPLBall 2 C) : closure (Schoenflies.inside (frontier C)) = C :=
  PlanarJordan.closure_inside_frontier_eq_of_isCompact hC.isPolyhedron.isCompact
    (isJordanCurve_of_isPLSphere_one hC.isPLSphere_frontier) hC.interior_nonempty

theorem isPLBall_two_and_closure_inside_frontier_graphRegion {N : ℕ} {σ : ℕ → ℝ} {a : ℝ → ℝ}
    (hσ0 : σ 0 = 0) (hσN : σ (N + 1) = 1) (hσ : ∀ k ≤ N, σ k < σ (k + 1))
    (haff : ∀ k ≤ N, ∃ p q : ℝ, ∀ u ∈ Icc (σ k) (σ (k + 1)), a u = p * u + q)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < a u) :
    IsPLBall 2 (graphRegion a 0 1) ∧
      closure (Schoenflies.inside (frontier (graphRegion a 0 1))) = graphRegion a 0 1 := by
  have hball : IsPLBall 2 (graphRegion a 0 1) := by
    have h := isPLBall_two_graphRegion_of_subdivision hσ haff (by rw [hσ0, hσN]; exact hpos)
    rwa [hσ0, hσN] at h
  exact ⟨hball, hball.closure_inside_frontier⟩

theorem continuousOn_of_subdivision {N : ℕ} {σ : ℕ → ℝ} {a : ℝ → ℝ}
    (hσ : ∀ k ≤ N, σ k < σ (k + 1))
    (haff : ∀ k ≤ N, ∃ p q : ℝ, ∀ u ∈ Icc (σ k) (σ (k + 1)), a u = p * u + q) :
    ContinuousOn a (Icc (σ 0) (σ (N + 1))) := by
  induction N with
  | zero =>
    obtain ⟨p, q, hpq⟩ := haff 0 le_rfl
    exact ContinuousOn.congr
      ((continuous_const.mul continuous_id').add continuous_const).continuousOn hpq
  | succ n ih =>
    have hIH := ih (fun k hk => hσ k (by omega)) fun k hk => haff k (by omega)
    obtain ⟨p, q, hpq⟩ := haff (n + 1) le_rfl
    have hlast : ContinuousOn a (Icc (σ (n + 1)) (σ (n + 1 + 1))) :=
      ContinuousOn.congr
        ((continuous_const.mul continuous_id').add continuous_const).continuousOn hpq
    rw [← Icc_union_Icc_eq_Icc (lt_of_subdivision fun k hk => hσ k (by omega)).le
      (hσ (n + 1) le_rfl).le]
    exact hIH.union_of_isClosed hlast isClosed_Icc isClosed_Icc

theorem mem_interior_graphRegion {a : ℝ → ℝ} {s t : ℝ} (hcont : ContinuousOn a (Icc s t))
    {w : EuclideanSpace ℝ (Fin 2)} (hw1 : w 1 ∈ Ioo s t) (hw0 : 0 < w 0)
    (hlt : w 0 < a (w 1)) : w ∈ interior (graphRegion a s t) := by
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hIcc : Icc s t ∈ 𝓝 (w 1) :=
    mem_nhds_iff.mpr ⟨Ioo s t, Ioo_subset_Icc_self, isOpen_Ioo, hw1⟩
  have hA : ContinuousAt (fun x : EuclideanSpace ℝ (Fin 2) => a (x 1)) w :=
    ContinuousAt.comp (g := a) (f := fun x : EuclideanSpace ℝ (Fin 2) => (x 1 : ℝ))
      (hcont.continuousAt hIcc) hc1.continuousAt
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [(isOpen_lt continuous_const hc1).mem_nhds hw1.1,
    (isOpen_lt hc1 continuous_const).mem_nhds hw1.2,
    (isOpen_lt continuous_const hc0).mem_nhds hw0,
    hc0.continuousAt.eventually_lt hA hlt] with x hx1 hx2 hx3 hx4
  exact ⟨⟨hx1.le, hx2.le⟩, hx3.le, hx4.le⟩

theorem eq_zero_or_eq_of_notMem_interior_graphRegion {a : ℝ → ℝ} {s t : ℝ}
    (hcont : ContinuousOn a (Icc s t)) (has : a s ≤ 0) (hat : a t ≤ 0)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ graphRegion a s t)
    (hwi : w ∉ interior (graphRegion a s t)) : w 0 = 0 ∨ w 0 = a (w 1) := by
  by_contra hcon
  have hne0 : w 0 ≠ 0 := fun h => hcon (Or.inl h)
  have hnea : w 0 ≠ a (w 1) := fun h => hcon (Or.inr h)
  obtain ⟨⟨hs, ht⟩, h0, h1⟩ := hw
  have hpos : 0 < w 0 := lt_of_le_of_ne h0 (Ne.symm hne0)
  have hlt : w 0 < a (w 1) := lt_of_le_of_ne h1 hnea
  have hnes : w 1 ≠ s := by
    intro h
    rw [h] at hlt
    linarith
  have hnet : w 1 ≠ t := by
    intro h
    rw [h] at hlt
    linarith
  exact hwi (mem_interior_graphRegion hcont
    ⟨lt_of_le_of_ne hs (Ne.symm hnes), lt_of_le_of_ne ht hnet⟩ hpos hlt)

theorem frontier_graphRegion_subset {a : ℝ → ℝ} {s t : ℝ}
    (hclosed : IsClosed (graphRegion a s t)) (hcont : ContinuousOn a (Icc s t))
    (has : a s ≤ 0) (hat : a t ≤ 0) :
    frontier (graphRegion a s t) ⊆ {w : EuclideanSpace ℝ (Fin 2) | w 0 = 0} ∪ graphArc a s t := by
  intro w hw
  have hwR : w ∈ graphRegion a s t := hclosed.frontier_subset hw
  rcases eq_zero_or_eq_of_notMem_interior_graphRegion hcont has hat hwR
    ((mem_frontier_iff_notMem_interior hwR).mp hw) with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hwR.1, h⟩

end DifferentialGeometry.Topology.PiecewiseLinear


section

open Set Schoenflies
open DifferentialGeometry.Topology.PiecewiseLinear DifferentialGeometry.Topology.PlanarJordan
open scoped Graph

namespace Graph

theorem isPolyhedron_image_pointSet
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (f : Plane → Plane) (hpoly : ∀ d ∈ E(G), IsPolyhedron (f '' edgeArc drawing d)) :
    IsPolyhedron (f '' pointSet G drawing) := by
  have hV : IsPolyhedron (f '' V(G)) := by
    have hsingle : IsPolyhedron (⋃ v : V(G), ({f v} : Set Plane)) :=
      IsPolyhedron.iUnion fun v => (isHPolytope_singleton (f v)).isPolyhedron
    convert hsingle using 1
    ext x
    simp
  rw [pointSet, image_union, image_iUnion₂]
  apply hV.union
  have hE : IsPolyhedron (⋃ d : E(G), f '' edgeArc drawing d) :=
    IsPolyhedron.iUnion fun d => hpoly d d.2
  simpa only [iUnion_subtype] using hE

theorem IsDrawing.exists_homeomorph_isPolyhedron_image_dist_lt
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U)
    {ε : Plane → ℝ}
    (hε : ∀ K : Set Plane, IsCompact K → K ⊆ U → ∃ c > 0, ∀ x ∈ K, c ≤ ε x) :
    ∃ e : Plane ≃ₜ Plane, IsPolyhedron (e '' pointSet G drawing) ∧
      (∀ d ∈ E(G), IsPLBall 1 (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x ∈ U, dist (e x) x < ε x := by
  obtain ⟨e, hpoly, hfixV, hfixU, hdist⟩ := h.exists_homeomorph_polygonal_edges_dist_lt hU hGU hε
  have hball (d : β) (hd : d ∈ E(G)) : IsPLBall 1 (e '' edgeArc drawing d) :=
    isPLBall_one_of_isArcBetween_of_isPolygonal
      (isArcBetween_image e (h.edge_isArcBetween (h.edge_param hd).2.2)) (hpoly d hd)
  exact ⟨e, isPolyhedron_image_pointSet e (fun d hd => (hball d hd).isPolyhedron),
    hball, hfixV, hfixU, hdist⟩

theorem IsDrawing.exists_homeomorph_isPolyhedron_image_dist_lt_of_continuous
    {β : Type*} {G : Graph Plane β} {drawing : β → ℝ → Plane} [G.Finite]
    (h : IsDrawing G drawing) {ε : Plane → ℝ} (hε : Continuous ε) (hεpos : ∀ x, 0 < ε x)
    {U : Set Plane} (hU : IsOpen U) (hGU : pointSet G drawing ⊆ U) :
    ∃ e : Plane ≃ₜ Plane, IsPolyhedron (e '' pointSet G drawing) ∧
      (∀ d ∈ E(G), IsPLBall 1 (e '' edgeArc drawing d)) ∧
      EqOn e id V(G) ∧ EqOn e id Uᶜ ∧ ∀ x, dist (e x) x < ε x := by
  obtain ⟨e, hpoly, hball, hfixV, hfixU, hdist⟩ :=
    h.exists_homeomorph_isPolyhedron_image_dist_lt hU hGU
      (fun K hK _ => hK.exists_forall_le' hε.continuousOn (fun x _ => hεpos x))
  refine ⟨e, hpoly, hball, hfixV, hfixU, fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact hdist x hx
  · rw [hfixU hx, id_eq, dist_self]
    exact hεpos x

end Graph

end

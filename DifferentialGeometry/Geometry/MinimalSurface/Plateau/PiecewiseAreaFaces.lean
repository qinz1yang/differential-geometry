/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PiecewiseAreaEstimate
public import DifferentialGeometry.Analysis.Integration.Measure.DisjointUnion
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import DifferentialGeometry.Topology.PiecewiseLinear.NullSkeleton

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal ENNReal Manifold

namespace DifferentialGeometry.Geometry

section Faces

theorem volume_convexHull_inter_eq_zero {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    {s t : Finset ℂ} (hs : s ∈ T.faces) (ht : t ∈ T.faces) (hcs : s.card = 3)
    (hct : t.card = 3) (hne : s ≠ t) :
    volume (convexHull ℝ (s : Set ℂ) ∩ convexHull ℝ (t : Set ℂ)) = 0 := by
  have hs_card : s.card = 3 := hcs
  have ht_card : t.card = 3 := hct
  simpa [hs_card, ht_card] using
    _root_.Geometry.SimplicialComplex.volume_convexHull_inter_eq_zero
      (μ := volume) (K := T) hs ht hne

theorem aedisjoint_openFace {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    {s t : Finset ℂ} (hs : s ∈ T.faces) (ht : t ∈ T.faces) (hcs : s.card = 3)
    (hct : t.card = 3) (hne : s ≠ t) :
    AEDisjoint volume (openFace s) (openFace t) := by
  have hs_card : s.card = 3 := hcs
  have ht_card : t.card = 3 := hct
  have hmain : volume (openFace s ∩ openFace t) = 0 :=
    measure_mono_null (inter_subset_inter (sdiff_subset.trans interior_subset)
      (sdiff_subset.trans interior_subset))
      (_root_.Geometry.SimplicialComplex.volume_convexHull_inter_eq_zero
        (μ := volume) (K := T) hs ht hne)
  simpa [AEDisjoint, openFace, hs_card, ht_card] using hmain

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem sum_faces_area_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    {κ : Type*} [Fintype κ] (face : κ → Finset ℂ)
    (hface : ∀ k, face k ∈ T.faces ∧ (face k).card = 3) (hfinj : Function.Injective face) :
    ∑ k, riemannianArea g u (α '' openFace (face k)) ≤
      riemannianArea g u (closedBall 0 1) := by
  obtain ⟨K, hK⟩ := hprep.alpha_lip
  obtain ⟨Φ, hΦ, heΦ⟩ := hK.extend_finite_dimension (E' := ℂ)
  have hτS (k : κ) : openFace (face k) ⊆ T.space :=
    openFace_subset_space (hface k).1
  have hBsub (k : κ) : α '' openFace (face k) ⊆ closedBall 0 1 :=
    (hprep.alpha_bij.mapsTo.mono_left (hτS k)).image_subset
  have hBm (k : κ) : MeasurableSet (α '' openFace (face k)) :=
    MeasurableSet.image_of_continuousOn_injOn (β := ℂ) (s := openFace (face k)) (f := α)
      (isOpen_openFace (face k)).measurableSet
      (hK.continuousOn.mono (hτS k)) (hprep.alpha_bij.injOn.mono (hτS k))
  have hd : Pairwise (fun i j => AEDisjoint volume (α '' openFace (face i))
      (α '' openFace (face j))) := by
    intro i j hij
    have hnull := aedisjoint_openFace (hface i).1 (hface j).1 (hface i).2 (hface j).2
      (hfinj.ne hij)
    have himg : volume (α '' (openFace (face i) ∩ openFace (face j))) = 0 := by
      rw [(heΦ.mono (inter_subset_left.trans (hτS i))).image_eq]
      exact DifferentialGeometry.Analysis.volume_image_eq_zero_of_lipschitz hΦ hnull
    refine measure_mono_null ?_ himg
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have : b = a := hprep.alpha_bij.injOn (hτS j hb) (hτS i ha) hab
    exact ⟨a, ⟨ha, this ▸ hb⟩, rfl⟩
  have : IsFiniteMeasure (volume.restrict (closedBall (0 : ℂ) 1)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne
  have hint : IntegrableOn (riemannianAreaDensity g u) (closedBall 0 1) :=
    integrableOn_riemannianAreaDensity_of_lipschitz g hu _
  simpa only [riemannianArea] using
    Finset.sum_setIntegral_le_setIntegral_of_pairwise_aedisjoint (μ := volume)
      (f := riemannianAreaDensity g u) (s := fun k => α '' openFace (face k))
      (B := closedBall 0 1) hint (fun x => riemannianAreaDensity_nonneg g u x) hBm hBsub hd

end Faces

section Algebra

theorem caps_area_le_two {κ : Type*} [Fintype κ] (mp mm a : κ → ℝ) {Xp Xm B : ℝ}
    (hmult : ∀ k, mp k + mm k ≤ 2) (ha : ∀ k, 0 ≤ a k) (hsum : ∑ k, a k ≤ B)
    (hp : Xp = ∑ k, mp k * a k) (hm : Xm = ∑ k, mm k * a k) : Xp + Xm ≤ 2 * B := by
  have h1 : Xp + Xm = ∑ k, (mp k + mm k) * a k := by
    rw [hp, hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (add_mul _ _ _).symm
  rw [h1]
  calc ∑ k, (mp k + mm k) * a k ≤ ∑ k, 2 * a k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hmult k) (ha k)
    _ = 2 * ∑ k, a k := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * B := mul_le_mul_of_nonneg_left hsum zero_le_two

theorem caps_multiplicity_extremal {κ : Type*} [Fintype κ] (mp mm a : κ → ℝ) {Xp Xm B : ℝ}
    (hmult : ∀ k, mp k + mm k ≤ 2) (ha : ∀ k, 0 ≤ a k) (hsum : ∑ k, a k ≤ B)
    (hp : Xp = ∑ k, mp k * a k) (hm : Xm = ∑ k, mm k * a k) (heq : Xp + Xm = 2 * B) :
    ∑ k, a k = B ∧ ∀ k, 0 < a k → mp k + mm k = 2 := by
  have h1 : Xp + Xm = ∑ k, (mp k + mm k) * a k := by
    rw [hp, hm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (add_mul _ _ _).symm
  have h2 : ∑ k, (2 - (mp k + mm k)) * a k = 2 * ∑ k, a k - (Xp + Xm) := by
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => sub_mul _ _ _
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ (2 - (mp k + mm k)) * a k := fun k _ =>
    mul_nonneg (sub_nonneg.mpr (hmult k)) (ha k)
  have hS : ∑ k, a k = B := by
    have h0 : 0 ≤ 2 * (∑ k, a k) - 2 * B := by
      rw [← heq]
      exact h2 ▸ Finset.sum_nonneg hnn
    have hB : B ≤ ∑ k, a k := by linarith only [h0]
    exact le_antisymm hsum hB
  refine ⟨hS, fun k hk => ?_⟩
  have hz : ∑ k, (2 - (mp k + mm k)) * a k = 0 := by
    rw [h2, heq, hS]
    exact sub_self _
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz k (Finset.mem_univ k)
  rcases mul_eq_zero.mp this with h | h
  · linarith only [h]
  · exact absurd h hk.ne'

end Algebra

section Hcaps

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem caps_diskArea_le_two (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h) {C : ℝ≥0}
    (hf : ∀ x y : closedDisk, riemannianEDistOf g (f x) (f y) ≤ (C : ℝ≥0∞) * edist x y)
    {κ : Type*} [Fintype κ] (face : κ → Finset ℂ)
    (hface : ∀ k, face k ∈ T.faces ∧ (face k).card = 3) (hfinj : Function.Injective face)
    {ap am : closedDisk → M} (mp mm : κ → ℝ) (hmult : ∀ k, mp k + mm k ≤ 2)
    (hp : riemannianDiskArea g ap = ∑ k, mp k *
      riemannianArea g (diskExtension f) (α '' openFace (face k)))
    (hm : riemannianDiskArea g am = ∑ k, mm k *
      riemannianArea g (diskExtension f) (α '' openFace (face k))) :
    riemannianDiskArea g ap + riemannianDiskArea g am ≤ 2 * riemannianDiskArea g f :=
  caps_area_le_two mp mm _ hmult (fun _ => riemannianArea_nonneg g _ _)
    (sum_faces_area_le g hprep (diskExtension_riemannian_lipschitz g hf) face hface hfinj)
    hp hm

end Hcaps

end DifferentialGeometry.Geometry

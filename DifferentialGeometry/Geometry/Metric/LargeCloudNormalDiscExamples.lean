module

public import DifferentialGeometry.Geometry.Metric.LargeCloudNearestJetsExamples
public import DifferentialGeometry.Geometry.Metric.LargeCloudNormalDiscCoordinates

public section

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Metric.NearestPoint
open scoped BigOperators ContDiff Manifold
namespace DifferentialGeometry.Geometry.Metric

theorem two_center_cloud_has_normal_disc_coordinates :
    dist (center false) (center true) = 1 ∧
      offset ∈ (domain false : Set (EuclideanSpace ℝ (Fin 2))) ∩ (domain true : Set (EuclideanSpace ℝ (Fin 2))) ∧
    let S : Set (EuclideanSpace ℝ (Fin 2)) := range center
    let V : S → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := fun x => ⟨ball (x : (EuclideanSpace ℝ (Fin 2))) 2, isOpen_ball⟩
    let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨⋃ x, (V x : Set (EuclideanSpace ℝ (Fin 2))), isOpen_iUnion (fun x => (V x).isOpen)⟩
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∃ (I : Set (EuclideanSpace ℝ (Fin 2))) (hI : I.Finite), I ⊆ S ∧
      I.PairwiseDisjoint (fun i => ball i (2 : ℝ)) ∧
      let w : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ := fun i y =>
        ballCutoff i (40 * (1 / 20 : ℝ)⁻¹ * 2) (2 * (40 * (1 / 20 : ℝ)⁻¹ * 2)) y /
          (∑ a ∈ hI.toFinset,
            ballCutoff a (40 * (1 / 20 : ℝ)⁻¹ * 2) (2 * (40 * (1 / 20 : ℝ)⁻¹ * 2)) y)
      let Q₀ : (EuclideanSpace ℝ (Fin 2)) → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
        Module.End.eigenspace
          (∑ i ∈ hI.toFinset, w i y • tangentᗮ.starProjection).toLinearMap μ
      let η : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun y => (Q₀ y).starProjection
        (y - ∑ i ∈ hI.toFinset, w i y • i)
      let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i ∈ I, ball i (20 * (1 / 20 : ℝ)⁻¹ * 2)
      let W : Set (EuclideanSpace ℝ (Fin 2)) := {z | z ∈ U ∧ η z = 0}
      W.Nonempty ∧
        ∃ cs : ChartedSpace (Fin 1 → ℝ) W,
          let _ := cs
          IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ W ∧
          _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℝ) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) ∞
            (Subtype.val : W → (EuclideanSpace ℝ (Fin 2))) ∧
          ∃ q : C^∞⟮𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))), Ω; 𝓘(ℝ, Fin 1 → ℝ), W⟯,
            _root_.Manifold.IsSubmersion 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, Fin 1 → ℝ) ∞ q ∧
            (∀ z : Ω, IsMinOn (fun y => dist (z : (EuclideanSpace ℝ (Fin 2))) y) W (q z : (EuclideanSpace ℝ (Fin 2))) ∧
              (∀ y ∈ W, IsMinOn (fun v => dist (z : (EuclideanSpace ℝ (Fin 2))) v) W y → y = (q z : (EuclideanSpace ℝ (Fin 2))))) ∧
            (∀ x : S, ∀ z : V x,
              ‖(q ⟨(z : (EuclideanSpace ℝ (Fin 2))), mem_iUnion.mpr ⟨x, z.property⟩⟩ : (EuclideanSpace ℝ (Fin 2))) -
                ((x : (EuclideanSpace ℝ (Fin 2))) + tangent.starProjection ((z : (EuclideanSpace ℝ (Fin 2))) - x))‖ ≤ 1 / 10 ∧
              (let D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
                mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) (fun y : Ω => (q y : (EuclideanSpace ℝ (Fin 2))))
                  ⟨(z : (EuclideanSpace ℝ (Fin 2))), mem_iUnion.mpr ⟨x, z.property⟩⟩
              ‖D - tangent.starProjection‖ ≤ 1 / 20 ∧
                19 / 20 ≤ ‖D tangentVector‖)) ∧
            (let qAmbient : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := nearestAmbientExtension Ω W q
             ∀ x : S, ∀ z ∈ ball (x : (EuclideanSpace ℝ (Fin 2))) 2, ∀ j : ℕ,
               ‖iteratedFDeriv ℝ j
                 (fun y => qAmbient y - ((x : (EuclideanSpace ℝ (Fin 2))) + tangent.starProjection (y - x))) z‖ ≤
                   C j * δ * 2 * ((2 : ℝ)⁻¹) ^ j) ∧
            (∀ y : W, y ∈ nearestQuarterBase S (fun _point => 2) W → ∀ n : (EuclideanSpace ℝ (Fin 2)), ‖n‖ ≤ 2 / 4 →
              n ∈ (DifferentialGeometry.Geometry.Normal.actualZeroSetTangentSpace 1 W y)ᗮ →
              ∃ hz : (y : (EuclideanSpace ℝ (Fin 2))) + n ∈ Ω, q ⟨(y : (EuclideanSpace ℝ (Fin 2))) + n, hz⟩ = y) ∧
            (∃ e : nearestDiscDomain Ω W q (nearestQuarterBase S (fun _point => 2) W) (2 / 4) ≃ₜ
                actualNormalDisc 1 W (nearestQuarterBase S (fun _point => 2) W) (2 / 4),
              (∀ z, (e z : W × (EuclideanSpace ℝ (Fin 2))) = nearestResidualCoordinates Ω W q z) ∧
                (nearestQuarterBase S (fun _point => 2) W : Set W).Nonempty) := by
  classical
  refine ⟨distinct_centers_and_nonempty_overlap.1,
    distinct_centers_and_nonempty_overlap.2, ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) := range center
  let V : S → TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) := fun x => ⟨ball (x : (EuclideanSpace ℝ (Fin 2))) 2, isOpen_ball⟩
  let Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
    ⟨⋃ x, (V x : Set (EuclideanSpace ℝ (Fin 2))), isOpen_iUnion (fun x => (V x).isOpen)⟩
  let cloud : Set (EuclideanSpace ℝ (Fin 2)) := (AffineSubspace.mk' offset tangent : Set (EuclideanSpace ℝ (Fin 2)))
  have hnorm : ‖tangentVector‖ = 1 := by
    simp [tangentVector, EuclideanSpace.single, PiLp.norm_single]
  have hdim : Module.finrank ℝ tangent = 1 := by
    have hne : tangentVector ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    exact finrank_span_singleton hne
  have hST : S ⊆ cloud := by
    rintro x ⟨b, rfl⟩
    cases b with
    | false => exact AffineSubspace.self_mem_mk' offset tangent
    | true =>
      change offset + tangentVector - offset ∈ tangent
      rw [add_sub_cancel_left]
      change tangentVector ∈ (Submodule.span ℝ {tangentVector} : Set (EuclideanSpace ℝ (Fin 2)))
      exact Submodule.subset_span (mem_singleton tangentVector)
  obtain ⟨_F, _hF, C, hC, δ₀, hδ₀, hproduce⟩ :=
    exists_uniform_large_cloud_nearest_normal_disc_coordinates
      1 1 (1 / 20) (by norm_num) (by norm_num) (by norm_num)
  let δ : ℝ := min δ₀ (1 / 4444)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hinterior : δ * ((80 * (1 : ℝ) + 31) * (1 / 20 : ℝ)⁻¹ + 2) < 1 := by
    have hsmall : δ ≤ 1 / 4444 := min_le_right _ _
    norm_num
    linarith
  have hcloud : ∀ x ∈ S,
      hausdorffEDist (cloud ∩ ball x (2 / δ))
        ((AffineSubspace.mk' x tangent : Set (EuclideanSpace ℝ (Fin 2))) ∩ ball x (2 / δ)) ≤
          ENNReal.ofReal (δ * 2) := by
    intro x hx
    have ha : AffineSubspace.mk' x tangent = AffineSubspace.mk' offset tangent := by
      simpa only [AffineSubspace.direction_mk'] using
        (AffineSubspace.mk'_eq (s := AffineSubspace.mk' offset tangent) (hST hx))
    rw [ha, hausdorffEDist_self]
    exact zero_le
  obtain ⟨I, hI, hIS, hdisj, _hcover, _htube, hrest⟩ :=
    hproduce (EuclideanSpace ℝ (Fin 2)) S cloud hST (finite_range center).totallyBounded
      (fun _point => 2) (fun x => tangent) (fun x hx => hdim)
      2 2 δ (by norm_num) (fun x hx => le_rfl) (fun x hx => le_rfl)
      hδ (min_le_left _ _) hinterior
      (by intro x hx y hy hxy; constructor <;> norm_num) hcloud
  let w : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ := fun i y =>
    ballCutoff i (40 * (1 / 20 : ℝ)⁻¹ * 2) (2 * (40 * (1 / 20 : ℝ)⁻¹ * 2)) y /
      (∑ a ∈ hI.toFinset,
        ballCutoff a (40 * (1 / 20 : ℝ)⁻¹ * 2) (2 * (40 * (1 / 20 : ℝ)⁻¹ * 2)) y)
  let Q₀ : (EuclideanSpace ℝ (Fin 2)) → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2),
    Module.End.eigenspace
      (∑ i ∈ hI.toFinset, w i y • tangentᗮ.starProjection).toLinearMap μ
  let η : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun y => (Q₀ y).starProjection
    (y - ∑ i ∈ hI.toFinset, w i y • i)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i ∈ I, ball i (20 * (1 / 20 : ℝ)⁻¹ * 2)
  let W : Set (EuclideanSpace ℝ (Fin 2)) := {z | z ∈ U ∧ η z = 0}
  rcases hrest.1.2 with ⟨cs, hcs, hemb, q, hq, hnearest, hbounds, hjets, hinverse, e, he⟩
  let : ChartedSpace (Fin 1 → ℝ) W := cs
  let : IsManifold 𝓘(ℝ, Fin 1 → ℝ) ∞ W := hcs
  let x₀ : S := ⟨center false, ⟨false, rfl⟩⟩
  let z₀ : V x₀ := ⟨center false, by
    change dist (center false) (center false) < 2
    norm_num⟩
  let zΩ : Ω := ⟨(z₀ : (EuclideanSpace ℝ (Fin 2))), mem_iUnion.mpr ⟨x₀, z₀.property⟩⟩
  refine ⟨C, hC, δ, hδ, I, hI, hIS, hdisj, ⟨(q zΩ : (EuclideanSpace ℝ (Fin 2))), (q zΩ).property⟩,
    cs, hcs, hemb, q, hq, hnearest, ?_, hjets, hinverse, e, he, ?_⟩
  · intro x z
    have hb := hbounds x z
    let D : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
      mfderiv 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 2))) (fun y : Ω => (q y : (EuclideanSpace ℝ (Fin 2))))
        ⟨(z : (EuclideanSpace ℝ (Fin 2))), mem_iUnion.mpr ⟨x, z.property⟩⟩
    have hd : ‖D - tangent.starProjection‖ ≤ 1 / 20 := hb.2
    refine ⟨?_, hd, ?_⟩
    · have hacc : (1 / 20 : ℝ) * 2 = 1 / 10 := by norm_num
      simpa only [hacc] using hb.1
    · have ht : tangentVector ∈ tangent := Submodule.subset_span (mem_singleton tangentVector)
      have hproj : tangent.starProjection tangentVector = tangentVector :=
        tangent.starProjection_eq_self_iff.mpr ht
      have herror : ‖D tangentVector - tangentVector‖ ≤ 1 / 20 := by
        calc
          _ = ‖(D - tangent.starProjection) tangentVector‖ := by
            rw [sub_apply, hproj]
          _ ≤ ‖D - tangent.starProjection‖ * ‖tangentVector‖ :=
            (D - tangent.starProjection).le_opNorm tangentVector
          _ ≤ 1 / 20 := by rw [hnorm, mul_one]; exact hd
      have htri := norm_sub_le (D tangentVector - tangentVector) (D tangentVector)
      have heq : (D tangentVector - tangentVector) - D tangentVector = -tangentVector :=
        sub_sub_cancel_left (D tangentVector) tangentVector
      rw [heq, norm_neg, hnorm] at htri
      linarith
  · refine ⟨q zΩ, ?_⟩
    apply mem_iUnion.mpr
    refine ⟨x₀, ?_⟩
    have hb := (hbounds x₀ z₀).1
    change dist (q zΩ : (EuclideanSpace ℝ (Fin 2))) (center false) < 2 / 4
    rw [dist_eq_norm]
    have hsmall : ‖(q zΩ : (EuclideanSpace ℝ (Fin 2))) - center false‖ ≤ (1 / 20 : ℝ) * 2 := by
      simpa only [zΩ, z₀, x₀, sub_self, map_zero, add_zero] using hb
    linarith

end DifferentialGeometry.Geometry.Metric

module

public import DifferentialGeometry.Geometry.Metric.LargeCloudNormalProjectorExamples
public import DifferentialGeometry.Geometry.Metric.NearestPoint.ZeroSetNearestPointStationarity

public section

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry.Analysis DifferentialGeometry.MetricGeometry
open scoped BigOperators ContDiff Manifold
namespace DifferentialGeometry.MetricGeometry.NearestJetsExamples

theorem two_center_cloud_has_nearest_stationarity :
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
            (∀ x : S, ∀ z : V x,
              ‖actualZeroSetNormalProjector 1 W
                (q ⟨(z : (EuclideanSpace ℝ (Fin 2))), mem_iUnion.mpr ⟨x, z.property⟩⟩) -
                tangentᗮ.starProjection‖ ≤ 3 / 20) ∧
            (∀ z : Ω, (z : (EuclideanSpace ℝ (Fin 2))) - (q z : (EuclideanSpace ℝ (Fin 2))) ∈ (actualZeroSetTangentSpace 1 W (q z))ᗮ) := by
  classical
  obtain ⟨hdist, hoverlap, C, hC, δ, hδ, I, hI, hIS, hdisj,
    hW, cs, hcs, hemb, q, hq, hnearest, hbounds, hjets, hnormal⟩ :=
    two_center_cloud_has_uniform_nearest_normal_projectors
  let := cs
  let := hcs
  refine ⟨hdist, hoverlap, C, hC, δ, hδ, I, hI, hIS, hdisj,
    hW, cs, hcs, hemb, q, hq, hnearest, hbounds, hjets, hnormal, ?_⟩
  exact nearestMap_residual_mem_normal _ q hemb (fun z => (hnearest z).1)

end DifferentialGeometry.MetricGeometry.NearestJetsExamples

module

public import DifferentialGeometry.Geometry.Metric.CloudManifold

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric DifferentialGeometry.Analysis
open scoped BigOperators NNReal ContDiff Manifold

namespace DifferentialGeometry.MetricGeometry

universe u

theorem exists_finite_cover_spectral_projection_approximation
    (k : ℕ) (b B : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) :
    ∃ C E : ℕ → ℝ≥0, ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ →
        (∀ x ∈ S, ∀ y ∈ S, dist y x ≤ 128 * b * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * b * r x)) ⊆ ⋃ i ∈ I, ball i (20 * b * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * b * r i) (2 * (40 * b * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * b * r a) (2 * (40 * b * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          (∀ m, ∀ x ∈ S, ∀ j ≤ m, ∀ z ∈ ball x (8 * b * r x),
            (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w i) z‖) ≤ (C m : ℝ) / (r x) ^ j) ∧
          (∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30 * b * r i),
            (∑ a ∈ hI.toFinset, ‖iteratedFDeriv ℝ j (w a) z‖) ≤ (C m : ℝ) / (r i) ^ j) ∧
          (∀ x ∈ S, ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) (ball x (8 * b * r x)) ∧
              (∀ z ∈ ball x (8 * b * r x), Module.finrank ℝ (Q z) = Module.finrank ℝ H - k ∧
                ‖(Q z).starProjection - (P x)ᗮ.starProjection‖ ≤ 24 * (B + 1) * δ) ∧
              ∀ m : ℕ, ∀ j ≤ m, ∀ z ∈ ball x (8 * b * r x),
                ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection - (P x)ᗮ.starProjection) z‖ ≤
                  max 4 ((resolventDerivativeBound 4 (C m) j : ℝ) / 2) *
                    (6 * (B + 1)) * δ / (r x) ^ j) ∧
          (∀ i ∈ I, ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) (ball i (30 * b * r i)) ∧
              (∀ z ∈ ball i (30 * b * r i), Module.finrank ℝ (Q z) = Module.finrank ℝ H - k ∧
                ‖(Q z).starProjection - (P i)ᗮ.starProjection‖ ≤ 24 * (B + 1) * δ) ∧
              ∀ m : ℕ, ∀ j ≤ m, ∀ z ∈ ball i (30 * b * r i),
                ‖iteratedFDeriv ℝ j (fun y => (Q y).starProjection - (P i)ᗮ.starProjection) z‖ ≤
                  max 4 ((resolventDerivativeBound 4 (C m) j : ℝ) / 2) *
                    (6 * (B + 1)) * δ / (r i) ^ j) ∧
          let η : H → H := fun y => (Q y).starProjection
            (y-∑ i ∈ hI.toFinset, w i y • i)
          let Ω : Set H := ⋃ i ∈ I, ball i (30*b*r i)
          ContDiffOn ℝ ∞ (fun y => (Q y).starProjection) Ω ∧
          (∀ z ∈ Ω, Module.finrank ℝ (Q z)=Module.finrank ℝ H-k) ∧
          ContDiffOn ℝ ∞ η Ω ∧
          (∀ m, ∀ x ∈ S, ∀ j ≤ m, ∀ z ∈ ball x (8*b*r x),
            ‖iteratedFDeriv ℝ j (fun y => η y-(P x)ᗮ.starProjection (y-x)) z‖ ≤
              (E m : ℝ)*δ*r x*((r x)⁻¹)^j) ∧
          (∀ m, ∀ i ∈ I, ∀ j ≤ m, ∀ z ∈ ball i (30*b*r i),
            ‖iteratedFDeriv ℝ j (fun y => η y-(P i)ᗮ.starProjection (y-i)) z‖ ≤
              (E m : ℝ)*δ*r i*((r i)⁻¹)^j) := by
  obtain ⟨C, E, hker⟩ := exists_uniform_large_cloud_displacement_jets.{u} k b B hb hB
  have hA : 0 < (80 * B + 31) * b + 2 := by
    have : 0 < b := zero_lt_one.trans_le hb
    have : 0 < B := zero_lt_one.trans_le hB
    positivity
  refine ⟨C, E, 1 / (2 * ((80 * B + 31) * b + 2)), by positivity, ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδs hscale hcloud
  have hint : δ * ((80 * B + 31) * b + 2) < 1 := by
    have h1 : δ * (2 * ((80 * B + 31) * b + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hδs
    nlinarith
  exact hker H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hint hscale hcloud

theorem exists_finite_cover_zeroSet_properly_embedded
    (k : ℕ) (b B : ℝ) (hb : 1 ≤ b) (hB : 1 ≤ B) :
    ∃ F : ℕ → ℝ, (∀ m, 0 ≤ F m) ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [FiniteDimensional ℝ H] (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ →
        (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * b * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        ∃ (I : Set H) (hI : I.Finite), I ⊆ S ∧
          I.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i) ∧
          ((⋃ x ∈ S, ball x (8 * b * r x)) ⊆ ⋃ i ∈ I, ball i (20 * b * r i)) ∧
          let w : H → H → ℝ := fun i y => ballCutoff i (40 * b * r i) (2 * (40 * b * r i)) y /
              (∑ a ∈ hI.toFinset, ballCutoff a (40 * b * r a) (2 * (40 * b * r a)) y)
          let Q : H → Submodule ℝ H := fun y => ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
              (∑ i ∈ hI.toFinset, w i y • (P i)ᗮ.starProjection).toLinearMap μ
          let η : H → H := fun y => (Q y).starProjection
            (y - ∑ i ∈ hI.toFinset, w i y • i)
          let U : Set H := ⋃ i ∈ I, ball i (20 * b * r i)
          let Z : Set H := {z | z ∈ U ∧ η z = 0}
          (IsProperMap (fun z : Z => (⟨z.1, z.2.1⟩ : U)) ∧
            ∃ cs : ChartedSpace (Fin k → ℝ) Z,
              let _ := cs
              IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ Z ∧
              _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
                (Subtype.val : Z → H)) ∧
          (Z ⊆ ⋃ q ∈ T, ball q (r q)) ∧
          ∃ g : ∀ x : S, P x → (P x)ᗮ, ∀ x : S,
            ContDiffOn ℝ ∞ (g x) (ball 0 (4 * b * r x)) ∧
            (∀ t ∈ ball (0 : P x) (4 * b * r x), ‖g x t‖ ≤ r x / 4 ∧
              (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ Z) ∧
            (∀ t ∈ ball (0 : P x) (4 * b * r x),
              ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
              η ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔ n = g x t) ∧
            (∀ m t, t ∈ ball (0 : P x) (4 * b * r x) → ∀ j, j ≤ m →
              ‖iteratedFDeriv ℝ j (g x) t‖ ≤ F m * δ * r x * ((r x)⁻¹) ^ j) ∧
            Z ∩ ball (x : H) (3 * b * r x) =
              {z : H | ∃ t ∈ ball (0 : P x) (4 * b * r x),
                z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩
                  ball (x : H) (3 * b * r x) := by
  obtain ⟨F, hF, δ₀, hδ₀, hker⟩ :=
    exists_uniform_large_cloud_buffered_graph_manifold_with_proximity.{u} k b B 1 hb hB one_pos
  have hA : 0 < (80 * B + 31) * b + 2 := by
    have : 0 < b := zero_lt_one.trans_le hb
    have : 0 < B := zero_lt_one.trans_le hB
    positivity
  refine ⟨F, hF, min δ₀ (1 / (2 * ((80 * B + 31) * b + 2))), lt_min hδ₀ (by positivity), ?_⟩
  intro H _ _ _ S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ hδs hscale hcloud
  have hint : δ * ((80 * B + 31) * b + 2) < 1 := by
    have h1 : δ * (2 * ((80 * B + 31) * b + 2)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (hδs.trans (min_le_right _ _))
    nlinarith
  have h := hker H S T hST hS r P hdim rmin R δ hrmin hlower hupper hδ (hδs.trans (min_le_left _ _))
    hint hscale hcloud
  simpa only [one_mul] using h

theorem CloudManifold.structure_properties {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {k K : ℕ} {ε cw : ℝ} {S T : Set H}
    {r : H → ℝ} {P : H → Submodule ℝ H} (O : CloudManifold k K ε cw S T r P) :
    O.zeroSet ⊆ cloudTube ε r O.I ∧
      IsProperMap (fun z : O.zeroSet => (⟨z.1, z.2.1⟩ : cloudTube ε r O.I)) ∧
      (let _ := O.cs
       IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ O.zeroSet ∧
        _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞ (Subtype.val : O.zeroSet → H)) ∧
      ∀ x : S,
        ContDiffOn ℝ ∞ (O.g x) (ball 0 (4 * ε⁻¹ * r x)) ∧
        (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ‖O.g x t‖ ≤ r x / 4 ∧
          (x : H) + orthogonalCoordinateSum (P x) (t, O.g x t) ∈ O.zeroSet) ∧
        (∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
          cloudSpectralSection ε r P O.hI ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔
            n = O.g x t) ∧
        O.zeroSet ∩ ball (x : H) (3 * ε⁻¹ * r x) =
          {z : H | ∃ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
            z = (x : H) + orthogonalCoordinateSum (P x) (t, O.g x t)} ∩
            ball (x : H) (3 * ε⁻¹ * r x) ∧
        ∀ j ≤ K + 1, ∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
          ‖iteratedFDeriv ℝ j (O.g x) t‖ ≤ (ε / 3) * r x * ((r x)⁻¹) ^ j :=
  ⟨fun _ hz => hz.1, O.proper, ⟨O.isManifold, O.embedding⟩, fun x =>
    ⟨O.graph_smooth x, O.graph_mem x, fun _ ht _ hn => CloudManifold.graph_unique_iff ht hn,
      O.graph_eq x, fun j hj t ht => O.graph_jets x t ht j hj⟩⟩

end DifferentialGeometry.MetricGeometry

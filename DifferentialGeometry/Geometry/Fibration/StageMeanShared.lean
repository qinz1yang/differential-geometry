module

public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Fibration.StageNearest
public import DifferentialGeometry.Geometry.Metric.LargeCloudStageMean
public import DifferentialGeometry.Topology.Manifold.SmoothExtension
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

private theorem cfs15_shared_threshold_GAFS4 (k K m : ℕ) :
    let ε : ℝ := (1 / 2 : ℝ) ^ (m + 4)
    ∃ δ : ℝ, 0 < δ ∧ ∀ Γ, 0 < Γ → Γ ≤ δ →
      smoothingModulusAt k K (5 / 3) (fun _ => ε) Γ ∧
        Γ * ((80 * (5 / 3) + 31) * ε⁻¹ + 2) < 1 ∧ ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x := by
  dsimp only
  have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 4) := by positivity
  have hε1 : (1 / 2 : ℝ) ^ (m + 4) ≤ 1 / 10 := by
    calc (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 10 := by norm_num
  obtain ⟨FK, hFK, CK, hCK, δK, hδK, hδKle, hrestK⟩ :=
    exists_uniform_large_cloud_nearest_blueprint_budget.{0} k K (5 / 3) ((1 / 2 : ℝ) ^ (m + 4))
      (by norm_num) hε hε1
  have hK : ∀ Γ, Γ ≤ δK →
      smoothingModulusAt k K (5 / 3) (fun _ => (1 / 2 : ℝ) ^ (m + 4)) Γ := fun Γ hΓ => by
    unfold smoothingModulusAt
    exact ⟨⟨m, rfl⟩, FK, hFK, CK, hCK, δK, hδK, hδKle, hΓ, hrestK⟩
  set ε : ℝ := (1 / 2 : ℝ) ^ (m + 4) with hεdef
  have hεle1 : ε ≤ 1 := hε1.trans (by norm_num)
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hεle1
  obtain ⟨F, -, C, -, δ₀, hδ₀, -, hrest⟩ :=
    exists_uniform_large_cloud_nearest_blueprint_budget.{0} k 0 (5 / 3) ε (by norm_num) hε hε1
  obtain ⟨cw, hcw, hwb⟩ := exists_selection_weight_deriv_bound.{0} k ε⁻¹ (5 / 3) hinv
    (by norm_num)
  set A : ℝ := (80 * (5 / 3 : ℝ) + 31) * ε⁻¹ + 2 with hA
  have hApos : 0 < A := by positivity
  refine ⟨min δK (min δ₀ (1 / (2 * A))), lt_min hδK (lt_min hδ₀ (by positivity)),
    fun Γ hΓ hΓdd => ?_⟩
  have hΓd : Γ ≤ min δ₀ (1 / (2 * A)) := hΓdd.trans (min_le_right _ _)
  have hΓA : Γ * A < 1 := by
    have hs : Γ ≤ 1 / (2 * A) := hΓd.trans (min_le_right _ _)
    have hm : Γ * (2 * A) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs
    nlinarith only [hm]
  refine ⟨hK Γ (hΓdd.trans (min_le_left _ _)), hΓA, cw, hcw, ?_⟩
  intro H _ _ _ S T hST htb r P hdim rmin R hrmin hlo hhi hmcb hcloud
  have hr : ∀ x ∈ S, 0 < r x := fun x hx => hrmin.trans_le (hlo x hx)
  have happ := hrest H S T hST htb r P hdim rmin R Γ hrmin hlo hhi hΓ
    (hΓd.trans (min_le_left _ _)) hmcb hcloud
  obtain ⟨I, hI, hIS, hdisj, -, htube, hrest'⟩ := happ
  obtain ⟨⟨-, cs, hcs⟩, -⟩ := hrest'
  obtain ⟨-, hemb, p, -, -, hval, -⟩ := hcs
  obtain ⟨a, hext, hcd, hfd⟩ := _root_.Manifold.exists_contDiffAt_extension_of_smoothEmbedding hemb _ p
  have hΩ : ∀ x ∈ S, ∀ z ∈ ball x (r x), z ∈ ⋃ x : ↥S, ball (x : H) (r x) :=
    fun x hx z hz => mem_iUnion.mpr ⟨⟨x, hx⟩, hz⟩
  have hwb' := hwb H S T hST r P hdim hr Γ hΓ hΓA
    (fun x hx y hy hd => hmcb x (hST hx) y (hST hy) hd) hcloud I hI hIS hdisj htube
  have hval' : ∀ x ∈ S, ∀ z ∈ ball x (r x),
      ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
      DifferentiableAt ℝ a z ∧ ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε := by
    intro x hx z hz
    have hzΩ := hΩ x hx z hz
    have hvx := hval ⟨x, hx⟩ ⟨z, hz⟩
    have haz := hext z hzΩ
    exact ⟨haz ▸ hvx.1, (hcd z hzΩ).differentiableAt (by simp), (hfd z hzΩ) ▸ hvx.2⟩
  have hmean := nearest_mean_of_zero_set S r P I hI hIS hr hε
    (by linarith only [hε, hε1]) htube _ rfl
    hwb' a hval' (fun x hx z hz => (hext z (hΩ x hx z hz)) ▸ (p ⟨z, hΩ x hx z hz⟩).2.2)
  refine ⟨a, ?_, fun x hx z hz => ⟨(hval' x hx z hz).1, (hval' x hx z hz).2.1,
    (hval' x hx z hz).2.2, hmean x hx z hz⟩⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  exact (hcd y (hΩ x hx y hyx)).contDiffWithinAt

private theorem cfs15_modulus_at_point_GAFS4 (k K : ℕ) (Ξ : ℝ → ℝ) (Γ : ℝ)
    (h : smoothingModulusAt k K (5 / 3) (fun _ => Ξ Γ) Γ) :
    smoothingModulusAt k K (5 / 3) Ξ Γ := by
  exact h

theorem shared_modulus (k K : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → (∃ m : ℕ, Ξ Γ = (1 / 2 : ℝ) ^ (m + 4)) ∧
        smoothingModulusAt k K (5 / 3) Ξ Γ ∧
        Γ * ((80 * (5 / 3) + 31) * (Ξ Γ)⁻¹ + 2) < 1 ∧
        ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * (Ξ Γ)⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ Ξ Γ * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ Ξ Γ ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, hstage⟩ := ParameterSelection.exists_modulus_of_thresholds
    (P := fun ε Γ => smoothingModulusAt k K (5 / 3) (fun _ => ε) Γ ∧
        Γ * ((80 * (5 / 3) + 31) * ε⁻¹ + 2) < 1 ∧ ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x)
    (fun m => cfs15_shared_threshold_GAFS4 k K m)
  refine ⟨θ₁, hθ₁, Ξ, hΞ, fun Γ hΓ hθΓ => ?_⟩
  obtain ⟨hm, hK, hA, cw, hcw, hmean⟩ := hstage Γ hΓ hθΓ
  exact ⟨hm, cfs15_modulus_at_point_GAFS4 k K Ξ Γ hK, hA, cw, hcw, hmean⟩

theorem shared_modulus_out (k K : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, isSmoothingModulus k K (5 / 3) Ξ ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → smoothingModulusAt k K (5 / 3) Ξ Γ ∧
        Γ * ((80 * (5 / 3) + 31) * (Ξ Γ)⁻¹ + 2) < 1 := by
  obtain ⟨θ₁, hθ₁, Ξ, hΞ, h⟩ := shared_modulus k K
  have hout : isSmoothingModulus k K (5 / 3) Ξ := by
    unfold isSmoothingModulus
    exact ⟨θ₁, hθ₁, hΞ, fun Γ hΓ hθΓ => (h Γ hΓ hθΓ).2.1⟩
  exact ⟨θ₁, hθ₁, Ξ, hout, fun Γ hΓ hθΓ => ⟨(h Γ hΓ hθΓ).2.1, (h Γ hΓ hθΓ).2.2.1⟩⟩

end DifferentialGeometry.Geometry.Collapse

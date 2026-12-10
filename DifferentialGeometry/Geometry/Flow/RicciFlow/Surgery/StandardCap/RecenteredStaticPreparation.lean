module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticCollarAdmits
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticPinchingInsertion
public import DifferentialGeometry.Geometry.Neck.OrderReduction
public import DifferentialGeometry.Geometry.Neck.NormalizedNeckDatum
public import DifferentialGeometry.Analysis.Calculus.Derivative.TargetModulus
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness

public section

noncomputable section

section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
universe u v w

theorem exists_uniform_recentered_static_preparation :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), (2 * A < 1 / 2 ∧ StaticCollarAdmits.{u, v, w} A hA) ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ {E : Type u} {H : Type v} {M : Type w}
        [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
        ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 6)),
        ∀ (σ : ℝ) (hσ : σ ^ 2 = 1),
          ∃ hfit : (c * δ)⁻¹ + 1 ≤ δ⁻¹,
          ∃ d' : normalizedDatum g (d.offsetPoint hσ) (c * δ) (m + 4),
            d'.map = d.recenteringMap hσ hfit ∧ d'.retainedSide = true ∧
            |metricScalarAt g (d.offsetPoint hσ) / metricScalarAt g x₀ - 1| ≤ c * δ ∧
            ∃ out : CanonicalStaticInsertionWitness d' A hA D m ε,
              DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C out := by
  obtain ⟨c, δrec, hc, hδrec, hrec⟩ := exists_fixed_offset_recentering.{u, v, w}
  obtain ⟨C, hC, A, hA, hsmall, hmod⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.exists_staticInsertion_with_additional_properties.{u, v, w}
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hcollar : StaticCollarAdmits.{u, v, w} A hA := by
    intro D hD m ε hε
    obtain ⟨δ₀, hδ₀, hhalf, hb⟩ := hmod D hD m ε hε
    refine ⟨δ₀, hδ₀, hhalf, ?_⟩
    intro δ hδ hle E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
    obtain ⟨w, -⟩ := hb δ hδ hle g x₀ d
    exact ⟨w⟩
  refine ⟨c, hc, C, hC, A, hA, ⟨hsmall, hcollar⟩, ?_⟩
  intro D hD m ε hε
  obtain ⟨δi, hδi, _, hinsert⟩ := hmod D hD m ε hε
  let δ₀ := min δrec (min (δi / c) (1 / 8))
  have hδ₀ : 0 < δ₀ := lt_min hδrec (lt_min (div_pos hδi hcpos) (by norm_num))
  refine ⟨δ₀, hδ₀, ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num), ?_⟩
  intro δ hδ hle E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d σ hσ
  have hrecSmall : δ ≤ δrec := hle.trans (min_le_left _ _)
  have hδiSmall : c * δ ≤ δi := by
    have he : δ ≤ δi / c := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (mul_comm c δ) ▸ (le_div_iff₀ hcpos).mp he
  obtain ⟨hfit, drec, hmap, hside, hratio⟩ :=
    hrec E H I M g x₀ δ (m + 6) d (by omega) hrecSmall σ hσ
  let d' := drec.lowerOrder (show m + 4 ≤ m + 6 by omega)
  obtain ⟨out, hout⟩ := hinsert (c * δ) (mul_pos hcpos hδ) hδiSmall g (d.offsetPoint hσ) d'
  exact ⟨hfit, d', hmap, hside, hratio, out, hout⟩
end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end

section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
open DifferentialGeometry.Topology.Homotopy.LoopModel
universe u

theorem exists_uniform_marked_recentered_static_preparation :
    ∃ c : ℝ, 4 ≤ c ∧ ∃ C : ℕ → ℝ, (∀ j, 0 < C j) ∧
      ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧
      ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
        (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) {δ : ℝ} {k : ℕ}
        (N : StaticCap.NormalizedNeck g δ k), δ ≤ δ₀ → ∀ hk : m + 6 ≤ k,
        ∀ (e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
          (he : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) e spherePoint = N.sphereMark) (side : Bool),
        let d₀ := (N.rotatedDatum e he side).lowerOrder hk
        ∀ (σ : ℝ) (hσ : σ ^ 2 = 1),
          ∃ hfit : (c * δ)⁻¹ + 1 ≤ δ⁻¹,
          ∃ d : normalizedDatum g (d₀.offsetPoint hσ) (c * δ) (m + 4),
            d.map = d₀.recenteringMap hσ hfit ∧ d.retainedSide = true ∧
            |metricScalarAt g (d₀.offsetPoint hσ) / N.scale - 1| ≤ c * δ ∧
            N.scale / 2 ≤ metricScalarAt g (d₀.offsetPoint hσ) ∧
            metricScalarAt g (d₀.offsetPoint hσ) ≤ (3 / 2 : ℝ) * N.scale ∧
            ∃ out : CanonicalStaticInsertionWitness d A hA D m ε,
              DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticInsertionAdditionalProperties C out := by
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hfactory⟩ := exists_uniform_recentered_static_preparation.{0, 0, u}
  refine ⟨c, hc, C, hC, A, hA, hsmall.1, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₁, hδ₁, hquarter, hprep⟩ := hfactory D hD m ε hε
  refine ⟨min δ₁ (1 / 8646), lt_min hδ₁ (by norm_num), (min_le_left _ _).trans_lt hquarter, ?_⟩
  intro M _ _ _ _ g δ k N hδ hk e he side d₀ σ hσ
  obtain ⟨hfit, d, hmap, hside, hratio, out, hout⟩ := hprep δ N.delta_pos
    (hδ.trans (min_le_left _ _)) g N.center d₀ σ hσ
  have hbound := N.rotatedDatum_offset_scalar_bounds e he side (by omega)
    (hδ.trans (min_le_right _ _)) hσ
  rw [← N.scale_scalar] at hratio
  exact ⟨hfit, d, hmap, hside, hratio, hbound.1, hbound.2, out, hout⟩

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Analysis
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
universe u v w

theorem exists_staticInsertion_modulus :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧ ∀ m : ℕ,
      ∃ δₘ : ℝ, 0 < δₘ ∧ ∃ modulus : ℝ → ℝ,
        MapsTo modulus (Ioc 0 δₘ) (Ioc 0 1) ∧ Tendsto modulus (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ δₘ →
        ∀ {E : Type u} {H : Type v} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
          [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
          [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
          [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
          ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
            Nonempty (CanonicalStaticInsertionWitness d A hA (modulus δ)⁻¹ m (modulus δ)) := by
  obtain ⟨A, hA, hsmall, hmod⟩ := exists_canonicalStaticInsertionWitness.{u, v, w}
  refine ⟨A, hA, hsmall, ?_⟩
  intro m
  let P (δ : ℝ) (n : ℕ) : Prop :=
    ∀ {E : Type u} {H : Type v} {M : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
      [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M) (x₀ : M) (d : normalizedDatum g x₀ δ (m + 4)),
        Nonempty (CanonicalStaticInsertionWitness d A hA ((n : ℝ) + 1) m (((n : ℝ) + 1)⁻¹))
  have hP : ∀ n : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ ≤ η → P δ n := by
    intro n
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨η, hη, _, hb⟩ := hmod ((n : ℝ) + 1) hpos m (((n : ℝ) + 1)⁻¹) (inv_pos.mpr hpos)
    exact ⟨η, hη, hb⟩
  obtain ⟨δₘ, hδₘ, modulus, hmodulus, hlim, hw⟩ := exists_target_modulus P hP
  refine ⟨δₘ, hδₘ, modulus, hmodulus, hlim, ?_⟩
  intro δ hδ hle
  obtain ⟨n, hn, hp⟩ := hw δ hδ hle
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ d
  simpa only [hn, inv_inv] using hp g x₀ d
end DifferentialGeometry.RicciFlow.Surgery.StandardCap

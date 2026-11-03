module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollarAreaInfimum
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenSubmanifoldTransport

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold Set TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [SecondCountableTopology M]

omit [T3Space M] [SecondCountableTopology M] in
theorem preimage_component_isPreconnected_subset {U : Opens M} {ρ : M → ℝ} {c : ℝ} (x₀ : M)
    (S : Set U) (hS : IsPreconnected S) (hSρ : S ⊆ {x : U | ρ x ≤ c})
    (hSK : (S ∩ Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ c} x₀).Nonempty) :
    S ⊆ Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ c} x₀ := by
  obtain ⟨y, hyS, hyK⟩ := hSK
  have himg : IsPreconnected (Subtype.val '' S) := hS.image _ continuous_subtype_val.continuousOn
  have hsub : Subtype.val '' S ⊆ {x | ρ x ≤ c} := by
    rintro _ ⟨z, hz, rfl⟩
    exact hSρ hz
  have hcomp := himg.subset_connectedComponentIn (x := (y : M)) ⟨y, hyS, rfl⟩ hsub
  rw [← connectedComponentIn_eq hyK] at hcomp
  exact fun z hz => hcomp ⟨z, hz, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
  [SecondCountableTopology M] in
theorem isCompact_sublevel_zero_U {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    {a : ℝ} (ha : 0 < a) (hcpt : IsCompact (closure {x | ρ x < a})) {U : Opens M}
    (hU : (U : Set M) = {x | ρ x < a}) :
    IsCompact {x : U | ρ (x : M) ≤ 0} := by
  have hK : IsCompact {x : M | ρ x ≤ 0} :=
    hcpt.of_isClosed_subset (isClosed_le hρ.continuous continuous_const)
      (fun x hx => subset_closure (show ρ x < a by
        have : ρ x ≤ 0 := hx
        linarith))
  exact isCompact_preimage_val_of_subset hK (fun x hx => by
    rw [SetLike.mem_coe, ← SetLike.mem_coe, hU]
    change ρ x < a
    have : ρ x ≤ 0 := hx
    linarith)

theorem exists_confined_morrey_disk (hdim : Module.finrank ℝ E = 3)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
    {a : ℝ} (ha : 0 < a) (hcpt : IsCompact (closure {x | ρ x < a}))
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun g ρ x v v)
    {U : Opens M} (hU : (U : Set M) = {x | ρ x < a}) (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hG : ∀ x : U, ρ (x : M) ≤ 0 → G.inner x = (g.restrictOpen U).inner x)
    {S : Set M} (hS : IsCompact S) (hSconn : IsPreconnected S) (hneg : ∀ x ∈ S, ρ x < 0) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ (∀ x ∈ S, ρ x < -b - δ) ∧ ∀ x₀ ∈ S,
      ∃ Ko : Opens U,
        (Ko : Set U) = interior (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀) ∧
        (Subtype.val ⁻¹' S : Set U) ⊆ Ko ∧
        ∀ (Γ : freeLoop Ko), IsSmoothEmbeddedLoop (E := E) Γ →
          (∀ θ, ρ ((Γ θ : U) : M) < -b - δ) →
          (∃ v : C(closedDisk, Ko), DiskSmoothUpToBoundary (E := E) v ∧ diskTrace v = Γ) →
          ∃ u : C(closedDisk, Ko), IsMorreyDisk (G.restrictOpen Ko) Γ u ∧
            ∀ z, ρ ((u z : U) : M) ≤ -b - δ := by
  obtain ⟨b, δ, hb, hδ, hSb, hcoll, hcomp⟩ :=
    convex_container_carrier_U g hρ ha hcpt hcvx hU G hG hS hSconn hneg
  refine ⟨b, δ, hb, hδ, hSb, fun x₀ hx₀ => ?_⟩
  obtain ⟨hKc, hSK, hfr, hKρ, -⟩ := hcomp x₀ hx₀
  refine ⟨⟨interior (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀),
    isOpen_interior⟩, rfl, hSK, fun Γ hΓ hΓρ hspan => ?_⟩
  have hcpt' : IsCompact {x : U | ρ (x : M) ≤ -b + b} := by
    have h := isCompact_sublevel_zero_U hρ ha hcpt hU
    simpa only [neg_add_cancel] using h
  exact Geometry.exists_confined_morrey_disk hdim G (hρ.comp contMDiff_subtype_val) hδ hb hcpt'
    hcoll hKc.isClosed hKρ hfr _ rfl hΓ hΓρ hspan

theorem inf_K_eq_inf_Ko (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ρ : M → ℝ}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {a : ℝ} (ha : 0 < a)
    (hcpt : IsCompact (closure {x | ρ x < a}))
    (hcvx : ∀ x, 0 ≤ ρ x → ρ x < a → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun g ρ x v v)
    {U : Opens M} (hU : (U : Set M) = {x | ρ x < a}) (G : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (hG : ∀ x : U, ρ (x : M) ≤ 0 → G.inner x = (g.restrictOpen U).inner x)
    {S : Set M} (hS : IsCompact S) (hSconn : IsPreconnected S) (hneg : ∀ x ∈ S, ρ x < 0) :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ ∀ x₀ ∈ S,
      ∀ (Γ : freeLoop (⟨interior (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀),
          isOpen_interior⟩ : Opens U)), (∀ θ, ρ ((Γ θ : U) : M) < -b - δ) →
      let Ko : Opens U := ⟨interior (Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀),
        isOpen_interior⟩
      let ι : C(Ko, U) := ⟨Subtype.val, continuous_subtype_val⟩
      sInf ((fun v : C(closedDisk, U) => riemannianDiskArea G v) ''
          {v | Set.range v ⊆ Subtype.val ⁻¹' connectedComponentIn {x | ρ x ≤ -b} x₀ ∧
            DiskWeakJordanTrace (ι.comp Γ) v ∧
            ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w}) =
        sInf ((fun w : C(closedDisk, Ko) => riemannianDiskArea (G.restrictOpen Ko) w) ''
          {w | DiskWeakJordanTrace Γ w ∧ ∃ L : ℝ≥0, ∀ z z',
            riemannianEDistOf (G.restrictOpen Ko) (w z) (w z') ≤ (L : ℝ≥0∞) * edist z z'}) := by
  obtain ⟨b, δ, hb, hδ, -, hcoll, hcomp⟩ :=
    convex_container_carrier_U g hρ ha hcpt hcvx hU G hG hS hSconn hneg
  refine ⟨b, δ, hb, hδ, fun x₀ hx₀ Γ hΓρ => ?_⟩
  obtain ⟨hKc, -, hfr, hKρ, -⟩ := hcomp x₀ hx₀
  have hcpt' : IsCompact {x : U | ρ (x : M) ≤ -b + b} := by
    have h := isCompact_sublevel_zero_U hρ ha hcpt hU
    simpa only [neg_add_cancel] using h
  exact (Geometry.inf_K_eq_inf_Ko G (hρ.comp contMDiff_subtype_val) hδ hb hcpt' hcoll hKc.isClosed hKρ
    hfr (fun S hSc hSρ hSK => preimage_component_isPreconnected_subset x₀ S hSc hSρ hSK)
    _ rfl hΓρ).2.2

end DifferentialGeometry.RicciFlow.LongTime

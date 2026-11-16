module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.ConstrainedInfimum
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenSubmanifoldTransport

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem lipschitz_liftToOpen [T3Space N] (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (O : TopologicalSpace.Opens N) {V : C(closedDisk, N)} (hVO : Set.range V ⊆ O) {L : ℝ≥0}
    (hV : ∀ z w, riemannianEDistOf G (V z) (V w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ K' : ℝ≥0, ∀ z w, riemannianEDistOf (G.restrictOpen O) (liftToOpen V hVO z)
      (liftToOpen V hVO w) ≤ (K' : ℝ≥0∞) * edist z w := by
  obtain ⟨K, hK⟩ := exists_lipschitz_liftToOpen G O hVO hV
  exact ⟨K, fun z w => by simpa [liftToOpen] using hK z w⟩

section Component

variable (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
  (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))
  {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ}
  (hdρ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y (X y) = -β (ρ y))
  (hβ0 : ∀ r, 0 ≤ β r) (hβ1 : ∀ r, β r ≤ 1) {a b : ℝ}
  (hβeq : ∀ r, a ≤ r → r ≤ b → β r = 1)

include hρ hdρ hβ0 hβ1 hβeq in
theorem collarProj_mem_interior_of_mem {K : Set N} (hKcl : IsClosed K) {hi : ℝ}
    (hhib : hi ≤ b) (hKρ : K ⊆ {x | ρ x ≤ hi}) (hfr : frontier K ⊆ {x | ρ x = hi})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ hi} → (S ∩ K).Nonempty → S ⊆ K)
    {c : ℝ} (hac : a ≤ c) (hchi : c < hi) {y : N} (hy : y ∈ K) :
    collarProj X hXc ρ c y ∈ interior K := by
  exact collarProj_mem_interior_of_mem_of_rho_le X hXc hρ hdρ hβ0 hβ1 hβeq hKcl hhib
    hy (hKρ hy) hfr hKcomp hac hchi

end Component

theorem inf_K_eq_inf_Ko [T3Space N] (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {b δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hcpt : IsCompact {x | ρ x ≤ -b + η})
    (hcoll : ∀ x, -b - δ ≤ ρ x → ρ x ≤ -b → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun G ρ x v v)
    {K : Set N} (hKcl : IsClosed K) (hKρ : K ⊆ {x | ρ x ≤ -b})
    (hfr : frontier K ⊆ {x | ρ x = -b})
    (hKcomp : ∀ S : Set N, IsPreconnected S → S ⊆ {x | ρ x ≤ -b} → (S ∩ K).Nonempty → S ⊆ K)
    (Ko : TopologicalSpace.Opens N) (hKo : (Ko : Set N) = interior K) {Γ : freeLoop Ko}
    (hΓρ : ∀ θ, ρ (Γ θ : N) < -b - δ) :
    let ι : C(Ko, N) := ⟨Subtype.val, continuous_subtype_val⟩
    let SK : Set C(closedDisk, N) := {v | Set.range v ⊆ K ∧ DiskWeakJordanTrace (ι.comp Γ) v ∧
      ∃ L : ℝ≥0, ∀ z w, riemannianEDistOf G (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w}
    let SKo : Set C(closedDisk, Ko) := {w | DiskWeakJordanTrace Γ w ∧
      ∃ L : ℝ≥0, ∀ z z', riemannianEDistOf (G.restrictOpen Ko) (w z) (w z') ≤
        (L : ℝ≥0∞) * edist z z'}
    (∀ v ∈ SK, ∃ w ∈ SKo, riemannianDiskArea (G.restrictOpen Ko) w ≤ riemannianDiskArea G v) ∧
    (∀ w ∈ SKo, ι.comp w ∈ SK ∧
      riemannianDiskArea G (ι.comp w) = riemannianDiskArea (G.restrictOpen Ko) w) ∧
    sInf ((fun v : C(closedDisk, N) => riemannianDiskArea G v) '' SK) =
      sInf ((fun w : C(closedDisk, Ko) => riemannianDiskArea (G.restrictOpen Ko) w) '' SKo) := by
  intro ι SK SKo
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨hvK, hvt, hvL⟩
    obtain ⟨w, hwt, hwL, hle⟩ := exists_area_le_of_mem_constrained_disk G hρ hδ hη hcpt hcoll
      hKcl hKρ hfr hKcomp Ko hKo hΓρ hvK hvt hvL
    exact ⟨w, ⟨hwt, hwL⟩, hle⟩
  · rintro w ⟨hwt, L, hwL⟩
    refine ⟨⟨?_, diskWeakJordanTrace_comp_val (fun θ => rfl) hwt, L, fun z z' =>
      (riemannianEDistOf_le_restrictOpen G Ko (w z) (w z')).trans (hwL z z')⟩, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact interior_subset (show ((w z : Ko) : N) ∈ interior K by rw [← hKo]; exact (w z).2)
    · exact (riemannianDiskArea_restrictOpen G Ko w).symm
  · exact sInf_area_image_eq_sInf_interior G hρ hδ hη hcpt hcoll hKcl hKρ hfr hKcomp Ko hKo hΓρ

section ConvexContainer

open TopologicalSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [SecondCountableTopology M]

omit [T3Space M] [SecondCountableTopology M] in
private theorem preimage_component_isPreconnected_subset {U : Opens M} {ρ : M → ℝ} {c : ℝ}
    (x₀ : M) (S : Set U) (hS : IsPreconnected S) (hSρ : S ⊆ {x : U | ρ x ≤ c})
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
private theorem isCompact_sublevel_zero_U {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ)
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

theorem exists_confined_morrey_disk_of_convex_container (hdim : Module.finrank ℝ E = 3)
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

theorem inf_K_eq_inf_Ko_of_convex_container (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {ρ : M → ℝ}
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

end ConvexContainer

end DifferentialGeometry.Geometry

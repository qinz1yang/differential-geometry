module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckEssentiality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornNeckRetention
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornReparametrization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornScalarLevel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCutRetention
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoffRemainingFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckTubeIndexBridge
public import DifferentialGeometry.Geometry.Neck.CutCore
public import DifferentialGeometry.Geometry.Neck.InwardDatumChart
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.SphereMatching
public import DifferentialGeometry.Topology.Manifold.PositiveCylinderSupported
public import DifferentialGeometry.Topology.SphereSeparation.PositiveProductBand

@[expose] public section

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.SphereSeparation

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_horn_neck_supported_sphere_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
          δ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ Θ : neckCentralOpen δ → positiveHornDomain,
            IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ →
            (∀ z, P.horn c e (Θ z).val =
              N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) →
            ∀ {ρ a b : ℝ}, 0 < a → ρ < a → a < b →
              (∀ z, b < (Θ z).val.2) →
              ∃ (F : NeckCylinder ≃ₘ⟮NeckCylinderModel,NeckCylinderModel⟯ NeckCylinder)
                (η : Diffeomorph (𝓡 2) (𝓡 2) (Sphere 2) (Sphere 2) ∞),
                (∀ q : Sphere 2, F (η q,a) =
                  (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                    inv_pos.mpr N.delta_pos⟩).val) ∧
                ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                  EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hseparate⟩ := exists_horn_neck_end_separation_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c e δ k N hδ hk Θ hΘ hmap ρ a b ha hρa hab hdepth
  obtain ⟨p,R,hR,hfrontl,hfrontr,hcll,hclr,hK,hcompact,hlo,hhi,hband⟩ :=
    hseparate P hε c e N hδ hk Θ hΘ hmap
  let s : Sphere 2 → neckCentralOpen δ := fun q =>
    ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  have hs : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ s := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    have hid : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞
        (Prod.fst ∘ fun q : Sphere 2 => (q,(0 : ℝ))) := IsSmoothEmbedding.id
    exact hid.of_comp (J := NeckCylinderModel) (by simp)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hσ : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ (Θ ∘ s) := hΘ.comp hs (by simp)
  have hleft : range (Θ ∘ s) ⊆ closure p.left := by rw [hcll]; exact subset_union_right
  have hright : range (Θ ∘ s) ⊆ closure p.right := by rw [hclr]; exact subset_union_right
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have hlow : ∀ q : positiveHornDomain, q.val.2 < b → q ∈ p.left := by
    have h := p.lower_band_subset_left_of_separator_above (Real.exp_pos (-R)) hlo
      (r := b) (by rintro z ⟨q,rfl⟩; exact hdepth (s q))
    exact fun q hq => h q hq.le
  obtain ⟨F,η,hF,K,hKc,hKρ,hfix,hfixi⟩ :=
    exists_supported_diffeomorph_matching_positive_cylinder_sphere
      (Θ ∘ s) hσ p hleft hright hK ha hρa hab hlow (fun q => hdepth (s q))
  exact ⟨F,η,hF,K,hKc,hKρ,hfix,hfixi⟩

theorem exists_deep_horn_neck_supported_sphere_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (_ : c ∈ P.component)
          (e : P.hornIndex c) {ρ a b : ℝ}, 0 < a → ρ < a → a < b →
          ∃ Q : ℝ, 0 < Q ∧ ∀ {δ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ k),
            δ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k → N.center ∈ TerminalCorePresentation.hornHalfRange P c e →
              Q < N.scale →
            ∃ (Θ : neckCentralOpen δ → positiveHornDomain)
              (F : NeckCylinder ≃ₘ⟮NeckCylinderModel,NeckCylinderModel⟯ NeckCylinder)
              (η : Diffeomorph (𝓡 2) (𝓡 2) (Sphere 2) (Sphere 2) ∞),
              IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ ∧
              (∀ z, P.horn c e (Θ z).val =
                N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ) z)) ∧
              (∀ z, b < (Θ z).val.2) ∧
              (∀ q : Sphere 2, F (η q,a) =
                (Θ ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),
                  inv_pos.mpr N.delta_pos⟩).val) ∧
              ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hseparate⟩ := exists_deep_horn_neck_end_separation_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c hc e ρ a b ha hρa hab
  obtain ⟨Q,hQ,hcoords⟩ := hseparate P hε c hc e b
  refine ⟨Q,hQ,?_⟩
  intro δ k N hδ hk hcenter hscale
  obtain ⟨Θ,hΘ,hmap,hdepth,p,R,hR,hfrontl,hfrontr,hcll,hclr,hK,hcompact,hlo,hhi,hband⟩ :=
    hcoords N hδ hk hcenter hscale
  let s : Sphere 2 → neckCentralOpen δ := fun q =>
    ⟨(q,0),mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  have hs : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ s := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    have hid : IsSmoothEmbedding (𝓡 2) (𝓡 2) ∞
        (Prod.fst ∘ fun q : Sphere 2 => (q,(0 : ℝ))) := IsSmoothEmbedding.id
    exact hid.of_comp (J := NeckCylinderModel) (by simp)
      (contMDiff_id.prodMk contMDiff_const) contMDiff_fst
  have hσ : IsSmoothEmbedding (𝓡 2) NeckCylinderModel ∞ (Θ ∘ s) := hΘ.comp hs (by simp)
  have hleft : range (Θ ∘ s) ⊆ closure p.left := by rw [hcll]; exact subset_union_right
  have hright : range (Θ ∘ s) ⊆ closure p.right := by rw [hclr]; exact subset_union_right
  let : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  have hlow : ∀ q : positiveHornDomain, q.val.2 < b → q ∈ p.left := by
    have h := p.lower_band_subset_left_of_separator_above (Real.exp_pos (-R)) hlo
      (r := b) (by rintro z ⟨q,rfl⟩; exact hdepth (s q))
    exact fun q hq => h q hq.le
  obtain ⟨F,η,hF,K,hKc,hKρ,hfix,hfixi⟩ :=
    exists_supported_diffeomorph_matching_positive_cylinder_sphere
      (Θ ∘ s) hσ p hleft hright hK ha hρa hab hlow (fun q => hdepth (s q))
  exact ⟨Θ,F,η,hΘ,hmap,hdepth,hF,K,hKc,hKρ,hfix,hfixi⟩

theorem exists_horn_neck_collar_matching_of_deep_coordinates :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c)
          {δ₀ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ₀ k),
          δ₀ ≤ ε → ⌈ε⁻¹⌉₊ ≤ k →
          ∀ Θ : neckCentralOpen δ₀ → positiveHornDomain,
            IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ Θ →
            (∀ z, P.horn c e (Θ z).val =
              N.chart (TopologicalSpace.Opens.inclusion (neckCentralOpen_le_buffer δ₀) z)) →
            ∀ {ρ δ : ℝ}, 0 ≤ ρ → 0 < δ → δ⁻¹ + 1 < δ₀⁻¹ →
              (∀ z, ρ + δ⁻¹ + 3 < (Θ z).val.2) →
              ∃ a : ℝ, ρ + δ⁻¹ < a ∧
                ∃ (β : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) (σ : ℝ),
                  (β = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨
                    β = sphereAntipodalDiffeomorph (n := 2)) ∧
                  (σ = 1 ∨ σ = -1) ∧
                  ∃ F : NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder,
                    (∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                      ∃ hq : (β q,σ*s) ∈ neckBuffer δ₀,
                        0 < (F (q,a+s)).2 ∧
                        P.horn c e (F (q,a+s)) = N.chart ⟨(β q,σ*s),hq⟩) ∧
                    ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                      EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_horn_neck_supported_sphere_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c e δ₀ k N hδε hk Θ hΘ hmap ρ δ hρ hδpos hfit hdepth
  let r := δ⁻¹
  let R := r + 1 / 2
  let a := ρ + R + 1
  let b := a + 1
  have hr : 0 < r := inv_pos.mpr hδpos
  have hrR : r < R := by dsimp only [R]; linarith
  have ha : 0 < a := by dsimp only [a]; linarith
  have hρa : ρ + R < a := by dsimp only [a]; linarith
  have hab : a < b := by dsimp only [b]; linarith
  have hbdepth : b < ρ + δ⁻¹ + 3 := by dsimp only [b,a,R,r]; linarith
  obtain ⟨F₀,η,hzero,K₀,hK₀,hK₀ρ,hfix₀,hfixi₀⟩ :=
    hmatch P hε c e N hδε hk Θ hΘ hmap (ρ := ρ) ha (by linarith) hab
      (fun z => hbdepth.trans (hdepth z))
  have hsource : univ ×ˢ Icc (-R) R ⊆ (neckCentralOpen δ₀ : Set NeckCylinder) := by
    intro q hq
    have hR : R < δ₀⁻¹ := by dsimp only [R,r]; linarith
    exact ⟨mem_univ _,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hz (q : Sphere 2) : (q,(0 : ℝ)) ∈ neckCentralOpen δ₀ :=
    ⟨mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  let f : neckCentralOpen δ₀ → NeckCylinder := fun q => (Θ q).val
  have hf : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ f :=
    isSmoothEmbedding_fromOpen NeckCylinderModel NeckCylinderModel positiveHornDomain Θ hΘ
  have hdepth' : ∀ q : neckCentralOpen δ₀, q.val ∈ univ ×ˢ Icc (-R) R → ρ < (f q).2 := by
    intro q _
    exact lt_trans (by change ρ < ρ + r + 3; linarith) (hdepth q)
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    exists_reflected_supported_collar_matching_of_embedding (neckCentralOpen δ₀) f hf F₀ η
      hr hrR hρa hsource hz hzero hdepth' K₀ hK₀ hK₀ρ hfix₀
  refine ⟨a,by change ρ + r < a; linarith,β,σ,hβ,hσ,F,?_,K,hK,hKρ,hfix,hfixi⟩
  intro q s hs
  obtain ⟨hq,heq⟩ := hF (q,s) hs
  refine ⟨neckCentralOpen_le_buffer δ₀ hq,?_,?_⟩
  · rw [heq]
    exact (Θ ⟨(β q,σ*s),hq⟩).property.2
  · rw [heq]
    exact hmap ⟨(β q,σ*s),hq⟩

theorem exists_deep_horn_neck_collar_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ (c : ConnectedComponents D.slab.terminalRegularOpen) (_ : c ∈ P.component)
          (e : P.hornIndex c) (ρ : ℝ) {δ : ℝ}, 0 < δ →
          ∃ a Q : ℝ, ρ + δ⁻¹ < a ∧ 0 < Q ∧
            ∀ {δ₀ : ℝ} {k : ℕ} (N : NormalizedNeck D.terminal.metric δ₀ k),
              δ₀ ≤ ε → ⌊ε⁻¹⌋₊ + 1 ≤ k →
              N.center ∈ TerminalCorePresentation.hornHalfRange P c e → Q < N.scale →
              δ⁻¹ + 1 < δ₀⁻¹ →
              ∃ (β : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) (σ : ℝ),
                (β = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨ β = sphereAntipodalDiffeomorph (n :=
                  2)) ∧
                (σ = 1 ∨ σ = -1) ∧
                ∃ F : NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder,
                  (∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                    ∃ hq : (β q,σ*s) ∈ neckBuffer δ₀,
                      0 < (F (q,a+s)).2 ∧
                      P.horn c e (F (q,a+s)) = N.chart ⟨(β q,σ*s),hq⟩) ∧
                  ∃ K : Set NeckCylinder, IsCompact K ∧ K ⊆ univ ×ˢ Ioi ρ ∧
                    EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_deep_horn_neck_supported_sphere_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε c hc e ρ δ hδpos
  let r := δ⁻¹
  let R := r+1/2
  let a := max ρ 0+R+1
  let b := a+1
  have hr : 0 < r := inv_pos.mpr hδpos
  have hrR : r < R := by dsimp only [R]; linarith
  have ha : 0 < a := by dsimp only [a]; linarith [le_max_right ρ 0]
  have hρa : ρ+R < a := by dsimp only [a]; linarith [le_max_left ρ 0]
  have hab : a < b := by dsimp only [b]; linarith
  obtain ⟨Q,hQ,hN⟩ := hmatch P hε c hc e ha (by linarith) hab
  refine ⟨a,Q,by change ρ+r < a; linarith,hQ,?_⟩
  intro δ₀ k N hδε hk hcenter hscale hfit
  obtain ⟨Θ,F₀,η,hΘ,hmap,hdepth,hzero,K₀,hK₀,hK₀ρ,hfix₀,hfixi₀⟩ :=
    hN N hδε hk hcenter hscale
  have hsource : univ ×ˢ Icc (-R) R ⊆ (neckCentralOpen δ₀ : Set NeckCylinder) := by
    intro q hq
    have hR : R < δ₀⁻¹ := by dsimp only [R,r]; linarith
    exact ⟨mem_univ _,by linarith [hq.2.1],by linarith [hq.2.2]⟩
  have hz (q : Sphere 2) : (q,(0 : ℝ)) ∈ neckCentralOpen δ₀ :=
    ⟨mem_univ _,neg_lt_zero.mpr (inv_pos.mpr N.delta_pos),inv_pos.mpr N.delta_pos⟩
  let f : neckCentralOpen δ₀ → NeckCylinder := fun q => (Θ q).val
  have hf : IsSmoothEmbedding NeckCylinderModel NeckCylinderModel ∞ f :=
    isSmoothEmbedding_fromOpen NeckCylinderModel NeckCylinderModel positiveHornDomain Θ hΘ
  have hdepth' : ∀ q : neckCentralOpen δ₀, q.val ∈ univ ×ˢ Icc (-R) R → ρ < (f q).2 := by
    intro q _
    exact lt_trans (by dsimp only [b]; linarith) (hdepth q)
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    exists_reflected_supported_collar_matching_of_embedding (neckCentralOpen δ₀) f hf F₀ η
      hr hrR hρa hsource hz hzero hdepth' K₀ hK₀ hK₀ρ hfix₀
  refine ⟨β,σ,hβ,hσ,F,?_,K,hK,hKρ,hfix,hfixi⟩
  intro q s hs
  obtain ⟨hq,heq⟩ := hF (q,s) hs
  refine ⟨neckCentralOpen_le_buffer δ₀ hq,?_,?_⟩
  · rw [heq]
    exact (Θ ⟨(β q,σ*s),hq⟩).property.2
  · rw [heq]
    exact hmap ⟨(β q,σ*s),hq⟩

theorem exists_common_scale_horn_collar_matching_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ}, 0 < δ → δ⁻¹+1 < ε⁻¹ →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
            (N : ∀ c e, NormalizedNeck D.terminal.metric (δ₀ c e) (k c e)),
            ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y,t c e) ∧
              (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊+1 ≤ k c e ∧
              ∃ (a : ℝ) (β : Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2) (σ : ℝ),
                (P.hornCollar c e).radius+δ⁻¹ < a ∧
                (β = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨ β = sphereAntipodalDiffeomorph (n := 2)) ∧
                (σ = 1 ∨ σ = -1) ∧
                ∃ F : NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder,
                  (∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                    ∃ hq : (β q,σ*s) ∈ neckBuffer (δ₀ c e),
                      0 < (F (q,a+s)).2 ∧
                      P.horn c e (F (q,a+s)) = (N c e).chart ⟨(β q,σ*s),hq⟩) ∧
                  ∃ K : Set NeckCylinder, IsCompact K ∧
                    K ⊆ univ ×ˢ Ioi (P.hornCollar c e).radius ∧
                    EqOn F id Kᶜ ∧ EqOn F.symm id Kᶜ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_deep_horn_neck_collar_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε δ hδpos hfit
  classical
  have hc (c : ConnectedComponents D.slab.terminalRegularOpen) (e : P.hornIndex c) : c ∈ P.component := by
    by_contra hn
    exact (P.hornIndex_empty c hn).false e
  choose a C ha _ hC using fun c e =>
    hmatch P hε c (hc c e) e (P.hornCollar c e).radius hδpos
  let J := Σ c : P.component,P.hornIndex c.val
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  have : Finite J := inferInstance
  obtain ⟨B,hB⟩ := (finite_range (fun j : J => C j.1.val j.2)).bddAbove
  let Q₀ := max (max B (Λ*(P.coreRadius^2)⁻¹)) 0+1
  refine ⟨Q₀,by dsimp only [Q₀]; positivity,?_⟩
  intro Q hQ y
  have hQbase : Λ*(P.coreRadius^2)⁻¹ < Q := by
    have h₁ := le_max_right B (Λ*(P.coreRadius^2)⁻¹)
    have h₂ := le_max_left (max B (Λ*(P.coreRadius^2)⁻¹)) 0
    dsimp only [Q₀] at hQ
    linarith
  obtain ⟨t,δ₀,k,N,hN⟩ := P.exists_neck_family_scale_eq y hQbase
  refine ⟨t,δ₀,k,N,?_⟩
  intro c e
  obtain ⟨ht,hcenter,hscale,hδε,hk⟩ := hN c e
  have hCQ : C c e < (N c e).scale := by
    have hCB := hB (mem_range_self (⟨⟨c,hc c e⟩,e⟩ : J))
    have h₁ := le_max_left B (Λ*(P.coreRadius^2)⁻¹)
    have h₂ := le_max_left (max B (Λ*(P.coreRadius^2)⁻¹)) 0
    rw [hscale]
    dsimp only [Q₀] at hQ
    change C c e ≤ B at hCB
    linarith
  have hcenter' : (N c e).center ∈ TerminalCorePresentation.hornHalfRange P c e := by
    rw [hcenter]
    exact ⟨⟨(y,t c e),ht.le⟩,rfl⟩
  have hfit₀ : δ⁻¹+1 < (δ₀ c e)⁻¹ := hfit.trans_le (inv_anti₀ (N c e).delta_pos hδε)
  obtain ⟨β,σ,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩ :=
    hC c e (N c e) hδε hk hcenter' hCQ hfit₀
  exact ⟨ht,hcenter,hscale,hδε,hk,a c e,β,σ,ha c e,hβ,hσ,F,hF,K,hK,hKρ,hfix,hfixi⟩

theorem exists_common_scale_reparametrized_horn_necks_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ}, 0 < δ → δ⁻¹+1 < ε⁻¹ →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
            (N : ∀ c e, NormalizedNeck D.terminal.metric (δ₀ c e) (k c e))
            (a : ∀ c, P.hornIndex c → ℝ)
            (β : ∀ c, P.hornIndex c → Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Sphere 2)
            (γ : ∀ c, P.hornIndex c → ℝ)
            (F : ∀ c, P.hornIndex c → NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder), q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            P'.core = P.core ∧
            ∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y,t c e) ∧
              (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊+1 ≤ k c e ∧
              (P.hornCollar c e).radius+δ⁻¹ < a c e ∧
              (β c e = Diffeomorph.refl (𝓡 2) (Sphere 2) ∞ ∨ β c e = sphereAntipodalDiffeomorph (n := 2)) ∧
              (γ c e = 1 ∨ γ c e = -1) ∧
              (range (fun q : HalfNeckCylinder => P'.horn c e q.val) =
                range (fun q : HalfNeckCylinder => P.horn c e q.val)) ∧
              ∀ (q : Sphere 2) (s : ℝ), |s| ≤ δ⁻¹ →
                ∃ hq : (β c e q,γ c e*s) ∈ neckBuffer (δ₀ c e),
                  P'.horn c e (q,a c e-s) = (N c e).chart ⟨(β c e q,γ c e*s),hq⟩ := by
  obtain ⟨eta,heta,hmatch⟩ := exists_common_scale_horn_collar_matching_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε δ hδpos hfit
  obtain ⟨Q₀,hQ₀,hQ⟩ := hmatch P hε hδpos hfit
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQlt y
  obtain ⟨t,δ₀,k,N,hN⟩ := hQ Q hQlt y
  classical
  choose a β σ ha hβ hσ F hchart K hK hKρ hfix hfixi using fun c e => (hN c e).2.2.2.2.2
  let γ : ∀ c, P.hornIndex c → ℝ := fun c e => -(σ c e)
  have hfixed (c) (e : P.hornIndex c) (q : NeckCylinder)
      (hq : q.2 ≤ (P.hornCollar c e).radius) : F c e q = q :=
    hfix c e (fun hqK => (not_lt_of_ge hq) (hKρ c e hqK).2)
  refine ⟨t,δ₀,k,N,a,β,γ,F,K,hK,hfixed,hfix,rfl,?_⟩
  intro c e
  obtain ⟨ht,hcenter,hscale,hδε,hk,hrest⟩ := hN c e
  refine ⟨ht,hcenter,hscale,hδε,hk,ha c e,hβ c e,?_,
    P.reparametrizeHornsOfCompactSupport_range F hfixed K hK hfix c e,?_⟩
  · rcases hσ c e with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl (by dsimp only [γ]; rw [h]; norm_num)
  · intro q s hs
    obtain ⟨hq,hpos,heq⟩ := hchart c e q (-s) (by simpa only [abs_neg] using hs)
    have hsign : σ c e*(-s) = γ c e*s := by dsimp only [γ]; ring
    have hq' : (β c e q,γ c e*s) ∈ neckBuffer (δ₀ c e) := hsign ▸ hq
    refine ⟨hq',?_⟩
    change P.horn c e (F c e (q,a c e-s)) = _
    have hsub : (⟨(β c e q,σ c e*(-s)),hq⟩ : neckBuffer (δ₀ c e)) =
        ⟨(β c e q,γ c e*s),hq'⟩ := Subtype.ext (Prod.ext rfl hsign)
    simpa only [sub_eq_add_neg] using heq.trans (congrArg (N c e).chart hsub)

private local instance {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ) :
    Finite P.HornCutIndex := by
  let : Finite P.component := P.component_finite.to_subtype
  let (c : P.component) : Finite (P.hornIndex c.val) := P.hornIndex_finite c.val
  infer_instance

theorem exists_common_scale_oriented_horn_necks_tolerance :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ {D : OneStepIncoming.{u}} {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ),
        ε ≤ eta → ∀ {δ : ℝ} (_ : ε ≤ δ) (hδ1 : δ < 1), δ⁻¹+2 < ε⁻¹ →
        ∃ Q₀ : ℝ, 0 < Q₀ ∧ ∀ Q : ℝ, Q₀ < Q → ∀ y : Sphere 2,
          ∃ (t δ₀ : ∀ c, P.hornIndex c → ℝ) (k : ∀ c, P.hornIndex c → ℕ)
            (N : ∀ c e, NormalizedNeck D.terminal.metric (δ₀ c e) (k c e))
            (hδ : ∀ c e, δ₀ c e ≤ δ)
            (a : ∀ c, P.hornIndex c → ℝ)
            (F : ∀ c, P.hornIndex c → NeckCylinder ≃ₘ⟮NeckCylinderModel, NeckCylinderModel⟯ NeckCylinder)
            (K : ∀ c, P.hornIndex c → Set NeckCylinder)
            (hK : ∀ c e, IsCompact (K c e))
            (hfix : ∀ c e (q : NeckCylinder), q.2 ≤ (P.hornCollar c e).radius → F c e q = q)
            (hF : ∀ c e, EqOn (F c e) id (K c e)ᶜ),
            let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
            let N' := fun j : P'.HornCutIndex => (N j.1.val j.2).monoDelta (hδ j.1.val j.2) hδ1
            P'.core = P.core ∧
            (∀ c e, 0 < t c e ∧ (N c e).center = P.horn c e (y,t c e) ∧
              (N c e).scale = Q ∧ δ₀ c e ≤ ε ∧ ⌊ε⁻¹⌋₊+1 ≤ k c e) ∧
            ∃ (e : P'.HornCutIndex → ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace)
              (he : ∀ j, sphereDiffeo (n := 2) (e j) spherePoint = (N' j).sphereMark)
              (side : P'.HornCutIndex → Bool)
              (ν : P'.HornCutIndex → Sphere 2 ≃ Sphere 2),
              let d := fun j => (N' j).rotatedDatum (e j) (he j) (side j)
              (∀ j, LinearMap.det (e j).toLinearMap = 1) ∧
              (∀ c e, δ⁻¹+1 < a c e) ∧
              (∀ j (q : bufferedCylinder δ),
                (d j).oriented.map q = P'.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2)) ∧
              let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j).oriented
              ∃ (hf : ∀ j, _root_.Topology.IsOpenEmbedding (f j))
                (hd : Pairwise fun i j => Disjoint (range (f i)) (range (f j))),
                (∀ j side, cuttingSphereComponent (fun j => (d j).precision_pos) f hf hd (j,side) ∈
                  scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f (P'.coreRadius^2)⁻¹ ↔
                  side = true) ∧
                MapsTo (Subtype.val : cutCore f → D.stage.Carrier)
                  (retainedCore f (scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
                    (P'.coreRadius^2)⁻¹)) D.slab.terminalRegularOpen := by
  obtain ⟨eta,heta,hmatching⟩ := exists_common_scale_reparametrized_horn_necks_tolerance
  refine ⟨eta,heta,?_⟩
  intro D ε Λ P hε δ hεδ hδ1 hfit
  have hδpos : 0 < δ := P.epsilon_pos.trans_le hεδ
  let δw := (δ⁻¹+1)⁻¹
  have hδw : 0 < δw := inv_pos.mpr (by positivity)
  have hδwi : δw⁻¹ = δ⁻¹+1 := inv_inv _
  have hfitw : δw⁻¹+1 < ε⁻¹ := by rw [hδwi]; linarith
  obtain ⟨Q₀,hQ₀,hfamily⟩ := hmatching P hε hδw hfitw
  refine ⟨Q₀,hQ₀,?_⟩
  intro Q hQ y
  obtain ⟨t,δ₀,k,N,a,β,γ,F,K,hK,hfix,hF,hcore,hdata⟩ := hfamily Q hQ y
  let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
  let hδ : ∀ c e, δ₀ c e ≤ δ := fun c e => (hdata c e).2.2.2.1.trans hεδ
  let N' := fun j : P'.HornCutIndex => (N j.1.val j.2).monoDelta (hδ j.1.val j.2) hδ1
  have hγ (j : P'.HornCutIndex) : γ j.1.val j.2 = 1 ∨ γ j.1.val j.2 = -1 :=
    (hdata j.1.val j.2).2.2.2.2.2.2.2.1
  choose side hside using fun j : P'.HornCutIndex => NormalizedNeck.exists_side_of_axial_sign
    (γ j.1.val j.2) (sq_eq_one_iff.mpr (hγ j))
  have hrotation (j : P'.HornCutIndex) : ∃ e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace,
      LinearMap.det e.toLinearMap = 1 ∧ sphereDiffeo (n := 2) e spherePoint = (N' j).sphereMark := by
    obtain ⟨e,hdet,he,_⟩ := (N' j).exists_rotatedDatum (side j)
    exact ⟨e,hdet,he⟩
  choose e hdet he using hrotation
  let d := fun j : P'.HornCutIndex => (N' j).rotatedDatum (e j) (he j) (side j)
  let ν := fun j : P'.HornCutIndex =>
    ((sphereDiffeo (n := 2) (e j)).toEquiv.trans (β j.1.val j.2).toEquiv.symm)
  have ham (c) (e : P'.hornIndex c) : δ⁻¹+1 < a c e := by
    have hh := (hdata c e).2.2.2.2.2.1
    rw [hδwi] at hh
    have hp := (P.hornCollar c e).radius_pos
    linarith
  have hm (j : P'.HornCutIndex) (q : bufferedCylinder δ) :
      (d j).oriented.map q = P'.horn j.1.val j.2 (ν j q.val.1, a j.1.val j.2 - q.val.2) := by
    have hwidth : |q.val.2| ≤ δw⁻¹ := by
      rw [hδwi]
      exact abs_le.mpr ⟨by linarith [q.property.1],q.property.2.le⟩
    obtain ⟨hmem,hmap⟩ := (hdata j.1.val j.2).2.2.2.2.2.2.2.2.2
      (ν j q.val.1) q.val.2 hwidth
    rw [hmap,normalizedDatum.oriented_map,NormalizedNeck.rotatedDatum_map]
    change (N j.1.val j.2).chart _ = _
    apply congrArg (N j.1.val j.2).chart
    apply Subtype.ext
    change (bufferedCylinderRotation δ (e j)
      (bufferedCylinderOrientation δ (d j).retainedSign (d j).retainedSign_sq q)).val =
      (β j.1.val j.2 (ν j q.val.1),γ j.1.val j.2*q.val.2)
    rw [bufferedCylinderRotation_apply,bufferedCylinderOrientation_apply]
    have hs : (d j).retainedSign = γ j.1.val j.2 := hside j
    rw [hs]
    exact Prod.ext ((β j.1.val j.2).apply_symm_apply _).symm rfl
  refine ⟨t,δ₀,k,N,hδ,a,F,K,hK,hfix,hF,hcore,?_,e,he,side,ν,hdet,ham,hm,?_⟩
  · intro c e
    exact ⟨(hdata c e).1,(hdata c e).2.1,(hdata c e).2.2.1,(hdata c e).2.2.2.1,(hdata c e).2.2.2.2.1⟩
  · exact P'.retained_oriented_neck_family_of_horn_matching hδpos hδ1 a ham _ _ d ν hm

end DifferentialGeometry.RicciFlow.Surgery.Topology

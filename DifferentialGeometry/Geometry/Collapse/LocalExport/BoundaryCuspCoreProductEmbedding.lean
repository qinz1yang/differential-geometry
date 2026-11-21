module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.InnerCollarProduct
public import DifferentialGeometry.Topology.Ehresmann.Interval
public import DifferentialGeometry.Topology.Embedding.CrossModelInstances
public import DifferentialGeometry.Topology.Embedding.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.RegularLevel.BoundarySublevelProductEmbedding
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspCoreOnChain
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CertificateParts

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

universe u

theorem range_iccEnd_eq {T X : Type*} {Φ : T × Icc (0 : ℝ) 1 → X} {C Bd : Set X}
    (hrange : range Φ = C) (hBd : Bd ⊆ C) (s : Bool)
    (hlab : ∀ p, Φ p ∈ Bd ↔ (p.2 : ℝ) = (iccEnd s : ℝ)) :
    (range fun t => Φ (t, iccEnd s)) = Bd := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (hlab _).mpr rfl
  · intro hx
    have hxC : x ∈ range Φ := hrange ▸ hBd hx
    obtain ⟨p, rfl⟩ := hxC
    refine ⟨p.1, ?_⟩
    have hp : p.2 = iccEnd s := Subtype.ext ((hlab p).mp hx)
    change Φ (p.1, iccEnd s) = Φ p
    rw [← hp]

namespace BoundaryCollar

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ}
  {A : ℝ → ℝ} {w₀ ε : ℝ} {P : BoundaryCollar W g K A w₀ ε} {b : Fin P.cusp.count}

theorem cuspCore_product_embedding (hε : ε ≤ 1 / 1000)
    {u v : Fin P.cusp.count → W.Carrier → ℝ} (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃ : 0 ≤ c₃) (hR : 80 * εd + 102 / 100 * c₃ < 1)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w)) :
    ∃ Φ : Topology.Torus × Icc (0 : ℝ) 1 → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧
        range Φ = P.cuspCore b u v ∧
        (∀ p, Φ p ∈ P.cusp.component b ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, Φ p ∈ P.cuspFront b u v ↔ (p.2 : ℝ) = 1) ∧
        P.cusp.component b ⊆ P.cuspCore b u v ∧
        P.cuspFront b u v ⊆ P.cuspCore b u v := by
  have ha39 := P.levelBase_lt_thirtyNine b
  have har : P.levelBase b < 40 := by linarith
  have hF := P.contMDiff_coreLevel b hu
  have hreg : ∀ x, P.coreLevel b (u b) x ≤ 40 →
      mfderiv W.model 𝓘(ℝ, ℝ) (P.coreLevel b (u b)) x ≠ 0 := fun x hx =>
    P.mfderiv_coreLevel_ne_zero b hε hu hc₃ hR (fun y _ => (hBI y).1) hBD hx
  have hr := P.exists_coreLevel_eq_forty b hu
  have hXa : ∀ x ∈ P.cusp.component b, P.coreLevel b (u b) x = P.levelBase b :=
    fun x hx => P.coreLevel_eq_levelBase b (u b) hx
  have hbd : ∀ x, W.model.IsBoundaryPoint x → P.coreLevel b (u b) x ≤ 40 →
      x ∈ P.cusp.component b := fun x hx hle =>
    P.mem_component_of_isBoundaryPoint hεd hBI hBFM hx hle
  obtain ⟨Φ, hΦ, hrange, hΦF, hΦX⟩ :=
    (P.cusp.collar b).exists_sublevel_embedding_torus_unitIcc har hF hreg hr hXa hbd
  rw [P.cuspCore_eq hεd hBI hBFM, P.cuspFront_eq hεd hBI hBFM]
  refine ⟨Φ, hΦ, hrange, hΦX, fun p => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · change P.coreLevel b (u b) (Φ p) = 40 ↔ _
    rw [hΦF]
    constructor
    · intro h
      have h1 : (40 - P.levelBase b) * ((p.2 : ℝ) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith
    · intro h
      rw [h]
      ring
  · change P.coreLevel b (u b) x ≤ 40
    rw [hXa x hx]
    exact har.le
  · exact le_of_eq hx

theorem cuspCore_labelled_product_embedding (hε : ε ≤ 1 / 1000)
    {u v : Fin P.cusp.count → W.Carrier → ℝ} (hu : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (u b))
    {εd c₃ : ℝ} (hεd : εd < 1 / 1000000) (hc₃ : 0 ≤ c₃) (hR : 80 * εd + 102 / 100 * c₃ < 1)
    (hBI : ∀ x, |u b x - (P.block b x).1| < εd ∧ |v b x - (P.block b x).2| < εd)
    (hBFM : ∀ x ∈ P.safeBand b, v b x = 1)
    (hBD : ∀ x ∈ P.collarBand b, 38 ≤ P.height b x → P.height b x ≤ 42 →
      ∀ w : TangentSpace W.model x, |mvfderiv W.model (fun y => u b y - P.height b y) x w| ≤
        c₃ * Real.sqrt (g.inner x w w)) :
    ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (P.cuspCore b u v),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (P.cuspCore b u v) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : P.cuspCore b u v => (y : W.Carrier)) ∧
      (∀ y : P.cuspCore b u v, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ P.cusp.component b ∨ (y : W.Carrier) ∈ P.cuspFront b u v)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (0 : ℝ) 1)
          (P.cuspCore b u v) ∞,
        (∀ p, (D p : W.Carrier) ∈ P.cusp.component b ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ P.cuspFront b u v ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier)) := by
  have ha39 := P.levelBase_lt_thirtyNine b
  have har : P.levelBase b < 40 := by linarith
  have hF := P.contMDiff_coreLevel b hu
  have hreg : ∀ x, P.coreLevel b (u b) x ≤ 40 →
      mfderiv W.model 𝓘(ℝ, ℝ) (P.coreLevel b (u b)) x ≠ 0 := fun x hx =>
    P.mfderiv_coreLevel_ne_zero b hε hu hc₃ hR (fun y _ => (hBI y).1) hBD hx
  have hr := P.exists_coreLevel_eq_forty b hu
  have hXa : ∀ x ∈ P.cusp.component b, P.coreLevel b (u b) x = P.levelBase b :=
    fun x hx => P.coreLevel_eq_levelBase b (u b) hx
  have hbd : ∀ x, W.model.IsBoundaryPoint x → P.coreLevel b (u b) x ≤ 40 →
      x ∈ P.cusp.component b := fun x hx hle =>
    P.mem_component_of_isBoundaryPoint hεd hBI hBFM hx hle
  obtain ⟨cs, hman, hval, hbdy, D, hDF, hDX, hemb⟩ :=
    (P.cusp.collar b).exists_sublevel_diffeomorph_torus_Icc_embedding har hF hreg hr hXa hbd
  rw [P.cuspCore_eq hεd hBI hBFM, P.cuspFront_eq hεd hBI hBFM]
  have : Fact (P.levelBase b < 40) := ⟨har⟩
  let cs' : ChartedSpace (EuclideanHalfSpace 3) {x | P.coreLevel b (u b) x ≤ 40} := cs
  let := cs'
  refine ⟨cs', hman, hval, hbdy,
    unitCylinderDiffeomorphOfProduct (P.levelBase b) 40 (Diffeomorph.refl torusModel Topology.Torus _) D,
    fun p => ?_, fun p => ?_, ?_⟩
  · rw [unitCylinderDiffeomorphOfProduct_apply, hDX,
      show ((affineIntervalDiffeomorph (P.levelBase b) 40 p.2 :
          Set.Icc (P.levelBase b) 40) : ℝ) =
        (40 - P.levelBase b) * p.2.1 + P.levelBase b from
      iccHomeoI_symm_apply_coe (P.levelBase b) 40 _ p.2]
    constructor
    · intro h
      have h1 : (40 - P.levelBase b) * (p.2 : ℝ) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · exact h2
    · intro h
      rw [h]
      ring
  · rw [unitCylinderDiffeomorphOfProduct_apply, Set.mem_ofPred_eq, hDF,
      show ((affineIntervalDiffeomorph (P.levelBase b) 40 p.2 :
          Set.Icc (P.levelBase b) 40) : ℝ) =
        (40 - P.levelBase b) * p.2.1 + P.levelBase b from
      iccHomeoI_symm_apply_coe (P.levelBase b) 40 _ p.2]
    constructor
    · intro h
      have h1 : (40 - P.levelBase b) * ((p.2 : ℝ) - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · linarith
      · linarith
    · intro h
      rw [h]
      ring
  · exact hemb.comp_diffeomorph ((Diffeomorph.refl torusModel Topology.Torus ∞).prodCongr
      (affineIntervalDiffeomorph (P.levelBase b) 40))

end BoundaryCollar

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem product_embedding_on_chain {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.boundaryCollar.cusp.count, ∃ Φ : Topology.Torus × Icc (0 : ℝ) 1 → W.Carrier,
      IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ Φ ∧
        range Φ = C.toChain.cuspCore i ∧
        (range fun t => Φ (t, iccEnd false)) = S.boundaryCollar.cusp.component i ∧
        (range fun t => Φ (t, iccEnd true)) = C.toChain.cuspFront i := by
  intro i
  obtain ⟨Φ, hΦ, hrange, h0, h1, hB, hF⟩ :=
    S.boundaryCollar.toBoundaryCollar.cuspCore_product_embedding (b := i)
      (u := chainBoundaryU C.toChain.E) (v := chainBoundaryV C.toChain.E)
      (cuspTolerance_le_thousandth _ _ _)
      (contMDiff_chainBoundaryU (C.stage_smooth 3) i)
      (epsBoundary_lt hrd hrdc) C.toChain.c_two_pos.le
      (BoundaryCollar.register_R (epsBoundary_lt hrd hrdc)
        C.validity.c_two_lt_one_hundred_thousandth)
      ((C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3 i) ((C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3 i)
      (C.derivative_on_boundary_chain i)
  refine ⟨Φ, hΦ, hrange, range_iccEnd_eq hrange hB false (fun p => ?_),
    range_iccEnd_eq hrange hF true (fun p => ?_)⟩
  · rw [h0 p]
    rfl
  · rw [h1 p]
    rfl

theorem labelled_product_embedding_on_chain {rd : ℝ} (hrd : 0 < rd)
    (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) :
    ∀ i : Fin S.boundaryCollar.cusp.count,
      ∃ cs : ChartedSpace (EuclideanHalfSpace 3) (C.toChain.cuspCore i),
      letI := cs
      IsManifold (𝓡∂ 3) ∞ (C.toChain.cuspCore i) ∧
      ContMDiff (𝓡∂ 3) W.model ∞ (fun y : C.toChain.cuspCore i => (y : W.Carrier)) ∧
      (∀ y : C.toChain.cuspCore i, (𝓡∂ 3).IsBoundaryPoint y ↔
        ((y : W.Carrier) ∈ S.boundaryCollar.cusp.component i ∨
          (y : W.Carrier) ∈ C.toChain.cuspFront i)) ∧
      ∃ D : Diffeomorph (torusModel.prod (𝓡∂ 1)) (𝓡∂ 3) (Topology.Torus × Icc (0 : ℝ) 1)
          (C.toChain.cuspCore i) ∞,
        (∀ p, (D p : W.Carrier) ∈ S.boundaryCollar.cusp.component i ↔ (p.2 : ℝ) = 0) ∧
        (∀ p, (D p : W.Carrier) ∈ C.toChain.cuspFront i ↔ (p.2 : ℝ) = 1) ∧
        IsSmoothEmbedding (torusModel.prod (𝓡∂ 1)) W.model ∞ (fun p => (D p : W.Carrier)) :=
  fun i =>
    S.boundaryCollar.toBoundaryCollar.cuspCore_labelled_product_embedding (b := i)
      (u := chainBoundaryU C.toChain.E) (v := chainBoundaryV C.toChain.E)
      (cuspTolerance_le_thousandth _ _ _)
      (contMDiff_chainBoundaryU (C.stage_smooth 3) i)
      (epsBoundary_lt hrd hrdc) C.toChain.c_two_pos.le
      (BoundaryCollar.register_R (epsBoundary_lt hrd hrdc)
        C.validity.c_two_lt_one_hundred_thousandth)
      ((C.augmentedBoundaryCoord_close_to_block hrd hprem).2.1 3 i) ((C.augmentedBoundaryCoord_snd_eq_one_on_safeBand hθ hrd hrd4 hprem).1 3 i)
      (C.derivative_on_boundary_chain i)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

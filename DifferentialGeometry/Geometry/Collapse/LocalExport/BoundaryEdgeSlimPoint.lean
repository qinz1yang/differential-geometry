module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainBasesSplit
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeParent
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeTransverse
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceStratification
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeFiberCharts
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimSurfaceSubmersion
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainCuspFrontRow
public import DifferentialGeometry.Topology.Ehresmann.ArcPointDatum
public import DifferentialGeometry.Topology.Proper.SignedFunction

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

namespace BoundaryStageChainWithBounds

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem exists_slim_good_nbhd {Bs : Bases C.toChain} :
    ∃ G : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)), IsOpen G ∧
      Bs.base 2 ⊆ G ∧ ∀ q : W.Carrier, C.toChain.stageMap 2 q ∈ G →
        C.toChain.stageMap 2 q ∈ Bs.base 2 := by
  have hf : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  have hXc : IsCompact (Bs.source 2)ᶜ := (Bs.isOpen_source 2 (by decide)).isClosed_compl.isCompact
  have hK : IsClosed (C.toChain.stageMap 2 '' (Bs.source 2)ᶜ) :=
    (hXc.image hf).isClosed
  have hmem : ∀ q : W.Carrier, C.toChain.stageMap 2 q ∈ Bs.base 2 → q ∈ Bs.source 2 := by
    intro q hq
    rw [Bs.slim_source_eq]
    exact hq
  refine ⟨(C.toChain.stageMap 2 '' (Bs.source 2)ᶜ)ᶜ, hK.isOpen_compl, ?_, ?_⟩
  · rintro y hy ⟨q, hq, rfl⟩
    exact hq (hmem q hy)
  · intro q hq
    have hqX : q ∈ Bs.source 2 := by
      by_contra hqn
      exact hq ⟨q, hqn, rfl⟩
    exact Bs.image_eq 2 ▸ mem_image_of_mem _ hqX

theorem slim_chart_regular {EF HF F : Type*} [NormedAddCommGroup EF]
    [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F]
    [ChartedSpace HF F]
    {σ : EuclideanSpace ℝ (Fin 1) → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hσdiff : Differentiable ℝ σ) (e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1))
    {w : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)}
    (hsd : HasDerivAt (σ ∘ e) w 0)
    (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ) (hℓw : ℓ w ≠ 0)
    {κ' : ℝ} (hκ' : κ' ≠ 0) {φ : EuclideanSpace ℝ (Fin 1) × F → W.Carrier}
    (hf : ∀ x z, C.toChain.stageMap 2 (φ (x, z)) = σ x)
    {x₀ : EuclideanSpace ℝ (Fin 1) × F}
    (hφd : MDifferentiableAt ((𝓡 1).prod IF) W.model φ x₀) (hx0 : x₀.1 = 0) :
    mfderiv W.model 𝓘(ℝ, ℝ) (fun q => κ' * ℓ (C.toChain.stageMap 2 q - σ 0)) (φ x₀) ≠ 0 := by
  have hR : ContDiff ℝ ∞ fun r : BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count) => κ' * ℓ (r - σ 0) :=
    contDiff_const.mul (ℓ.contDiff.comp (contDiff_id.sub contDiff_const))
  have hGd : MDifferentiableAt W.model 𝓘(ℝ, ℝ)
      (fun q => κ' * ℓ (C.toChain.stageMap 2 q - σ 0)) (φ x₀) :=
    ((hR.comp_contMDiff (C.contMDiff_stageMap 2)) (φ x₀)).mdifferentiableAt (by simp)
  have hhd : DifferentiableAt ℝ (fun x => κ' * ℓ (σ x - σ 0)) x₀.1 :=
    ((hR.differentiable (by simp)) (σ x₀.1)).comp x₀.1 (hσdiff x₀.1)
  have hh0 : fderiv ℝ (fun x => κ' * ℓ (σ x - σ 0)) x₀.1 ≠ 0 := by
    intro hz
    rw [hx0] at hz hhd
    have he : HasDerivAt e (e 1) 0 := e.hasDerivAt
    have hhd' : HasFDerivAt (fun x => κ' * ℓ (σ x - σ 0))
        (fderiv ℝ (fun x => κ' * ℓ (σ x - σ 0)) 0) (e 0) := by
      rw [map_zero]
      exact hhd.hasFDerivAt
    have h1 := hhd'.comp_hasDerivAt (0 : ℝ) he
    have h2 : HasDerivAt ((fun x => κ' * ℓ (σ x - σ 0)) ∘ e) (κ' * ℓ w) 0 := by
      have h3 := ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hsd.sub_const (σ 0))
      exact h3.const_mul κ'
    have h4 := h1.unique h2
    rw [hz] at h4
    exact (mul_ne_zero hκ' hℓw) (by simpa using h4.symm)
  exact DifferentialGeometry.Analysis.mfderiv_ne_zero_of_comp_fst (IM := W.model) (IF := IF) (φ := φ)
    (G := fun q => κ' * ℓ (C.toChain.stageMap 2 q - σ 0)) (h := fun x => κ' * ℓ (σ x - σ 0))
    hφd hGd (fun x => by
      have h := hf x.1 x.2
      simp only [Prod.mk.eta] at h
      change κ' * ℓ (C.toChain.stageMap 2 (φ x) - σ 0) = κ' * ℓ (σ x.1 - σ 0)
      rw [h]) hhd hh0

theorem slim_point_datum_of_chart {EF HF F : Type*} [NormedAddCommGroup EF]
    [NormedSpace ℝ EF] [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [TopologicalSpace F]
    [ChartedSpace HF F] {Bs : Bases C.toChain}
    (Kc : CompactSlimChoice Bs) (j : Fin Kc.arcCount) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hch : SmoothProductChartAt W.model IF (F := F) 1 (C.toChain.stageMap 2) (Bs.source 2)
      (Bs.base 2) (Kc.arc j t₀)) :
    ∃ (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)
      (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ),
      IsOpen V ∧ Kc.arc j t₀ ∈ V ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Kc.arc j t ∈ V → |t - t₀| < δ) ∧
      (∀ z ∈ Bs.base 2 ∩ V, z = Kc.arc j t₀ ∨
        (∃ t ∈ Icc (0 : ℝ) 1, 0 < |t - t₀| ∧ |t - t₀| < δ ∧ z = Kc.arc j t ∧
          ((t < t₀ ∧ ℓ (z - Kc.arc j t₀) < 0) ∨ (t₀ < t ∧ 0 < ℓ (z - Kc.arc j t₀)))) ∨
        (z ∉ Kc.arc j '' Icc 0 1 ∧ ((t₀ = 0 ∧ ℓ (z - Kc.arc j t₀) < 0) ∨
          (t₀ = 1 ∧ 0 < ℓ (z - Kc.arc j t₀))))) ∧
      ((t₀ = 0 ∨ t₀ = 1) → ∀ N : Set (BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count)), IsOpen N → Kc.arc j t₀ ∈ N →
          ∃ z ∈ Bs.base 2 ∩ N, z ∉ Kc.arc j '' Icc 0 1) ∧
      (∀ p ∈ Bs.source 2, C.toChain.stageMap 2 p = Kc.arc j t₀ → ∀ κ' : ℝ, κ' ≠ 0 →
        mfderiv W.model 𝓘(ℝ, ℝ)
          (fun q => κ' * ℓ (C.toChain.stageMap 2 q - Kc.arc j t₀)) p ≠ 0) := by
  obtain ⟨σ, φ, O, h0, hσs, hσe, hσd, hO, hr, hφ, hrφ, hf⟩ := hch
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm
  have hs : IsEmbedding (σ ∘ e) := hσe.comp e.toHomeomorph.isEmbedding
  have hsr : range (σ ∘ e) = Bs.base 2 ∩ O := by
    rw [e.surjective.range_comp]
    exact hr
  have hs0 : (σ ∘ e) 0 = Kc.arc j t₀ :=
    (congrArg σ e.map_zero).trans h0
  have hσdiff : Differentiable ℝ σ := hσs.differentiable (by simp)
  have hsd : HasDerivAt (σ ∘ e) (fderiv ℝ σ 0 (e 1)) 0 := by
    have he : HasDerivAt e (e 1) 0 := (e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasDerivAt
    have hσ' : HasFDerivAt σ (fderiv ℝ σ 0) (e 0) := by
      rw [map_zero]
      exact (hσdiff 0).hasFDerivAt
    exact hσ'.comp_hasDerivAt (0 : ℝ) he
  have hw : fderiv ℝ σ 0 (e 1) ≠ 0 := by
    intro hz
    have : e 1 = 0 := hσd 0 (by rw [hz, map_zero])
    exact one_ne_zero (e.injective (by rw [this, map_zero]))
  obtain ⟨ℓ, V, δ, hℓw, hV, hy, hδ, hδ₀', hiso, hcls, hend⟩ := arc_point_classification hs hO
    hsr (Kc.arc_injOn j) (Kc.arc_smooth j).continuousOn (Kc.arc_subset_base j) ht₀ hs0 hsd hw hδ₀
  refine ⟨ℓ, V, δ, hV, hy, hδ, hδ₀', hiso, hcls, hend, ?_⟩
  intro p hpX hpy κ' hκ'
  have hpφ : p ∈ range φ := by
    rw [hrφ]
    exact ⟨hpX, ⟨0, h0.trans hpy.symm⟩⟩
  obtain ⟨x₀, hx₀⟩ := hpφ
  have hx0 : x₀.1 = 0 :=
    hσe.injective ((hf x₀.1 x₀.2).symm.trans
      ((congrArg (C.toChain.stageMap 2) hx₀).trans (hpy.trans h0.symm)))
  have hφd : MDifferentiableAt ((𝓡 1).prod IF) W.model φ x₀ :=
    hφ.contMDiff.mdifferentiableAt (by simp)
  have := C.slim_chart_regular (IF := IF) hσdiff (e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) hsd ℓ
    hℓw hκ' hf hφd hx0
  rw [show φ x₀ = p from hx₀, h0] at this
  exact this

theorem slim_point_datum {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (ℓ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ)
      (V : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))) (δ : ℝ),
      IsOpen V ∧ Kc.arc j t₀ ∈ V ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Kc.arc j t ∈ V → |t - t₀| < δ) ∧
      (∀ z ∈ Bs.base 2 ∩ V, z = Kc.arc j t₀ ∨
        (∃ t ∈ Icc (0 : ℝ) 1, 0 < |t - t₀| ∧ |t - t₀| < δ ∧ z = Kc.arc j t ∧
          ((t < t₀ ∧ ℓ (z - Kc.arc j t₀) < 0) ∨ (t₀ < t ∧ 0 < ℓ (z - Kc.arc j t₀)))) ∨
        (z ∉ Kc.arc j '' Icc 0 1 ∧ ((t₀ = 0 ∧ ℓ (z - Kc.arc j t₀) < 0) ∨
          (t₀ = 1 ∧ 0 < ℓ (z - Kc.arc j t₀))))) ∧
      ((t₀ = 0 ∨ t₀ = 1) → ∀ N : Set (BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count)), IsOpen N → Kc.arc j t₀ ∈ N →
          ∃ z ∈ Bs.base 2 ∩ N, z ∉ Kc.arc j '' Icc 0 1) ∧
      (∀ p ∈ Bs.source 2, C.toChain.stageMap 2 p = Kc.arc j t₀ → ∀ κ' : ℝ, κ' ≠ 0 →
        mfderiv W.model 𝓘(ℝ, ℝ)
          (fun q => κ' * ℓ (C.toChain.stageMap 2 q - Kc.arc j t₀)) p ≠ 0) := by
  have hy₀ : Kc.arc j t₀ ∈ Bs.base 2 := Kc.arc_subset_base j ⟨t₀, ht₀, rfl⟩
  rcases WF.slim_chart _ hy₀ with hch | hch
  · exact C.slim_point_datum_of_chart Kc j ht₀ hδ₀ hch
  · exact C.slim_point_datum_of_chart Kc j ht₀ hδ₀ hch

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

section EdgeSlimFunBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

namespace BoundaryStageChainWithBounds

private theorem contDiff_linear_sub_BG4 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ : E →L[ℝ] ℝ) (y : E) :
    ContDiff ℝ ∞ (fun z : E => ℓ (z - y)) :=
  ℓ.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem interval_left_sign_BG4 {E : Type*} (arc : ℝ → E)
    {ta tb δ u : ℝ} {z : E} (hta : 0 ≤ ta) (hab : ta < tb) (htb : tb ≤ 1)
    (hinj : InjOn arc (Icc (0 : ℝ) 1)) (hδ₀ : δ ≤ tb - ta)
    (hclass : z = arc ta ∨
      (∃ t ∈ Icc (0 : ℝ) 1, 0 < |t - ta| ∧ |t - ta| < δ ∧ z = arc t ∧
        ((t < ta ∧ u < 0) ∨ (ta < t ∧ 0 < u))) ∨
      (z ∉ arc '' Icc (0 : ℝ) 1 ∧ ((ta = 0 ∧ u < 0) ∨ (ta = 1 ∧ 0 < u))))
    (hzero : z = arc ta → u = 0) :
    (-u < 0 ↔ z ∈ arc '' Ioo ta tb) ∧ (-u = 0 ↔ z = arc ta ∨ z = arc tb) := by
  have hta1 : ta ∈ Icc (0 : ℝ) 1 := ⟨hta, hab.le.trans htb⟩
  have htb1 : tb ∈ Icc (0 : ℝ) 1 := ⟨hta.trans hab.le, htb⟩
  have hIcc : ∀ t ∈ Ioo ta tb, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hta.trans ht.1.le, ht.2.le.trans htb⟩
  have hnegc : (-u) < 0 → z ∈ arc '' Ioo ta tb → z ≠ arc ta →
      z ≠ arc tb → ((-u) < 0 ↔ z ∈ arc '' Ioo ta tb) ∧
        ((-u) = 0 ↔ z = arc ta ∨ z = arc tb) := by
    intro h1 h2 h3 h4
    refine ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun h => absurd h h1.ne, ?_⟩⟩
    rintro (h | h)
    · exact absurd h h3
    · exact absurd h h4
  have hposc : 0 < (-u) → z ∉ arc '' Ioo ta tb → z ≠ arc ta →
      z ≠ arc tb → ((-u) < 0 ↔ z ∈ arc '' Ioo ta tb) ∧
        ((-u) = 0 ↔ z = arc ta ∨ z = arc tb) := by
    intro h1 h2 h3 h4
    refine ⟨⟨fun h => absurd h h1.not_gt, fun h => absurd h h2⟩, ⟨fun h => absurd h h1.ne', ?_⟩⟩
    rintro (h | h)
    · exact absurd h h3
    · exact absurd h h4
  have hzeroc : (-u) = 0 → z ∉ arc '' Ioo ta tb →
      (z = arc ta ∨ z = arc tb) → ((-u) < 0 ↔ z ∈ arc '' Ioo ta tb) ∧
        ((-u) = 0 ↔ z = arc ta ∨ z = arc tb) := by
    intro h1 h2 h3
    exact ⟨⟨fun h => absurd h (by rw [h1]; exact lt_irrefl 0), fun h => absurd h h2⟩,
      ⟨fun _ => h3, fun _ => h1⟩⟩
  rcases hclass with h1 | ⟨t, ht, hpos, hlt, hzt, hside⟩ | ⟨hoff, hend⟩
  · refine hzeroc (by rw [hzero h1, neg_zero]) ?_ (Or.inl h1)
    rintro ⟨t', ht', htt⟩
    have : t' = ta := hinj (hIcc t' ht') hta1 (htt.trans h1)
    exact ht'.1.ne' this
  · have hδ1 : |t - ta| < tb - ta := lt_of_lt_of_le hlt hδ₀
    have hne_t : t ≠ ta := fun h => by
      rw [h, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have hz_ne_a : z ≠ arc ta := fun h => hne_t (hinj ht hta1 (hzt ▸ h))
    rcases hside with ⟨htl, hℓ⟩ | ⟨htg, hℓ⟩
    · refine hposc (neg_pos.mpr hℓ) ?_ hz_ne_a ?_
      · rintro ⟨t', ht', htt⟩
        have : t' = t := hinj (hIcc t' ht') ht (htt.trans hzt)
        exact htl.not_gt (this ▸ ht'.1)
      · intro h
        have : t = tb := hinj ht htb1 (hzt ▸ h)
        exact (htl.trans hab).ne this
    · have htt : t < tb := (sub_lt_sub_iff_right ta).mp (abs_lt.mp hδ1).2
      refine hnegc (neg_lt_zero.mpr hℓ)
        ⟨t, ⟨htg, htt⟩, hzt.symm⟩ hz_ne_a ?_
      intro h
      have : t = tb := hinj ht htb1 (hzt ▸ h)
      exact htt.ne this
  · rcases hend with ⟨h0, hℓ⟩ | ⟨h1, -⟩
    · refine hposc (neg_pos.mpr hℓ) ?_ ?_ ?_
      · rintro ⟨t', ht', htt⟩
        exact hoff ⟨t', hIcc t' ht', htt⟩
      · intro h
        exact hoff ⟨ta, hta1, h.symm⟩
      · intro h
        exact hoff ⟨tb, htb1, h.symm⟩
    · exfalso
      exact hab.not_ge (h1.symm ▸ htb)

private theorem interval_right_sign_BG4 {E : Type*} (arc : ℝ → E)
    {ta tb δ u : ℝ} {z : E} (hta : 0 ≤ ta) (hab : ta < tb) (htb : tb ≤ 1)
    (hinj : InjOn arc (Icc (0 : ℝ) 1)) (hδ₀ : δ ≤ tb - ta)
    (hclass : z = arc tb ∨
      (∃ t ∈ Icc (0 : ℝ) 1, 0 < |t - tb| ∧ |t - tb| < δ ∧ z = arc t ∧
        ((t < tb ∧ u < 0) ∨ (tb < t ∧ 0 < u))) ∨
      (z ∉ arc '' Icc (0 : ℝ) 1 ∧ ((tb = 0 ∧ u < 0) ∨ (tb = 1 ∧ 0 < u))))
    (hzero : z = arc tb → u = 0) :
    (u < 0 ↔ z ∈ arc '' Ioo ta tb) ∧ (u = 0 ↔ z = arc ta ∨ z = arc tb) := by
  have hta1 : ta ∈ Icc (0 : ℝ) 1 := ⟨hta, hab.le.trans htb⟩
  have htb1 : tb ∈ Icc (0 : ℝ) 1 := ⟨hta.trans hab.le, htb⟩
  have hIcc : ∀ t ∈ Ioo ta tb, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hta.trans ht.1.le, ht.2.le.trans htb⟩
  have hnegc : u < 0 → z ∈ arc '' Ioo ta tb → z ≠ arc ta →
      z ≠ arc tb → (u < 0 ↔ z ∈ arc '' Ioo ta tb) ∧
        (u = 0 ↔ z = arc ta ∨ z = arc tb) := by
    intro h1 h2 h3 h4
    refine ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun h => absurd h h1.ne, ?_⟩⟩
    rintro (h | h)
    · exact absurd h h3
    · exact absurd h h4
  have hposc : 0 < u → z ∉ arc '' Ioo ta tb → z ≠ arc ta →
      z ≠ arc tb → (u < 0 ↔ z ∈ arc '' Ioo ta tb) ∧
        (u = 0 ↔ z = arc ta ∨ z = arc tb) := by
    intro h1 h2 h3 h4
    refine ⟨⟨fun h => absurd h h1.not_gt, fun h => absurd h h2⟩, ⟨fun h => absurd h h1.ne', ?_⟩⟩
    rintro (h | h)
    · exact absurd h h3
    · exact absurd h h4
  have hzeroc : u = 0 → z ∉ arc '' Ioo ta tb →
      (z = arc ta ∨ z = arc tb) → (u < 0 ↔ z ∈ arc '' Ioo ta tb) ∧
        (u = 0 ↔ z = arc ta ∨ z = arc tb) := by
    intro h1 h2 h3
    exact ⟨⟨fun h => absurd h (by rw [h1]; exact lt_irrefl 0), fun h => absurd h h2⟩,
      ⟨fun _ => h3, fun _ => h1⟩⟩
  rcases hclass with h1 | ⟨t, ht, hpos, hlt, hzt, hside⟩ | ⟨hoff, hend⟩
  · refine hzeroc (hzero h1) ?_ (Or.inr h1)
    rintro ⟨t', ht', htt⟩
    have : t' = tb := hinj (hIcc t' ht') htb1 (htt.trans h1)
    exact ht'.2.ne this
  · have hδ1 : |t - tb| < tb - ta := lt_of_lt_of_le hlt hδ₀
    have hne_t : t ≠ tb := fun h => by
      rw [h, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    have hz_ne_b : z ≠ arc tb := fun h => hne_t (hinj ht htb1 (hzt ▸ h))
    rcases hside with ⟨htl, hℓ⟩ | ⟨htg, hℓ⟩
    · have hta' : ta < t := (sub_lt_sub_iff_right tb).mp
        (by simpa only [neg_sub] using (abs_lt.mp hδ1).1)
      refine hnegc hℓ ⟨t, ⟨hta', htl⟩, hzt.symm⟩ ?_ hz_ne_b
      intro h
      have : t = ta := hinj ht hta1 (hzt ▸ h)
      exact hta'.ne' this
    · refine hposc hℓ ?_ ?_ hz_ne_b
      · rintro ⟨t', ht', htt⟩
        have : t' = t := hinj (hIcc t' ht') ht (htt.trans hzt)
        exact htg.not_gt (this ▸ ht'.2)
      · intro h
        have : t = ta := hinj ht hta1 (hzt ▸ h)
        exact (hab.trans htg).ne' this
  · rcases hend with ⟨h0, -⟩ | ⟨h1, hℓ⟩
    · exfalso
      exact hab.not_ge (h0.symm ▸ hta)
    · refine hposc hℓ ?_ ?_ ?_
      · rintro ⟨t', ht', htt⟩
        exact hoff ⟨t', hIcc t' ht', htt⟩
      · intro h
        exact hoff ⟨ta, hta1, h.symm⟩
      · intro h
        exact hoff ⟨tb, htb1, h.symm⟩

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g
    δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem isOpen_slimArc_preimage {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) {ta tb : ℝ} (hta : 0 ≤ ta) (htb : tb ≤ 1) :
    IsOpen {q : W.Carrier | C.toChain.stageMap 2 q ∈ Kc.arc j '' Ioo ta tb} := by
  classical
  have hdat : ∀ t : ↥(Ioo ta tb), ∃ V : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)), IsOpen V ∧ Kc.arc j t ∈ V ∧
      ∀ z ∈ Bs.base 2 ∩ V, z ∈ Kc.arc j '' Ioo ta tb := by
    rintro ⟨t, ht⟩
    obtain ⟨ℓ, V, δ, hV, hy, hδ, hδ₀, hiso, hcls, hend, -⟩ := C.slim_point_datum WF Kc j
      (t₀ := t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      (δ₀ := min (t - ta) (tb - t)) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    refine ⟨V, hV, hy, fun z hz => ?_⟩
    rcases hcls z hz with h | ⟨t', -, -, hlt, hzt, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
    · exact ⟨t, ht, h.symm⟩
    · have h1 : |t' - t| < min (t - ta) (tb - t) := lt_of_lt_of_le hlt hδ₀
      have h2 := (abs_lt.mp h1)
      refine ⟨t', ⟨?_, ?_⟩, hzt.symm⟩
      · linarith [h2.1, min_le_left (t - ta) (tb - t)]
      · linarith [h2.2, min_le_right (t - ta) (tb - t)]
    · exfalso
      linarith [ht.1]
    · exfalso
      linarith [ht.2]
  choose V hVo hyV hVsub using hdat
  have hN : IsOpen (⋃ t, V t) := isOpen_iUnion hVo
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  have hset : {q : W.Carrier | C.toChain.stageMap 2 q ∈ Kc.arc j '' Ioo ta tb} =
      C.toChain.stageMap 2 ⁻¹' (⋃ t, V t) ∩ Bs.source 2 := by
    ext q
    constructor
    · rintro ⟨t, ht, hqt⟩
      have hB : C.toChain.stageMap 2 q ∈ Bs.base 2 :=
        hqt ▸ Kc.arc_subset_base j ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, ← hqt]
        exact mem_iUnion.mpr ⟨⟨t, ht⟩, hyV ⟨t, ht⟩⟩
      · rw [Bs.slim_source_eq]
        exact hB
    · rintro ⟨hqN, hqX⟩
      obtain ⟨t, htq⟩ := mem_iUnion.mp hqN
      have hB : C.toChain.stageMap 2 q ∈ Bs.base 2 := Bs.image_eq 2 ▸ mem_image_of_mem _ hqX
      exact hVsub t _ ⟨hB, htq⟩
  rw [hset]
  exact (hN.preimage hf₃).inter (Bs.isOpen_source 2 (by decide))

theorem slim_interval_data {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) {ta tb : ℝ} (hta : 0 ≤ ta) (hab : ta < tb) (htb : tb ≤ 1) :
    ∃ (a₀ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ)
      (Ω₀ : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))),
      IsOpen Ω₀ ∧ Kc.arc j ta ∈ Ω₀ ∧ Kc.arc j tb ∈ Ω₀ ∧
      (∀ q : W.Carrier, C.toChain.stageMap 2 q ∈ Ω₀ → C.toChain.stageMap 2 q ∈ Bs.base 2) ∧
      ContDiffOn ℝ ∞ a₀ Ω₀ ∧
      (∀ z ∈ Bs.base 2 ∩ Ω₀, (a₀ z < 0 ↔ z ∈ Kc.arc j '' Ioo ta tb) ∧
        (a₀ z = 0 ↔ z = Kc.arc j ta ∨ z = Kc.arc j tb)) ∧
      (∀ p ∈ Bs.source 2, (C.toChain.stageMap 2 p = Kc.arc j ta ∨
          C.toChain.stageMap 2 p = Kc.arc j tb) →
        ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun q => a₀ (C.toChain.stageMap 2 q)) p ∧
        mfderiv W.model 𝓘(ℝ, ℝ) (fun q => a₀ (C.toChain.stageMap 2 q)) p ≠ 0) := by
  classical
  obtain ⟨G, hG, hBG, hGgood⟩ := C.exists_slim_good_nbhd (Bs := Bs)
  have hta1 : ta ∈ Icc (0 : ℝ) 1 := ⟨hta, hab.le.trans htb⟩
  have htb1 : tb ∈ Icc (0 : ℝ) 1 := ⟨hta.trans hab.le, htb⟩
  obtain ⟨ℓa, Va, δa, hVa, hya, hδa, hδa₀, hisoa, hclsa, -, hrega⟩ :=
    C.slim_point_datum WF Kc j hta1 (δ₀ := tb - ta) (sub_pos.mpr hab)
  obtain ⟨ℓb, Vb, δb, hVb, hyb, hδb, hδb₀, hisob, hclsb, -, hregb⟩ :=
    C.slim_point_datum WF Kc j htb1 (δ₀ := tb - ta) (sub_pos.mpr hab)
  have hne : Kc.arc j ta ≠ Kc.arc j tb := fun h =>
    hab.ne (Kc.arc_injOn j hta1 htb1 h)
  have hr : 0 < dist (Kc.arc j ta) (Kc.arc j tb) / 2 := half_pos (dist_pos.mpr hne)
  let r : ℝ := dist (Kc.arc j ta) (Kc.arc j tb) / 2
  have hrdef : r = dist (Kc.arc j ta) (Kc.arc j tb) / 2 := rfl
  let Va' := Va ∩ G ∩ Metric.ball (Kc.arc j ta) r
  have hVa' : Va' = Va ∩ G ∩ Metric.ball (Kc.arc j ta) r := rfl
  let Vb' := Vb ∩ G ∩ Metric.ball (Kc.arc j tb) r
  have hVb' : Vb' = Vb ∩ G ∩ Metric.ball (Kc.arc j tb) r := rfl
  have hVa'o : IsOpen Va' := (hVa.inter hG).inter Metric.isOpen_ball
  have hVb'o : IsOpen Vb' := (hVb.inter hG).inter Metric.isOpen_ball
  have hya' : Kc.arc j ta ∈ Va' :=
    ⟨⟨hya, hBG (Kc.arc_subset_base j ⟨ta, hta1, rfl⟩)⟩, Metric.mem_ball_self hr⟩
  have hyb' : Kc.arc j tb ∈ Vb' :=
    ⟨⟨hyb, hBG (Kc.arc_subset_base j ⟨tb, htb1, rfl⟩)⟩, Metric.mem_ball_self hr⟩
  have hdisj : Disjoint Va' Vb' := by
    refine Set.disjoint_left.mpr fun z hza hzb => ?_
    have h1 : dist z (Kc.arc j ta) < r := hza.2
    have h2 : dist z (Kc.arc j tb) < r := hzb.2
    have hlt : dist (Kc.arc j ta) (Kc.arc j tb) < r + r :=
      lt_of_le_of_lt (dist_triangle_left (Kc.arc j ta) (Kc.arc j tb) z) (add_lt_add h1 h2)
    exact (lt_irrefl _) (by simpa only [hrdef, add_halves] using hlt)
  let a₀ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ := fun z =>
    if z ∈ Va' then -(ℓa (z - Kc.arc j ta)) else if z ∈ Vb' then ℓb (z - Kc.arc j tb) else 0
  have ha₀a : ∀ z ∈ Va', a₀ z = -(ℓa (z - Kc.arc j ta)) := fun z hz => by
    change (if z ∈ Va' then -(ℓa (z - Kc.arc j ta))
      else if z ∈ Vb' then ℓb (z - Kc.arc j tb) else 0) = -(ℓa (z - Kc.arc j ta))
    exact ite_eq_left hz
  have ha₀b : ∀ z ∈ Vb', a₀ z = ℓb (z - Kc.arc j tb) := fun z hz => by
    have hnz : z ∉ Va' := fun h => Set.disjoint_left.mp hdisj h hz
    change (if z ∈ Va' then -(ℓa (z - Kc.arc j ta))
      else if z ∈ Vb' then ℓb (z - Kc.arc j tb) else 0) = ℓb (z - Kc.arc j tb)
    rw [ite_eq_right hnz]
    exact ite_eq_left hz
  have hcda : ContDiffOn ℝ ∞ a₀ Va' :=
    ((contDiff_linear_sub_BG4 ℓa (Kc.arc j ta)).neg.contDiffOn).congr ha₀a
  have hcdb : ContDiffOn ℝ ∞ a₀ Vb' :=
    ((contDiff_linear_sub_BG4 ℓb (Kc.arc j tb)).contDiffOn).congr ha₀b
  have hcd : ContDiffOn ℝ ∞ a₀ (Va' ∪ Vb') := hcda.union_of_isOpen hcdb hVa'o hVb'o
  have hIcc : ∀ t ∈ Ioo ta tb, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨hta.trans ht.1.le, ht.2.le.trans htb⟩
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  refine ⟨a₀, Va' ∪ Vb', hVa'o.union hVb'o, Or.inl hya', Or.inr hyb', ?_, hcd, ?_, ?_⟩
  · intro q hq
    exact hGgood q (by rcases hq with h | h <;> exact h.1.2)
  · rintro z ⟨hzB, hzΩ⟩
    rcases hzΩ with hza | hzb
    · rw [ha₀a z hza]
      exact interval_left_sign_BG4 (Kc.arc j) hta hab htb (Kc.arc_injOn j) hδa₀
        (hclsa z ⟨hzB, hza.1.1⟩) (fun h => by rw [h, sub_self, map_zero])
    · rw [ha₀b z hzb]
      exact interval_right_sign_BG4 (Kc.arc j) hta hab htb (Kc.arc_injOn j) hδb₀
        (hclsb z ⟨hzB, hzb.1.1⟩) (fun h => by rw [h, sub_self, map_zero])
  · intro p hpX hpe
    rcases hpe with hpa | hpb
    · have hmem : p ∈ C.toChain.stageMap 2 ⁻¹' Va' := by
        rw [mem_preimage, hpa]
        exact hya'
      have heq : (fun q => a₀ (C.toChain.stageMap 2 q)) =ᶠ[𝓝 p]
          fun q => (-1 : ℝ) * ℓa (C.toChain.stageMap 2 q - Kc.arc j ta) := by
        filter_upwards [(hVa'o.preimage hf₃).mem_nhds hmem] with q hq
        rw [ha₀a _ hq, neg_one_mul]
      have hsm : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
          fun q => (-1 : ℝ) * ℓa (C.toChain.stageMap 2 q - Kc.arc j ta) :=
        (contDiff_const.mul (contDiff_linear_sub_BG4 ℓa (Kc.arc j ta))).comp_contMDiff
          (C.contMDiff_stageMap 2)
      refine ⟨(hsm p).congr_of_eventuallyEq heq, ?_⟩
      rw [heq.mfderiv_eq]
      exact hrega p hpX hpa (-1) (neg_ne_zero.mpr one_ne_zero)
    · have hmem : p ∈ C.toChain.stageMap 2 ⁻¹' Vb' := by
        rw [mem_preimage, hpb]
        exact hyb'
      have heq : (fun q => a₀ (C.toChain.stageMap 2 q)) =ᶠ[𝓝 p]
          fun q => (1 : ℝ) * ℓb (C.toChain.stageMap 2 q - Kc.arc j tb) := by
        filter_upwards [(hVb'o.preimage hf₃).mem_nhds hmem] with q hq
        rw [ha₀b _ hq, one_mul]
      have hsm : ContMDiff W.model 𝓘(ℝ, ℝ) ∞
          fun q => (1 : ℝ) * ℓb (C.toChain.stageMap 2 q - Kc.arc j tb) :=
        (contDiff_const.mul (contDiff_linear_sub_BG4 ℓb (Kc.arc j tb))).comp_contMDiff
          (C.contMDiff_stageMap 2)
      refine ⟨(hsm p).congr_of_eventuallyEq heq, ?_⟩
      rw [heq.mfderiv_eq]
      exact hregb p hpX hpb 1 one_ne_zero

theorem exists_slimIntervalFun {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Kc : CompactSlimChoice Bs)
    (j : Fin Kc.arcCount) {ta tb : ℝ} (hta : 0 ≤ ta) (hab : ta < tb) (htb : tb ≤ 1) :
    ∃ h : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ,
      ContinuousOn h (Bs.base 1) ∧
      (∀ y ∈ Bs.base 1,
        (h y < 0 ↔ (actualSlots S).stageProj 2 y ∈ Kc.arc j '' Ioo ta tb) ∧
        (h y = 0 ↔ (actualSlots S).stageProj 2 y = Kc.arc j ta ∨
          (actualSlots S).stageProj 2 y = Kc.arc j tb) ∧
        (0 < h y ↔ (actualSlots S).stageProj 2 y ∉ Kc.arc j '' Icc ta tb)) ∧
      (∀ y ∈ Bs.base 1, h y = 0 → ∃ O : Set (BoundaryAmbient S.IntTag
        (Fin S.boundaryCollar.cusp.count)), IsOpen O ∧ y ∈ O ∧ ContDiffOn ℝ ∞ h O) ∧
      (∀ p ∈ Bs.source 1, h (C.toChain.stageMap 1 p) = 0 →
        ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun q => h (C.toChain.stageMap 1 q)) p ∧
        mvfderiv W.model (fun q => h (C.toChain.stageMap 1 q)) p ≠ 0 ∧
        (C.toChain.heightRatio p = 4 * Δ →
          Surjective fun v : TangentSpace W.model p =>
            (mvfderiv W.model (fun q => h (C.toChain.stageMap 1 q)) p v,
              mvfderiv W.model C.toChain.heightRatio p v))) := by
  classical
  obtain ⟨a₀, Ω₀, hΩo, hya, hyb, hgood, hcd, hsign, hreg⟩ :=
    C.slim_interval_data WF Kc j hta hab htb
  have hta1 : ta ∈ Icc (0 : ℝ) 1 := ⟨hta, by linarith⟩
  have htb1 : tb ∈ Icc (0 : ℝ) 1 := ⟨by linarith, htb⟩
  have hf₂ : Continuous (C.toChain.stageMap 1) := (C.contMDiff_stageMap 1).continuous
  have hf₃ : Continuous (C.toChain.stageMap 2) := (C.contMDiff_stageMap 2).continuous
  have hπ : ∀ p, C.toChain.stageMap 2 p =
      (actualSlots S).stageProj 2 (C.toChain.stageMap 1 p) := fun p =>
    ((stageProj_one_two S (C.toChain.E p)).1).symm
  have hIcc : ∀ t ∈ Ioo ta tb, t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let R : Set W.Carrier := {q | C.toChain.stageMap 2 q ∈ Kc.arc j '' Ioo ta tb}
  let P : Set W.Carrier := {q | C.toChain.stageMap 2 q = Kc.arc j ta ∨
    C.toChain.stageMap 2 q = Kc.arc j tb}
  have hR : IsOpen R := C.isOpen_slimArc_preimage WF Kc j hta htb
  have hRPeq : R ∪ P = C.toChain.stageMap 2 ⁻¹' (Kc.arc j '' Icc ta tb) := by
    ext q
    constructor
    · rintro (⟨t, ht, hqt⟩ | (h | h))
      · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, hqt⟩
      · exact ⟨ta, ⟨le_rfl, hab.le⟩, h.symm⟩
      · exact ⟨tb, ⟨hab.le, le_rfl⟩, h.symm⟩
    · rintro ⟨t, ht, hqt⟩
      rcases ht.1.eq_or_lt with h1 | h1
      · exact Or.inr (Or.inl (by rw [← hqt, ← h1]))
      · rcases ht.2.eq_or_lt with h2 | h2
        · exact Or.inr (Or.inr (by rw [← hqt, h2]))
        · exact Or.inl ⟨t, ⟨h1, h2⟩, hqt⟩
  have hRP : IsClosed (R ∪ P) := by
    rw [hRPeq]
    have hK : IsCompact (Kc.arc j '' Icc ta tb) :=
      isCompact_Icc.image_of_continuousOn
        ((Kc.arc_smooth j).continuousOn.mono (Icc_subset_Icc hta htb))
    exact hK.isClosed.preimage hf₃
  have hdisj : Disjoint R P := by
    refine Set.disjoint_left.mpr fun q hqR hqP => ?_
    obtain ⟨t, ht, hqt⟩ := hqR
    rcases hqP with h | h
    · have : t = ta := Kc.arc_injOn j (hIcc t ht) hta1 (hqt.trans h)
      linarith [ht.1]
    · have : t = tb := Kc.arc_injOn j (hIcc t ht) htb1 (hqt.trans h)
      linarith [ht.2]
  have hfib : ∀ y ∈ Bs.base 1, ∀ q ∈ Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y},
      C.toChain.stageMap 2 q = (actualSlots S).stageProj 2 y := by
    intro y hy q hq
    rw [hπ q, show C.toChain.stageMap 1 q = y from hq.2]
  have hne : ∀ y ∈ Bs.base 1, (Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y}).Nonempty := by
    intro y hy
    rw [← Bs.image_eq 1] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    exact ⟨p, hp, rfl⟩
  have hFT : ∀ y ∈ Bs.base 1, ∀ T : Set (BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)), Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y} ⊆
        C.toChain.stageMap 2 ⁻¹' T ↔ (actualSlots S).stageProj 2 y ∈ T := by
    intro y hy T
    constructor
    · intro h
      obtain ⟨p, hp⟩ := hne y hy
      have := h hp
      rwa [mem_preimage, hfib y hy p hp] at this
    · intro h q hq
      rw [mem_preimage, hfib y hy q hq]
      exact h
  have hdich : ∀ y ∈ Bs.base 1,
      Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y} ⊆ R ∨
      Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y} ⊆ P ∨
      Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y} ⊆ (R ∪ P)ᶜ := by
    intro y hy
    by_cases h1 : (actualSlots S).stageProj 2 y ∈ Kc.arc j '' Ioo ta tb
    · exact Or.inl ((hFT y hy (Kc.arc j '' Ioo ta tb)).mpr h1)
    · by_cases h2 : (actualSlots S).stageProj 2 y = Kc.arc j ta ∨
          (actualSlots S).stageProj 2 y = Kc.arc j tb
      · exact Or.inr (Or.inl ((hFT y hy {z | z = Kc.arc j ta ∨ z = Kc.arc j tb}).mpr h2))
      · refine Or.inr (Or.inr fun q hq hq' => ?_)
        have hq3 := hfib y hy q hq
        rcases hq' with hqR | hqP
        · exact h1 (hq3 ▸ hqR)
        · exact h2 (hq3 ▸ hqP)
  obtain ⟨h, hcont, hsgn, hsm⟩ := exists_continuous_signed_function_of_proper (X := Bs.source 1)
    (f := C.toChain.stageMap 1) (B := Bs.base 1) hf₂.continuousOn (Bs.image_eq 1) (Bs.proper 1)
    (R := R) (P := P) hR hRP hdisj hdich (O := C.toChain.stageMap 2 ⁻¹' Ω₀)
    (hΩo.preimage hf₃)
    (fun p hp => by
      rcases hp.1 with h | h
      · exact show C.toChain.stageMap 2 p ∈ Ω₀ by rw [h]; exact hya
      · exact show C.toChain.stageMap 2 p ∈ Ω₀ by rw [h]; exact hyb)
    (a := fun z => a₀ ((actualSlots S).stageProj 2 z))
    (d := fun q => a₀ (C.toChain.stageMap 2 q))
    (Ω := (actualSlots S).stageProj 2 ⁻¹' Ω₀)
    (hΩo.preimage ((actualSlots S).stageProj 2).continuous)
    (hcd.continuousOn.comp ((actualSlots S).stageProj 2).continuous.continuousOn
      (fun z hz => hz))
    (fun p hp => show (actualSlots S).stageProj 2 (C.toChain.stageMap 1 p) ∈ Ω₀ by
      rw [← hπ p]; exact hp.1)
    (fun p _ => by rw [← hπ p])
    (fun p hp => (hsign _ ⟨hgood p hp.1, hp.1⟩).1.symm)
    (fun p hp => (hsign _ ⟨hgood p hp.1, hp.1⟩).2.symm)
  have hRP' : (R ∪ P)ᶜ = C.toChain.stageMap 2 ⁻¹' (Kc.arc j '' Icc ta tb)ᶜ := by
    rw [hRPeq]
    rfl
  have hpt : ∀ y ∈ Bs.base 1, Bs.source 1 ∩ C.toChain.stageMap 1 ⁻¹' {y} ⊆ P →
      (actualSlots S).stageProj 2 y ∈ Ω₀ := by
    intro y hy hP
    rcases (hFT y hy {z | z = Kc.arc j ta ∨ z = Kc.arc j tb}).mp hP with h | h
    · rw [h]
      exact hya
    · rw [h]
      exact hyb
  refine ⟨h, hcont, fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hsgn y hy
    refine ⟨h1.trans (hFT y hy (Kc.arc j '' Ioo ta tb)),
      h2.trans (hFT y hy {z | z = Kc.arc j ta ∨ z = Kc.arc j tb}), ?_⟩
    rw [h3, hRP']
    exact (hFT y hy (Kc.arc j '' Icc ta tb)ᶜ)
  · intro y hy h0
    have hP := (hsgn y hy).2.1.mp h0
    obtain ⟨V, hVo, hyV, hVeq⟩ := hsm y hy hP
    refine ⟨V ∩ (actualSlots S).stageProj 2 ⁻¹' Ω₀,
      hVo.inter (hΩo.preimage ((actualSlots S).stageProj 2).continuous),
      ⟨hyV, hpt y hy hP⟩, ?_⟩
    exact ((hcd.comp ((actualSlots S).stageProj 2).contDiff.contDiffOn
      (fun z hz => hz)).mono inter_subset_right).congr fun z hz => hVeq z hz.1
  · intro p hp h0
    have hy : C.toChain.stageMap 1 p ∈ Bs.base 1 := Bs.image_eq 1 ▸ mem_image_of_mem _ hp
    have hP := (hsgn _ hy).2.1.mp h0
    have hpP : p ∈ P := hP ⟨hp, rfl⟩
    have hpX3 : p ∈ Bs.source 2 := by
      rw [Bs.slim_source_eq]
      rcases hpP with h | h
      · exact show C.toChain.stageMap 2 p ∈ Bs.base 2 by
          rw [h]
          exact Kc.arc_subset_base j ⟨ta, hta1, rfl⟩
      · exact show C.toChain.stageMap 2 p ∈ Bs.base 2 by
          rw [h]
          exact Kc.arc_subset_base j ⟨tb, htb1, rfl⟩
    obtain ⟨V, hVo, hyV, hVeq⟩ := hsm _ hy hP
    have hheq : (fun q => h (C.toChain.stageMap 1 q)) =ᶠ[𝓝 p]
        fun q => a₀ (C.toChain.stageMap 2 q) := by
      filter_upwards [(hVo.preimage hf₂).mem_nhds hyV] with q hq
      rw [hVeq _ hq, hπ q]
    obtain ⟨hsm2, hreg2⟩ := hreg p hpX3 hpP
    have hreg3 : mvfderiv W.model (fun q => h (C.toChain.stageMap 1 q)) p ≠ 0 := by
      rw [DifferentialGeometry.Analysis.mvfderiv_congr_of_eventuallyEq hheq]
      exact DifferentialGeometry.Analysis.mvfderiv_ne_zero_iff.mpr hreg2
    refine ⟨hsm2.congr_of_eventuallyEq hheq, hreg3, fun hT => ?_⟩
    have hΩy : (actualSlots S).stageProj 2 (C.toChain.stageMap 1 p) ∈ Ω₀ :=
      hpt _ hy hP
    have hca : ContDiffAt ℝ ∞ (fun z => a₀ ((actualSlots S).stageProj 2 z))
        (C.toChain.stageMap 1 p) :=
      (hcd.contDiffAt (hΩo.mem_nhds hΩy)).comp (C.toChain.stageMap 1 p)
        ((actualSlots S).stageProj 2).contDiff.contDiffAt
    have hhd : DifferentiableAt ℝ h (C.toChain.stageMap 1 p) :=
      (hca.differentiableAt (by simp)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hVo.mem_nhds hyV) fun z hz => hVeq z hz)
    exact C.surjective_comp_height (Bs.source_one_subset_edgeParent hp) hT hhd hreg3

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end EdgeSlimFunBody

section SlimFaceEndBody

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ¹" => EuclideanSpace ℝ (Fin 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

include C in
theorem faceValue_isEnd (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (hεr : εr < 1 / 2) {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000)
    (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) {N : ℕ} (γ' : Fin N → SmoothEmbeddedBaseArc (dec.bases.base 2))
    (hU : ⋃ i, (γ' i).toFun '' Icc 0 1 = dec.slim.K₃ ∩ dec.bases.slimBaseDomain)
    (hsub : ∀ i : Fin N, ∃ (k : Fin dec.slim.arcCount) (s e : ℝ), 0 ≤ s ∧ s < e ∧ e ≤ 1 ∧
      ∀ u, (γ' i).toFun u = dec.slim.arc k (s + (e - s) * u))
    {p : W.Carrier} (hpf : p ∈ frontier C.toChain.zeroDomainCuspCoreInteriorComplement)
    (hpD : C.toChain.stageMap 2 p ∈ dec.slim.K₃ ∩ dec.bases.slimBaseDomain) :
    ∃ (i : Fin N) (b : Bool), (γ' i).toFun (iccEnd b) = C.toChain.stageMap 2 p := by
  obtain ⟨i, t, ht, hti⟩ := mem_iUnion.1 (hU ▸ hpD)
  by_cases h0 : t = 0
  · subst h0
    exact ⟨i, false, hti⟩
  by_cases h1 : t = 1
  · subst h1
    exact ⟨i, true, hti⟩
  exfalso
  obtain ⟨k, s, e, hs, hse, he, hfun⟩ := hsub i
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
  obtain ⟨hsat, -⟩ := C.row_extras hεr hrd hrd4 hrdc hprem hθ dec.fibres
  have hmem : s + (e - s) * t ∈ Ioo s e := ⟨by nlinarith, by nlinarith⟩
  have hfp : C.toChain.stageMap 2 p ∈ dec.slim.arc k '' Ioo s e :=
    ⟨s + (e - s) * t, hmem, by rw [← hfun, hti]⟩
  have hR : IsOpen {q : W.Carrier | C.toChain.stageMap 2 q ∈ dec.slim.arc k '' Ioo s e} :=
    C.isOpen_slimArc_preimage dec.fibres dec.slim k hs he
  have hnot : ¬ {q : W.Carrier | C.toChain.stageMap 2 q ∈ dec.slim.arc k '' Ioo s e} ⊆
      C.toChain.zeroDomainCuspCoreInteriorComplement := fun hsub' => hpf.2 (interior_maximal hsub' hR hfp)
  obtain ⟨q, ⟨t'', ht'', hq3⟩, hqM⟩ := not_subset.1 hnot
  have hmemI : t'' ∈ Icc (0 : ℝ) 1 := ⟨hs.trans ht''.1.le, ht''.2.le.trans he⟩
  have hqb : C.toChain.stageMap 2 q ∈ dec.bases.base 2 :=
    hq3 ▸ dec.slim.arc_subset_base k ⟨t'', hmemI, rfl⟩
  have hqX : q ∈ dec.bases.source 2 := C.mem_source_of_stageMap_mem_base dec hqb
  have hu : (t'' - s) / (e - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht''.1]) (sub_pos.2 hse).le,
      (div_le_one (sub_pos.2 hse)).2 (by linarith [ht''.2])⟩
  have hqC : C.toChain.stageMap 2 q ∈ dec.slim.K₃ ∩ dec.bases.slimBaseDomain := by
    rw [← hU]
    refine mem_iUnion.2 ⟨i, (t'' - s) / (e - s), hu, ?_⟩
    rw [hfun, mul_div_cancel₀ _ (sub_pos.2 hse).ne', ← hq3]
    congr 1
    ring
  exact hqM (hsat.subset ⟨hqX, hqC.2⟩).1

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

end SlimFaceEndBody

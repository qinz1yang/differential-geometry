module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeCuspFaceFun
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeSlimFun
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeZeroFaceFun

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

def slimLabelLo : Bool → ℝ
  | false => 0
  | true => 1 / 3

def slimLabelHi : Bool → ℝ
  | false => 2 / 3
  | true => 1

theorem slimLabelLo_nonneg (e : Bool) : 0 ≤ slimLabelLo e := by
  cases e <;> norm_num [slimLabelLo]

theorem slimLabelLo_lt_Hi (e : Bool) : slimLabelLo e < slimLabelHi e := by
  cases e <;> norm_num [slimLabelLo, slimLabelHi]

theorem slimLabelHi_le_one (e : Bool) : slimLabelHi e ≤ 1 := by
  cases e <;> norm_num [slimLabelHi]

theorem Ioo_zero_one_subset_labels {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ e : Bool, t ∈ Ioo (slimLabelLo e) (slimLabelHi e) := by
  by_cases h : t < 2 / 3
  · exact ⟨false, by simpa [slimLabelLo, slimLabelHi] using ⟨ht.1, h⟩⟩
  · exact ⟨true, by
      simp only [slimLabelLo, slimLabelHi]
      exact ⟨by linarith, ht.2⟩⟩

theorem Ioo_label_subset (e : Bool) {t : ℝ} (ht : t ∈ Ioo (slimLabelLo e)
    (slimLabelHi e)) : t ∈ Ioo (0 : ℝ) 1 := by
  cases e
  · simp only [slimLabelLo, slimLabelHi] at ht
    exact ⟨ht.1, by linarith [ht.2]⟩
  · simp only [slimLabelLo, slimLabelHi] at ht
    exact ⟨by linarith [ht.1], ht.2⟩

theorem pointwise_sign_of_fibre {W' H' : Type*} {X : Set W'} {f : W' → H'} {R P : Set W'}
    (hRP : Disjoint R P) {h : ℝ} {y : H'} {p : W'} (hp : p ∈ X ∩ f ⁻¹' {y})
    (h1 : h < 0 ↔ X ∩ f ⁻¹' {y} ⊆ R) (h2 : h = 0 ↔ X ∩ f ⁻¹' {y} ⊆ P)
    (h3 : 0 < h ↔ X ∩ f ⁻¹' {y} ⊆ (R ∪ P)ᶜ) :
    (h < 0 ↔ p ∈ R) ∧ (h = 0 ↔ p ∈ P) ∧ (0 < h ↔ p ∉ R ∪ P) := by
  rcases lt_trichotomy h 0 with hlt | heq | hgt
  · have hpR : p ∈ R := h1.mp hlt hp
    refine ⟨⟨fun _ => hpR, fun _ => hlt⟩, ⟨fun h0 => absurd h0 hlt.ne, fun hpP => ?_⟩,
      ⟨fun hg => absurd hg hlt.not_gt, fun hn => absurd (Or.inl hpR) hn⟩⟩
    exact absurd hpP (Set.disjoint_left.mp hRP hpR)
  · have hpP : p ∈ P := h2.mp heq hp
    exact ⟨⟨fun hl => absurd heq hl.ne, fun hpR => absurd hpR (Set.disjoint_right.mp hRP hpP)⟩,
      ⟨fun _ => hpP, fun _ => heq⟩,
      ⟨fun hg => absurd heq hg.ne', fun hn => absurd (Or.inr hpP) hn⟩⟩
  · have hpn : p ∉ R ∪ P := h3.mp hgt hp
    exact ⟨⟨fun hl => absurd hl hgt.not_gt, fun hpR => absurd (Or.inl hpR) hpn⟩,
      ⟨fun h0 => absurd h0 hgt.ne', fun hpP => absurd (Or.inr hpP) hpn⟩,
      ⟨fun _ => hpn, fun _ => hgt⟩⟩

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

def labelRemoved {Bs : Bases C.toChain} (Kc : CompactSlimChoice Bs) :
    Kc.EdgeFaceLabel → Set W.Carrier
  | .inl k => interior (C.toChain.actualZeroDomain k)
  | .inr (.inl i) => interior (C.toChain.cuspCore i)
  | .inr (.inr je) => {q | C.toChain.stageMap 2 q ∈
      Kc.arc je.1 '' Ioo (slimLabelLo je.2) (slimLabelHi je.2)}

def labelZero {Bs : Bases C.toChain} (Kc : CompactSlimChoice Bs) :
    Kc.EdgeFaceLabel → Set W.Carrier
  | .inl k => C.toChain.actualZeroFace k
  | .inr (.inl i) => C.toChain.cuspFront i
  | .inr (.inr je) => {q | C.toChain.stageMap 2 q = Kc.arc je.1 (slimLabelLo je.2) ∨
      C.toChain.stageMap 2 q = Kc.arc je.1 (slimLabelHi je.2)}

theorem stageMap_two_eq_proj (p : W.Carrier) :
    C.toChain.stageMap 2 p =
      (actualSlots S).stageProj 2 (C.toChain.stageMap 1 p) :=
  ((stageProj_one_two S (C.toChain.E p)).1).symm

variable {C} in
theorem arc_Icc_iff {Bs : Bases C.toChain}
    {Kc : CompactSlimChoice Bs} {j : Fin Kc.arcCount} {ta tb : ℝ} (hab : ta ≤ tb)
    {z : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)} :
    z ∈ Kc.arc j '' Icc ta tb ↔
      z ∈ Kc.arc j '' Ioo ta tb ∨ z = Kc.arc j ta ∨ z = Kc.arc j tb := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl (by rw [h]))
    · rcases ht.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inr (by rw [h']))
      · exact Or.inl ⟨t, ⟨h, h'⟩, rfl⟩
  · rintro (⟨t, ht, rfl⟩ | rfl | rfl)
    · exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    · exact ⟨ta, ⟨le_rfl, hab⟩, rfl⟩
    · exact ⟨tb, ⟨hab, le_rfl⟩, rfl⟩

theorem exists_labelFun {Bs : Bases C.toChain}
    (WF : BoundarySmoothWholeFiberSpec C.toChain Bs) (Z : BoundaryZeroDomains C.toChain Bs)
    {rd : ℝ} (hrd : 0 < rd) (hrd4 : rd < 1 / 10000) (hrdc : 20 * (c 2 + 1) * rd < 1 / 1000000)
    (hprem : 1000 * δn ^ 2 < w / (2 * (1 + 2 * Λ⁻¹) ^ 3) * min (1 / 2) (rd / 4) ^ 2)
    (hθ : θ < 1 / 100) (Kc : CompactSlimChoice Bs) (ℓ : Kc.EdgeFaceLabel) :
    ∃ h : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ,
      ContinuousOn h (Bs.base 1) ∧
      (∀ p ∈ Bs.source 1,
        (h (C.toChain.stageMap 1 p) < 0 ↔ p ∈ C.labelRemoved Kc ℓ) ∧
        (h (C.toChain.stageMap 1 p) = 0 ↔ p ∈ C.labelZero Kc ℓ) ∧
        (0 < h (C.toChain.stageMap 1 p) ↔
          p ∉ C.labelRemoved Kc ℓ ∪ C.labelZero Kc ℓ)) ∧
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
  have himg : ∀ p ∈ Bs.source 1, C.toChain.stageMap 1 p ∈ Bs.base 1 := fun p hp =>
    Bs.image_eq 1 ▸ mem_image_of_mem _ hp
  rcases ℓ with k | i | je
  · obtain ⟨h, hc, hsgn, hG, hsm⟩ := C.exists_zeroFaceFun WF Z k
    have hdisj : Disjoint (interior (C.toChain.actualZeroDomain k))
        (C.toChain.actualZeroFace k) := by
      rw [← Z.frontier_eq k]
      exact Set.disjoint_left.mpr fun x hx hxf => hxf.2 hx
    have hunion : interior (C.toChain.actualZeroDomain k) ∪
        C.toChain.actualZeroFace k = C.toChain.actualZeroDomain k := by
      rw [← Z.frontier_eq k, ← closure_eq_interior_union_frontier,
        (Z.isCompact_domain k).isClosed.closure_eq]
    refine ⟨h, hc, fun p hp => ?_, hG, hsm⟩
    obtain ⟨h1, h2, h3⟩ := hsgn _ (himg p hp)
    rw [← hunion] at h3
    exact pointwise_sign_of_fibre (X := Bs.source 1) (f := C.toChain.stageMap 1) hdisj
      ⟨hp, rfl⟩ h1 h2 h3
  · obtain ⟨h, hc, hsgn, hG, hsm⟩ := C.exists_cuspFaceFun WF hrd hrd4 hrdc hprem hθ i
    have hcomp := (C.cuspCore_on_boundary_chain_component hrd hrd4 hrdc hprem hθ).1
    have hF : frontier (C.toChain.cuspCore i) = C.toChain.cuspFront i :=
      (hcomp i).relative_frontier_eq
    have hdisj : Disjoint (interior (C.toChain.cuspCore i)) (C.toChain.cuspFront i) := by
      rw [← hF]
      exact Set.disjoint_left.mpr fun x hx hxf => hxf.2 hx
    have hCc : IsClosed (C.toChain.cuspCore i) := (hcomp i).compact_core.isClosed
    have hunion : interior (C.toChain.cuspCore i) ∪ C.toChain.cuspFront i =
        C.toChain.cuspCore i := by
      rw [← hF, ← closure_eq_interior_union_frontier, hCc.closure_eq]
    refine ⟨h, hc, fun p hp => ?_, hG, hsm⟩
    obtain ⟨h1, h2, h3⟩ := hsgn _ (himg p hp)
    rw [← hunion] at h3
    exact pointwise_sign_of_fibre (X := Bs.source 1) (f := C.toChain.stageMap 1) hdisj
      ⟨hp, rfl⟩ h1 h2 h3
  · obtain ⟨h, hc, hsgn, hG, hsm⟩ := C.exists_slimIntervalFun WF Kc je.1
      (slimLabelLo_nonneg je.2) (slimLabelLo_lt_Hi je.2) (slimLabelHi_le_one je.2)
    refine ⟨h, hc, fun p hp => ?_, hG, hsm⟩
    obtain ⟨h1, h2, h3⟩ := hsgn _ (himg p hp)
    rw [← C.stageMap_two_eq_proj p] at h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    rw [h3]
    change C.toChain.stageMap 2 p ∉ Kc.arc je.1 '' Icc (slimLabelLo je.2)
      (slimLabelHi je.2) ↔ ¬ (C.toChain.stageMap 2 p ∈ Kc.arc je.1 ''
        Ioo (slimLabelLo je.2) (slimLabelHi je.2) ∨
        C.toChain.stageMap 2 p = Kc.arc je.1 (slimLabelLo je.2) ∨
        C.toChain.stageMap 2 p = Kc.arc je.1 (slimLabelHi je.2))
    rw [arc_Icc_iff (C := C) (Kc := Kc) (j := je.1) (slimLabelLo_lt_Hi je.2).le]

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

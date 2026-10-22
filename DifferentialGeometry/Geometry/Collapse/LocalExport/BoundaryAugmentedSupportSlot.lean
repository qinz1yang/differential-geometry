import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.SupportListsZero
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPacketsBFR
import DifferentialGeometry.Geometry.Fibration.ActualWholeSupportCount

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def augmentedSupportList_BCG8b {α β : Type*} (Jint : Set α) (Jb : Set β) : Set (α ⊕ β) :=
  Sum.inl '' Jint ∪ Sum.inr '' Jb

theorem inl_mem_augmentedSupportList_BCG8b {α β : Type*} {Jint : Set α} {Jb : Set β} {i : α} :
    Sum.inl i ∈ augmentedSupportList_BCG8b Jint Jb ↔ i ∈ Jint := by
  constructor
  · rintro (⟨i', hi', hii'⟩ | ⟨b, -, hb⟩)
    · rwa [← Sum.inl_injective hii']
    · exact absurd hb Sum.inr_ne_inl
  · exact fun hi => Or.inl ⟨i, hi, rfl⟩

theorem inr_mem_augmentedSupportList_BCG8b {α β : Type*} {Jint : Set α} {Jb : Set β} {b : β} :
    Sum.inr b ∈ augmentedSupportList_BCG8b Jint Jb ↔ b ∈ Jb := by
  constructor
  · rintro (⟨i, -, hi⟩ | ⟨b', hb', hbb'⟩)
    · exact absurd hi Sum.inl_ne_inr
    · rwa [← Sum.inr_injective hbb']
  · exact fun hb => Or.inr ⟨b, hb, rfl⟩

theorem ncard_augmentedSupportList_BCG8b {α β : Type*} {Jint : Set α} {Jb : Set β}
    (hJ : Jint.Finite) (hB : Jb.Finite) :
    (augmentedSupportList_BCG8b Jint Jb).ncard = Jint.ncard + Jb.ncard := by
  have hdisj : Disjoint (Sum.inl '' Jint : Set (α ⊕ β)) (Sum.inr '' Jb) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    exact Sum.inr_ne_inl hb
  rw [augmentedSupportList_BCG8b, Set.ncard_union_eq hdisj (hJ.image _) (hB.image _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

theorem ncard_augmentedSupportList_le_succ_BCG8b {α β : Type*} {Jint : Set α} {Jb : Set β}
    {N : ℕ} (hJ : Jint.Finite) (hJN : Jint.ncard ≤ N) (hB : Jb.Subsingleton) :
    (augmentedSupportList_BCG8b Jint Jb).ncard ≤ N + 1 := by
  rw [ncard_augmentedSupportList_BCG8b hJ hB.finite]
  have h1 : Jb.ncard ≤ 1 := (Set.ncard_le_one hB.finite).mpr fun a ha b hb => hB ha hb
  omega

theorem ncard_augmentedSupportList_zero_le_BCG8b {α γ β : Type*} {S : Set α} {Z : Set γ}
    {Jb : Set β} (hS : S.Finite) (hZ : Z.Finite) (hB : Jb.Subsingleton)
    (hZB : Jb.Nonempty → Z = ∅) :
    (augmentedSupportList_BCG8b (augmentedSupportList_BCG8b S Z) Jb).ncard ≤
      S.ncard + max Z.ncard 1 := by
  have hSZ : (augmentedSupportList_BCG8b S Z).Finite := (hS.image _).union (hZ.image _)
  rw [ncard_augmentedSupportList_BCG8b hSZ hB.finite, ncard_augmentedSupportList_BCG8b hS hZ]
  rcases Jb.eq_empty_or_nonempty with hB0 | hB0
  · rw [hB0, Set.ncard_empty]
    have := le_max_left Z.ncard 1
    omega
  · rw [hZB hB0, Set.ncard_empty]
    have h1 : Jb.ncard ≤ 1 := (Set.ncard_le_one hB.finite).mpr fun a ha b hb => hB ha hb
    have := le_max_right (0 : ℕ) 1
    omega

namespace BoundaryCollarPacket

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

def boundarySupportList_BCG8b (P : BoundaryCollarPacket W g K A w₀ ε) (p : W.Carrier) (r : ℝ) :
    Set (Fin P.cusp.count) :=
  {b | (tsupport (P.block b) ∩ riemannianBallOf g p r).Nonempty}

theorem mem_boundarySupportList_BCG8b {P : BoundaryCollarPacket W g K A w₀ ε} {p : W.Carrier}
    {r : ℝ} {b : Fin P.cusp.count} :
    b ∈ P.boundarySupportList_BCG8b p r ↔
      (tsupport (P.block b) ∩ riemannianBallOf g p r).Nonempty :=
  Iff.rfl

theorem mem_boundarySupportList_iff_edist_BCG8b {P : BoundaryCollarPacket W g K A w₀ ε}
    {p : W.Carrier} {r : ℝ} {b : Fin P.cusp.count} :
    b ∈ P.boundarySupportList_BCG8b p r ↔
      ∃ x ∈ tsupport (P.block b), riemannianEDistOf g p x < ENNReal.ofReal r :=
  ⟨fun ⟨x, hx, hxD⟩ => ⟨x, hx, hxD⟩, fun ⟨x, hx, hxD⟩ => ⟨x, hx, hxD⟩⟩

theorem boundarySupportList_subsingleton_BCG8b (P : BoundaryCollarPacket W g K A w₀ ε)
    (hε : ε ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ Δ β₁ C : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    (hC : C ≤ 95 / 100 * (1000000 * Δ)) (p : W.Carrier) :
    (P.boundarySupportList_BCG8b p (C * ρ p)).Subsingleton := by
  obtain ⟨hL, hΛC, hr, -⟩ := bcg01_parameters_BCG1 hΛ hΔ hβ₁ hΛΔ hC hreq (le_refl _)
  have hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < β₁ ^ 3 / 1000 := fun i q hq =>
    (bcg01_parameters_BCG1 hΛ hΔ hβ₁ hΛΔ hC hreq (hcol i q hq)).2.2.2
  intro i hi j hj
  exact P.subsingleton_supports_meeting_reference_domain hε hdisj hρ hΛ.le hlip hsmall hL hC hΛC
    hr p ((mem_boundarySupportList_iff_edist_BCG8b (P := P)).mp hi)
    ((mem_boundarySupportList_iff_edist_BCG8b (P := P)).mp hj)

theorem ncard_boundarySupportList_le_one_BCG8b (P : BoundaryCollarPacket W g K A w₀ ε)
    (hε : ε ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ Δ β₁ C : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    (hC : C ≤ 95 / 100 * (1000000 * Δ)) (p : W.Carrier) :
    (P.boundarySupportList_BCG8b p (C * ρ p)).ncard ≤ 1 :=
  (Set.ncard_le_one (Set.toFinite _)).mpr fun _ ha _ hb =>
    P.boundarySupportList_subsingleton_BCG8b hε hdisj hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq hC p ha hb

theorem bcg03_mem_boundarySupportList_BCG8b (P : BoundaryCollarPacket W g K A w₀ ε)
    (hε : ε ≤ 1 / 4) {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ Δ β₁ C : ℝ} (hΛ : 0 < Λ)
    (hΔ : 0 < Δ) (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    (hC : C ≤ 95 / 100 * (1000000 * Δ)) {ι : Type*} (c : ι → W.Carrier) (R : ι → ℝ)
    (hsep : ∀ k (i : Fin P.cusp.count), Disjoint (riemannianBallOf g (c k) (R k))
      ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) {p : W.Carrier}
    {b : Fin P.cusp.count} (hb : b ∈ P.boundarySupportList_BCG8b p (C * ρ p)) :
    ρ p < β₁ ^ 3 / 500 ∧
      (∀ y ∈ riemannianBallOf g p (C * ρ p), ∃ q ∈ cuspDomain, (P.cusp.collar b).toFun q = y ∧
        19 < q.2.val 0 ∧ q.2.val 0 < 91 ∧ 19 < P.height b y ∧ P.height b y < 91) ∧
      ∀ k, Disjoint (riemannianBallOf g p (C * ρ p)) (riemannianBallOf g (c k) (R k)) := by
  obtain ⟨hL, hΛC, hr, -⟩ := bcg01_parameters_BCG1 hΛ hΔ hβ₁ hΛΔ hC hreq (le_refl _)
  have hsmall : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) < β₁ ^ 3 / 1000 := fun i q hq =>
    (bcg01_parameters_BCG1 hΛ hΔ hβ₁ hΛΔ hC hreq (hcol i q hq)).2.2.2
  obtain ⟨hρp, hband, hzero⟩ := P.bcg01_zero_exclusion_BCG1 hε hρ hΛ.le hlip hsmall hL hC hΛC hr
    ((mem_boundarySupportList_iff_edist_BCG8b (P := P)).mp hb) c R (fun k => hsep k b)
  exact ⟨by linarith only [hρp], hband, hzero⟩

theorem ncard_augmented_le_BCG8b (P : BoundaryCollarPacket W g K A w₀ ε) (hε : ε ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ Δ β₁ C : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    (hC : C ≤ 95 / 100 * (1000000 * Δ)) (p : W.Carrier) {α : Type*} {Jint : Set α} {N : ℕ}
    (hJ : Jint.Finite) (hJN : Jint.ncard ≤ N) :
    (augmentedSupportList_BCG8b Jint (P.boundarySupportList_BCG8b p (C * ρ p))).ncard ≤ N + 1 :=
  ncard_augmentedSupportList_le_succ_BCG8b hJ hJN
    (P.boundarySupportList_subsingleton_BCG8b hε hdisj hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq hC p)

theorem ncard_augmented_zero_le_BCG8b (P : BoundaryCollarPacket W g K A w₀ ε) (hε : ε ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ Δ β₁ C : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    (hC : C ≤ 95 / 100 * (1000000 * Δ)) {ι : Type*} [Finite ι] (c : ι → W.Carrier) (R : ι → ℝ)
    (hsep : ∀ k (i : Fin P.cusp.count), Disjoint (riemannianBallOf g (c k) (R k))
      ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) (p : W.Carrier)
    {α : Type*} {S : Set α} (hS : S.Finite) :
    (augmentedSupportList_BCG8b (augmentedSupportList_BCG8b S {k : ι |
        (riemannianBallOf g (c k) (R k) ∩ riemannianBallOf g p (C * ρ p)).Nonempty})
      (P.boundarySupportList_BCG8b p (C * ρ p))).ncard ≤
      S.ncard + max {k : ι |
        (riemannianBallOf g (c k) (R k) ∩ riemannianBallOf g p (C * ρ p)).Nonempty}.ncard 1 := by
  refine ncard_augmentedSupportList_zero_le_BCG8b hS (Set.toFinite _)
    (P.boundarySupportList_subsingleton_BCG8b hε hdisj hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq hC p)
    fun ⟨b, hb⟩ => ?_
  have hzero := (P.bcg03_mem_boundarySupportList_BCG8b hε hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq hC c R
    hsep hb).2.2
  rw [Set.eq_empty_iff_forall_notMem]
  rintro k ⟨y, hyk, hyD⟩
  exact Set.disjoint_left.mp (hzero k) hyD hyk

private theorem boundarySupportList_height_zero_BCG8b
    (P : BoundaryCollarPacket W g K A w₀ ε) (hε : ε ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    {ρ : W.Carrier → ℝ} (hρ : ∀ x, 0 < ρ x) {Λ Δ β₁ : ℝ} (hΛ : 0 < Λ) (hΔ : 0 < Δ)
    (hβ₁ : 0 < β₁)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β₁ ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β₁ ^ 3 * (1000000 * Δ) < 1)
    {ι : Type*} (c : ι → W.Carrier) (R : ι → ℝ)
    (hsep : ∀ k (i : Fin P.cusp.count), Disjoint (riemannianBallOf g (c k) (R k))
      ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    (C : ℝ) (hC : C ≤ 95 / 100 * (1000000 * Δ)) (p : W.Carrier) :
    (P.boundarySupportList_BCG8b p (C * ρ p)).Subsingleton ∧
      ∀ bb ∈ P.boundarySupportList_BCG8b p (C * ρ p),
        ρ p < β₁ ^ 3 / 500 ∧
        (∀ y ∈ riemannianBallOf g p (C * ρ p), 19 < P.height bb y ∧ P.height bb y < 91) ∧
        ∀ k, Disjoint (riemannianBallOf g p (C * ρ p)) (riemannianBallOf g (c k) (R k)) := by
  refine ⟨P.boundarySupportList_subsingleton_BCG8b hε hdisj hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq hC p,
    fun bb hbb => ?_⟩
  have hmem := P.bcg03_mem_boundarySupportList_BCG8b hε hρ hΛ hΔ hβ₁ hlip hcol hΛΔ hreq hC c R
    hsep hbb
  exact ⟨hmem.1, fun y hy => (hmem.2.1 y hy).elim (fun _ hq => hq.2.2.2.2), hmem.2.2⟩

end BoundaryCollarPacket

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted_BDRY1 interiorManifold_BDRY1
  connectedSpace_interior_BDRY2

theorem LocalPacketsOnB.bcg03_boundary_support_lists_BCG8b (W : CompactCarrier.{0})
    [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollarPacket W g K A w₀ εB) (hεB : εB ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ₁ : 0 < β 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (U₁ U₂ Ue₁ Ue₂ : Set (W.pieceInterior ⊤))
      (F : LocalPacketsOnB (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂),
      (letI := F.instMetricN
       letI := F.instChartedN
       letI := F.instMetricC
       ∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
        Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
          ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) →
      letI := F.instMetricN
      letI := F.instChartedN
      letI := F.instMetricC
      (∀ j ∈ F.circle.centres,
        (P.boundarySupportList_BCG8b j.val (10 * ρ j)).Subsingleton ∧
        ∀ bb ∈ P.boundarySupportList_BCG8b j.val (10 * ρ j),
          ρ j < β 1 ^ 3 / 500 ∧
          (∀ y ∈ riemannianBallOf g j.val (10 * ρ j), 19 < P.height bb y ∧ P.height bb y < 91) ∧
          ∀ z (hz : z ∈ F.zero.centres),
            Disjoint (riemannianBallOf g j.val (10 * ρ j))
              (riemannianBallOf g z.val (F.zero.zero z hz).radius)) ∧
      (∀ j ∈ F.edgeB.centres,
        (P.boundarySupportList_BCG8b j.val (20 * Δ * ρ j)).Subsingleton ∧
        ∀ bb ∈ P.boundarySupportList_BCG8b j.val (20 * Δ * ρ j),
          ρ j < β 1 ^ 3 / 500 ∧
          (∀ y ∈ riemannianBallOf g j.val (20 * Δ * ρ j),
            19 < P.height bb y ∧ P.height bb y < 91) ∧
          ∀ z (hz : z ∈ F.zero.centres),
            Disjoint (riemannianBallOf g j.val (20 * Δ * ρ j))
              (riemannianBallOf g z.val (F.zero.zero z hz).radius)) ∧
      ∀ j ∈ F.slim.centres,
        (P.boundarySupportList_BCG8b j.val (950000 * Δ * ρ j)).Subsingleton ∧
        ∀ bb ∈ P.boundarySupportList_BCG8b j.val (950000 * Δ * ρ j),
          ρ j < β 1 ^ 3 / 500 ∧
          (∀ y ∈ riemannianBallOf g j.val (950000 * Δ * ρ j),
            19 < P.height bb y ∧ P.height bb y < 91) ∧
          ∀ z (hz : z ∈ F.zero.centres),
            Disjoint (riemannianBallOf g j.val (950000 * Δ * ρ j))
              (riemannianBallOf g z.val (F.zero.zero z hz).radius) := by
  intro _ U₁ U₂ Ue₁ Ue₂ F hsep
  let instM_BCG8b : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have key : ∀ (C : ℝ), C ≤ 95 / 100 * (1000000 * Δ) → ∀ p : W.pieceInterior ⊤,
      (P.boundarySupportList_BCG8b p.val (C * ρ p)).Subsingleton ∧
      ∀ bb ∈ P.boundarySupportList_BCG8b p.val (C * ρ p),
        ρ p < β 1 ^ 3 / 500 ∧
        (∀ y ∈ riemannianBallOf g p.val (C * ρ p), 19 < P.height bb y ∧ P.height bb y < 91) ∧
        ∀ z (hz : z ∈ F.zero.centres),
          Disjoint (riemannianBallOf g p.val (C * ρ p))
            (riemannianBallOf g z.val (F.zero.zero z hz).radius) := by
    intro C hC p
    have hlist := P.boundarySupportList_height_zero_BCG8b hεB hdisj hρ hΛ hΔ0 hβ₁ hlip hcol
      hΛΔ hreq (fun z : {z // z ∈ F.zero.centres} => z.1.val)
      (fun z => (F.zero.zero z.1 z.2).radius) (fun z i => hsep z.1 z.2 i) C hC p.val
    refine ⟨hlist.1, fun bb hbb => ?_⟩
    have hmem := hlist.2 bb hbb
    exact ⟨hmem.1, hmem.2.1, fun z hz => hmem.2.2 ⟨z, hz⟩⟩
  refine ⟨fun j _ => key 10 (by linarith only [hΔ]) j,
    fun j _ => key (20 * Δ) (by linarith only [hΔ]) j,
    fun j _ => key (950000 * Δ) (by linarith only [hΔ]) j⟩

theorem bcg03_augmented_count_BFR_BCG8b (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {K : ℕ} {A : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollarPacket W g K A w₀ εB) (hεB : εB ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {Kf : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ₁ : 0 < β 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (U₁ U₂ Ue₁ Ue₂ : Set (W.pieceInterior ⊤))
      (F : LocalPacketsOnBFR (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs Kf σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
          U₁ U₂ Ue₁ Ue₂)
      {α : Type} {Jint : Set α}, Jint.Finite → Jint.ncard ≤ tcp01SupportBound →
      (∀ j ∈ F.circle.centres,
        (augmentedSupportList_BCG8b Jint (P.boundarySupportList_BCG8b j.val (10 * ρ j))).ncard ≤
          tcp01SupportBound + 1) ∧
      (∀ j ∈ F.edgeB.centres,
        (augmentedSupportList_BCG8b Jint
          (P.boundarySupportList_BCG8b j.val (20 * Δ * ρ j))).ncard ≤ tcp01SupportBound + 1) ∧
      ∀ j ∈ F.slim.centres,
        (augmentedSupportList_BCG8b Jint
          (P.boundarySupportList_BCG8b j.val (950000 * Δ * ρ j))).ncard ≤
            tcp01SupportBound + 1 := by
  intro _ U₁ U₂ Ue₁ Ue₂ F α Jint hJ hJN
  let instM_BCG8b : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  refine ⟨fun j _ => ?_, fun j _ => ?_, fun j _ => ?_⟩
  · exact P.ncard_augmented_le_BCG8b hεB hdisj hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ hreq
      (by linarith only [hΔ]) j.val hJ hJN
  · exact P.ncard_augmented_le_BCG8b hεB hdisj hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ hreq
      (by linarith only [hΔ]) j.val hJ hJN
  · exact P.ncard_augmented_le_BCG8b hεB hdisj hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ hreq
      (by linarith only [hΔ]) j.val hJ hJN

end DifferentialGeometry.Geometry.Collapse

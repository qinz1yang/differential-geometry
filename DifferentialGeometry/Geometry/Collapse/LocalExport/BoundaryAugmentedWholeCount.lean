module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidity
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupportSlot
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryWholeSupportCount

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

def imageMeetingList {X M : Type*} (f : X → M) (J : Set X) (S : X → Set X) (D : Set M) :
    Set X :=
  {k | k ∈ J ∧ (f '' S k ∩ D).Nonempty}

theorem imageMeetingList_eq {X M : Type*} {f : X → M} (hf : Injective f) (J : Set X)
    (S : X → Set X) {B : Set X} {D : Set M} (hD : f '' B = D) :
    imageMeetingList f J S D = {k | k ∈ J ∧ (S k ∩ B).Nonempty} := by
  ext k
  simp only [imageMeetingList, ← hD, ← image_inter hf, image_nonempty, mem_ofPred_eq]

theorem imageMeetingList_finite {X M : Type*} (f : X → M) {J : Set X} (hJ : J.Finite)
    (S : X → Set X) (D : Set M) : (imageMeetingList f J S D).Finite :=
  hJ.subset fun _ hk => hk.1

theorem augmentedSupportList_finite {α β : Type*} {A : Set α} {B : Set β} (hA : A.Finite)
    (hB : B.Finite) : (augmentedSupportList A B).Finite :=
  (hA.image _).union (hB.image _)

section ZeroImage

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X} {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ} {U₁ U₂ : Set X}

def zeroImageMeetingList (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)
    {M : Type*} (f : X → M) (D : Set M) : Set X :=
  {k | ∃ hk : k ∈ Z.centres, (f '' tsupport (fun y => Calculus.annularCutoff
    Calculus.cutoffProfile ((Z.zero k hk).radial y)) ∩ D).Nonempty}

theorem zeroImageMeetingList_eq
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) {M : Type*} {f : X → M}
    (hf : Injective f) {p : X} {ℓ : ℝ} {D : Set M} (hD : f '' ball p (ℓ * ρ p) = D) :
    zeroImageMeetingList Z f D = zeroMeetingListOn Z p ℓ := by
  ext k
  simp only [zeroImageMeetingList, zeroMeetingListOn, ← hD, ← image_inter hf,
    image_nonempty, mem_ofPred_eq]

theorem zero_tsupport_subset_ball
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (he : e < 1 / 40)
    {k : X} (hk : k ∈ Z.centres) :
    tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile ((Z.zero k hk).radial y)) ⊆
      ball k (Z.zero k hk).radius := by
  intro x hx
  have h := (zero_cutoff_tsupport_subset_annulus Z he hk hx).2
  have hR := (Z.zero k hk).radius_pos
  rw [mem_ball, dist_comm]
  linarith

end ZeroImage

section RowLists

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

def circleEdgeSlimAugmentedInteriorList
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {M : Type*} (f : X → M) (D : Set M) : Set (X ⊕ (X ⊕ X)) :=
  augmentedSupportList
    (imageMeetingList f F.circle.centres (fun k => tsupport (F.circle.cutoff k)) D)
    (augmentedSupportList
      (imageMeetingList f F.edgeB.centres (fun k => tsupport (F.edgeB.cutoff k)) D)
      (imageMeetingList f F.slim.centres (fun k => tsupport (F.slim.cutoff k)) D))

def edgeSlimAugmentedInteriorList
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {M : Type*} (f : X → M) (D : Set M) : Set (X ⊕ X) :=
  augmentedSupportList
    (imageMeetingList f F.edgeB.centres (fun k => tsupport (F.edgeB.cutoff k)) D)
    (imageMeetingList f F.slim.centres (fun k => tsupport (F.slim.cutoff k)) D)

def slimAugmentedInteriorList
    (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂) {M : Type*} (f : X → M) (D : Set M) : Set X :=
  imageMeetingList f F.slim.centres (fun k => tsupport (F.slim.cutoff k)) D

namespace LocalChartFamilyWithEdgeFamilyOn

variable (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
  V vs U₁ U₂ Ue₁ Ue₂)

theorem ncard_circleEdgeSlimAugmentedInteriorList {M : Type*} {f : X → M} (hf : Injective f) {p : X}
    {r : ℝ} {D : Set M} (hD : f '' ball p r = D) :
    (circleEdgeSlimAugmentedInteriorList F f D).ncard = (bdCircleList F p r).ncard +
      (bdEdgeBList F p r).ncard + (bdSlimList F p r).ncard := by
  have hc := imageMeetingList_eq hf F.circle.centres (fun k => tsupport (F.circle.cutoff k)) hD
  have he := imageMeetingList_eq hf F.edgeB.centres
    (fun k => tsupport (F.edgeB.cutoff k)) hD
  have hs := imageMeetingList_eq hf F.slim.centres
    (fun k => tsupport (F.slim.cutoff k)) hD
  unfold circleEdgeSlimAugmentedInteriorList
  rw [hc, he, hs]
  change (augmentedSupportList (bdCircleList F p r)
    (augmentedSupportList (bdEdgeBList F p r) (bdSlimList F p r))).ncard = _
  rw [ncard_augmentedSupportList (F.bdCircleList_finite p r)
      (augmentedSupportList_finite (F.bdEdgeBList_finite p r)
        (F.bdSlimList_finite p r)),
    ncard_augmentedSupportList (F.bdEdgeBList_finite p r)
      (F.bdSlimList_finite p r)]
  ring

theorem ncard_edgeSlimAugmentedInteriorList {M : Type*} {f : X → M} (hf : Injective f) {p : X}
    {r : ℝ} {D : Set M} (hD : f '' ball p r = D) :
    (edgeSlimAugmentedInteriorList F f D).ncard =
      (bdEdgeBList F p r).ncard + (bdSlimList F p r).ncard := by
  have he := imageMeetingList_eq hf F.edgeB.centres
    (fun k => tsupport (F.edgeB.cutoff k)) hD
  have hs := imageMeetingList_eq hf F.slim.centres
    (fun k => tsupport (F.slim.cutoff k)) hD
  unfold edgeSlimAugmentedInteriorList
  rw [he, hs]
  exact ncard_augmentedSupportList (F.bdEdgeBList_finite p r)
    (F.bdSlimList_finite p r)

theorem slimAugmentedInteriorList_eq {M : Type*} {f : X → M} (hf : Injective f) {p : X}
    {r : ℝ} {D : Set M} (hD : f '' ball p r = D) :
    slimAugmentedInteriorList F f D = bdSlimList F p r :=
  imageMeetingList_eq hf F.slim.centres (fun k => tsupport (F.slim.cutoff k)) hD

end LocalChartFamilyWithEdgeFamilyOn

end RowLists

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN LocalChartFamilyWithZeroModelsOn.instChartedN
  LocalChartFamilyWithZeroModelsOn.instMetricC

theorem ncard_augmented_zero_slot_le {α γ κ : Type*} {S : Set α} {Z : Set γ} {Jb : Set κ}
    {N : ℕ} (hS : S.Finite) (hSN : S.ncard ≤ N) (hZ : Z.Finite) (hZ1 : Z.ncard ≤ 1)
    (hB : Jb.Subsingleton) (hZB : Jb.Nonempty → Z = ∅) :
    (augmentedSupportList (augmentedSupportList S Z) Jb).ncard ≤ N + 1 := by
  have hSZ : (augmentedSupportList S Z).Finite := (hS.image _).union (hZ.image _)
  rw [ncard_augmentedSupportList hSZ hB.finite, ncard_augmentedSupportList hS hZ]
  rcases Jb.eq_empty_or_nonempty with hB0 | hB0
  · rw [hB0, Set.ncard_empty]
    simpa using Nat.add_le_add hSN hZ1
  · rw [hZB hB0, Set.ncard_empty]
    have h1 : Jb.ncard ≤ 1 := (Set.ncard_le_one hB.finite).mpr fun a ha b hb => hB ha hb
    simpa using Nat.add_le_add hSN h1

theorem augmented_count (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {Kc : ℕ} {Ac : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollar W g Kc Ac w₀ εB) (hεB : εB ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz n : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ₁ : 0 < β 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 8 * (950000 * Δ) ≤ n)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) (O : Set (W.pieceInterior ⊤))
    (hO4 : {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ O)
    (hOeq : ∀ x ∈ O, ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤))
      (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3)
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
          {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM),
      (∀ z (hz : z ∈ F.zero.centres),
        Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
          riemannianBallOf g z.val (F.zero.zero z hz).radius) →
      (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
        Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
          ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) →
      (∀ j ∈ F.circle.centres,
        (augmentedSupportList (augmentedSupportList
            (circleEdgeSlimAugmentedInteriorList F.toLocalChartFamilyWithEdgeFamilyOn Subtype.val
              (riemannianBallOf g j.val (10 * ρ j)))
            (zeroImageMeetingList F.zero Subtype.val (riemannianBallOf g j.val (10 * ρ j))))
          (P.boundarySupportList j.val (10 * ρ j))).ncard ≤ supportCountBound + 1) ∧
      (∀ j ∈ F.edgeB.centres,
        (augmentedSupportList (augmentedSupportList
            (edgeSlimAugmentedInteriorList F.toLocalChartFamilyWithEdgeFamilyOn Subtype.val
              (riemannianBallOf g j.val (20 * Δ * ρ j)))
            (zeroImageMeetingList F.zero Subtype.val
              (riemannianBallOf g j.val (20 * Δ * ρ j))))
          (P.boundarySupportList j.val (20 * Δ * ρ j))).ncard ≤ supportCountBound + 1) ∧
      ∀ j ∈ F.slim.centres,
        (augmentedSupportList (augmentedSupportList
            (slimAugmentedInteriorList F.toLocalChartFamilyWithEdgeFamilyOn Subtype.val
              (riemannianBallOf g j.val (950000 * Δ * ρ j)))
            (zeroImageMeetingList F.zero Subtype.val
              (riemannianBallOf g j.val (950000 * Δ * ρ j))))
          (P.boundarySupportList j.val (950000 * Δ * ρ j))).ncard ≤
            supportCountBound + 1 := by
  intro _ oM F hzball hsep
  let instM_BCNT : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  have hΔ0 : 0 < Δ := lt_of_lt_of_le one_pos hΔ
  have h10Δ : (10 : ℝ) ≤ 950000 * Δ := by linarith only [hΔ]
  have h20Δ : 20 * Δ ≤ 950000 * Δ := by linarith only [hΔ]
  have h95Δ : 950000 * Δ = 95 / 100 * (1000000 * Δ) := by ring
  have heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x := fun x hx => hOeq x (hO4 hx)
  have hball : ∀ (Ca : ℝ), 0 ≤ Ca → Ca ≤ 950000 * Δ → ∀ j : W.pieceInterior ⊤,
      j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} →
      Subtype.val '' Metric.ball j (Ca * ρ j) = riemannianBallOf g j.val (Ca * ρ j) := by
    intro Ca hCa hCaΔ j hj
    have hj5 : ENNReal.ofReal 5 < distanceToBoundary W g j :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num)) hj
    have h := (subtype_image_ball_eq_riemannianBall_and_edist_eq W g ĝ heq ρ hρ (C := Ca / 4) (by positivity) hbcp
      (by linarith only [hCaΔ, hn]) j hj5).1
    rwa [show 4 * (Ca / 4) * ρ j = Ca * ρ j by ring] at h
  have hzero : ∀ (Ca : ℝ), Ca ≤ 95 / 100 * (1000000 * Δ) → ∀ j : W.pieceInterior ⊤,
      (P.boundarySupportList j.val (Ca * ρ j)).Nonempty →
      zeroImageMeetingList F.zero Subtype.val (riemannianBallOf g j.val (Ca * ρ j)) = ∅ := by
    rintro Ca hCa j ⟨bb, hbb⟩
    have hD := (P.mem_boundarySupportList hεB hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ hreq hCa
      (fun z : {z // z ∈ F.zero.centres} => z.1.val) (fun z => (F.zero.zero z.1 z.2).radius)
      (fun z i => hsep z.1 z.2 i) hbb).2.2
    rw [Set.eq_empty_iff_forall_notMem]
    rintro k ⟨hk, y, ⟨x, hx, rfl⟩, hyD⟩
    have hxb : x ∈ Metric.ball k (F.zero.zero k hk).radius :=
      zero_tsupport_subset_ball F.zero he hk hx
    have hxg : x.val ∈ riemannianBallOf g k.val (F.zero.zero k hk).radius := by
      rw [← hzball k hk]
      exact ⟨x, hxb, rfl⟩
    exact Set.disjoint_left.mp (hD ⟨k, hk⟩) hyD hxg
  have hzone : ∀ (ℓ : ℝ), 0 < ℓ → ℓ ≤ 950000 * Δ → ∀ j : W.pieceInterior ⊤,
      j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} →
      (zeroImageMeetingList F.zero Subtype.val
          (riemannianBallOf g j.val (ℓ * ρ j))).ncard ≤ 1 ∧
        (zeroImageMeetingList F.zero Subtype.val
          (riemannianBallOf g j.val (ℓ * ρ j))).Finite := by
    intro ℓ hℓ hℓΔ j hj
    rw [zeroImageMeetingList_eq F.zero Subtype.val_injective (hball ℓ hℓ.le hℓΔ j hj)]
    exact ⟨zero_list_le_one F hΛ.le hΔ hLΛ he hT j hℓ hℓΔ,
      F.zero.finite_centres.subset fun k hk => hk.choose⟩
  have hsub : ∀ (Ca : ℝ), Ca ≤ 95 / 100 * (1000000 * Δ) → ∀ j : W.pieceInterior ⊤,
      (P.boundarySupportList j.val (Ca * ρ j)).Subsingleton := fun Ca hCa j =>
    P.boundarySupportList_subsingleton hεB hdisj hρ hΛ hΔ0 hβ₁ hlip hcol hΛΔ hreq hCa j.val
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hjU : j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} :=
      (F.circle.centres_subset hj).1
    have hD := hball 10 (by norm_num) h10Δ j hjU
    have hS := F.toLocalChartFamilyWithEdgeFamilyOn.ncard_circleEdgeSlimAugmentedInteriorList Subtype.val_injective hD
    have hcount := (support_count F hΛ.le hΔ hLΛ hLmax he hT j).1
    obtain ⟨hZ1, hZf⟩ := hzone 10 (by norm_num) h10Δ j hjU
    refine ncard_augmented_zero_slot_le ?_ (hS.symm ▸ hcount) hZf hZ1
      (hsub 10 (h10Δ.trans h95Δ.le) j) (hzero 10 (h10Δ.trans h95Δ.le) j)
    exact augmentedSupportList_finite
      (imageMeetingList_finite _ F.circle.finite_centres _ _)
      (augmentedSupportList_finite (imageMeetingList_finite _ F.edgeB.finite_centres _ _)
        (imageMeetingList_finite _ F.slim.finite_centres _ _))
  · have hjU : j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} := by
      have h20 := F.edgeB.centres_subset hj
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by norm_num)) h20
    have hD := hball (20 * Δ) (by positivity) h20Δ j hjU
    have hS := F.toLocalChartFamilyWithEdgeFamilyOn.ncard_edgeSlimAugmentedInteriorList Subtype.val_injective hD
    have hcount := (whole_count F hΛ.le hΔ hLΛ hLmax he hT j).1
    obtain ⟨hZ1, hZf⟩ := hzone (20 * Δ) (by positivity) h20Δ j hjU
    refine ncard_augmented_zero_slot_le ?_ (hS.symm ▸ hcount) hZf hZ1
      (hsub (20 * Δ) (h20Δ.trans h95Δ.le) j) (hzero (20 * Δ) (h20Δ.trans h95Δ.le) j)
    exact augmentedSupportList_finite
      (imageMeetingList_finite _ F.edgeB.finite_centres _ _)
      (imageMeetingList_finite _ F.slim.finite_centres _ _)
  · have hjU : j ∈ {x : W.pieceInterior ⊤ | ENNReal.ofReal 10 < distanceToBoundary W g x} :=
      (F.slim.centres_subset hj).1
    have hD := hball (950000 * Δ) (by positivity) le_rfl j hjU
    have hS := F.toLocalChartFamilyWithEdgeFamilyOn.slimAugmentedInteriorList_eq Subtype.val_injective hD
    have hcount := (slim_count_le F hΛ.le hΔ hLΛ hLmax he hT j).1
    obtain ⟨hZ1, hZf⟩ := hzone (950000 * Δ) (by positivity) le_rfl j hjU
    refine ncard_augmented_zero_slot_le ?_ (hS.symm ▸ hcount) hZf hZ1
      (hsub (950000 * Δ) h95Δ.le j) (hzero (950000 * Δ) h95Δ.le j)
    exact imageMeetingList_finite _ F.slim.finite_centres _ _

theorem augmented_count_le_N {Kv : ℕ} {Av : ℝ → ℝ} {Dr : BoundaryEarlyData}
    {Tr : BoundaryThresholds Dr} (hv : BoundaryThresholdValidity.{u} Kv Av Dr Tr)
    (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) {Kc : ℕ} {Ac : ℝ → ℝ} {w₀ εB : ℝ}
    (P : BoundaryCollar W g Kc Ac w₀ εB) (hεB : εB ≤ 1 / 4)
    (hdisj : ∀ i j : Fin P.cusp.count, i ≠ j →
      Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}))
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz n : ℝ} (hΛ : 0 < Λ) (hΔ : 1 ≤ Δ)
    (hβ₁ : 0 < β 1)
    (hlip : ∀ x y, ENNReal.ofReal |ρ x - ρ y| ≤ ENNReal.ofReal Λ * riemannianEDistOf g x y)
    (hcol : ∀ (i : Fin P.cusp.count) (q : CuspHalfSpace), q.2.val 0 ≤ 96 →
      ρ ((P.cusp.collar i).toFun q) ≤ β 1 ^ 3 / 2000)
    (hΛΔ : 100 * Δ * Λ ≤ 1 / 1000000) (hreq : β 1 ^ 3 * (1000000 * Δ) < 1)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 8 * (950000 * Δ) ≤ n)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) (O : Set (W.pieceInterior ⊤))
    (hO4 : {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ O)
    (hOeq : ∀ x ∈ O, ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤))
      (oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3)
      (F : BoundaryLocalChartFamilyWithZeroSublevelTypes (W.pieceInterior ⊤) ĝ (inducedMetricSpace_hmetric ĝ) (fun x => ρ x)
          (fun x => hρ x) Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
          {x | ENNReal.ofReal 10 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 ≤ distanceToBoundary W g x}
          {x | ENNReal.ofReal 20 < distanceToBoundary W g x}
          {x | ENNReal.ofReal 35 ≤ distanceToBoundary W g x} oM),
      (∀ z (hz : z ∈ F.zero.centres),
        Subtype.val '' Metric.ball z (F.zero.zero z hz).radius =
          riemannianBallOf g z.val (F.zero.zero z hz).radius) →
      (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
        Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
          ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) →
      (∀ j ∈ F.circle.centres,
        (augmentedSupportList (augmentedSupportList
            (circleEdgeSlimAugmentedInteriorList F.toLocalChartFamilyWithEdgeFamilyOn Subtype.val
              (riemannianBallOf g j.val (10 * ρ j)))
            (zeroImageMeetingList F.zero Subtype.val (riemannianBallOf g j.val (10 * ρ j))))
          (P.boundarySupportList j.val (10 * ρ j))).ncard ≤ Dr.N) ∧
      (∀ j ∈ F.edgeB.centres,
        (augmentedSupportList (augmentedSupportList
            (edgeSlimAugmentedInteriorList F.toLocalChartFamilyWithEdgeFamilyOn Subtype.val
              (riemannianBallOf g j.val (20 * Δ * ρ j)))
            (zeroImageMeetingList F.zero Subtype.val
              (riemannianBallOf g j.val (20 * Δ * ρ j))))
          (P.boundarySupportList j.val (20 * Δ * ρ j))).ncard ≤ Dr.N) ∧
      ∀ j ∈ F.slim.centres,
        (augmentedSupportList (augmentedSupportList
            (slimAugmentedInteriorList F.toLocalChartFamilyWithEdgeFamilyOn Subtype.val
              (riemannianBallOf g j.val (950000 * Δ * ρ j)))
            (zeroImageMeetingList F.zero Subtype.val
              (riemannianBallOf g j.val (950000 * Δ * ρ j))))
          (P.boundarySupportList j.val (950000 * Δ * ρ j))).ncard ≤ Dr.N := by
  intro hc oM F hzball hsep
  have hN : supportCountBound + 1 ≤ Dr.N := supportCountBound_add_one ▸ hv.N_ge
  obtain ⟨h1, h2, h3⟩ := augmented_count W g P hεB hdisj ρ hρ hΛ hΔ hβ₁ hlip
    hcol hΛΔ hreq hLΛ hLmax he hT hbcp hn ĝ O hO4 hOeq hc oM F hzball hsep
  exact ⟨fun j hj => (h1 j hj).trans hN, fun j hj => (h2 j hj).trans hN,
    fun j hj => (h3 j hj).trans hN⟩

end DifferentialGeometry.Geometry.Collapse

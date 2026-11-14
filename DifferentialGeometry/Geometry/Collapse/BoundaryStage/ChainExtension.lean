module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Chain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : Slots P M F}

namespace Slots

theorem stageTagsAug_zero (h0 : Φ.stageTags 0 = Finset.univ) :
    Φ.stageTagsAug 0 = Finset.univ := by
  unfold stageTagsAug
  rw [h0]
  ext x
  rcases x with x | i <;> simp

theorem stageProj_zero (h0 : Φ.stageTags 0 = Finset.univ) :
    Φ.stageProj 0 =
      ContinuousLinearMap.id ℝ
        (BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F))
          (Fin P.cusp.count)) := by
  unfold stageProj
  rw [stageTagsAug_zero h0]
  exact blockRestrict_univ

end Slots

namespace Chain

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem stageMap_zero_eq_E (h0 : Φ.stageTags 0 = Finset.univ) (p : W.Carrier) :
    C.stageMap 0 p = C.E p := by
  change Φ.stageProj 0 (C.E p) = C.E p
  rw [Slots.stageProj_zero (M := M) (Bscale := Bscale) (F := F) (P := P) h0]
  rfl

def zeroMarker (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) : ℝ :=
  (C.E p (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd

def zeroCoord (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) : ℝ :=
  ((C.E p (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).fst : ℝ²) 0

def actualZeroDomain (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  (letI := inducedMetricSpace M.metric
   Subtype.val '' ball k.1 (35 / 100 * zeroRadius M Bscale F k)) ∪
  {p | 9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k p ∧
    C.zeroCoord k p ≤ 2 / 5 * C.zeroMarker k p}

def actualZeroFace (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  {p | 9 / 10 * zeroRadius M Bscale F k ≤ C.zeroMarker k p ∧
    C.zeroCoord k p = 2 / 5 * C.zeroMarker k p}

def zeroBall (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : Set W.Carrier :=
  riemannianBallOf g k.1.val (zeroRadius M Bscale F k)

def zeroDomainCuspCoreInteriorComplement : Set W.Carrier :=
  (interior ((⋃ k, C.actualZeroDomain k) ∪ C.cuspCores))ᶜ

end Chain

def zeroRatio
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F))
    (z : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) : ℝ :=
  ((z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).fst : ℝ²) 0 /
    (z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd - 2 / 5

theorem contDiffOn_zeroRatio
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    ContDiffOn ℝ ∞ (zeroRatio (P := P) M Bscale F k)
      {z | (z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd ≠ 0} := by
  have hu : ContDiff ℝ ∞ fun z : BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) =>
      ((z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).fst : ℝ²) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).contDiff.comp
      (blockVectorCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
        Fin P.cusp.count => ℝ²)
        (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).contDiff
  have hv : ContDiff ℝ ∞ fun z : BoundaryAmbient
      (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) =>
      (z (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).snd :=
    (blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²)
      (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k))).contDiff
  exact (hu.contDiffOn.div hv.contDiffOn fun z hz => hz).sub contDiffOn_const

namespace Chain

variable {D : AugmentedData P M Bscale F Φ} {Kj : ℕ} {Ξ Sg eg c cw : Fin 3 → ℝ}
  {bcut bder κ : ℝ} (C : Chain D Kj Ξ Sg eg c cw bcut bder κ)

theorem zeroRatio_comp (h0 : Φ.stageTags 0 = Finset.univ)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) :
    zeroRatio (P := P) M Bscale F k (C.stageMap 0 p) =
      C.zeroCoord k p / C.zeroMarker k p - 2 / 5 := by
  rw [C.stageMap_zero_eq_E h0]
  rfl

theorem blockMarker_comp (h0 : Φ.stageTags 0 = Finset.univ)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) (p : W.Carrier) :
    blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
        Fin P.cusp.count => ℝ²)
      (Sum.inl (zeroTag (M := M) (Bscale := Bscale) (F := F) k)) (C.stageMap 0 p) =
      C.zeroMarker k p := by
  rw [C.stageMap_zero_eq_E h0]
  rfl

end Chain

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

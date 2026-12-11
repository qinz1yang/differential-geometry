module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.FacesLabelsLayer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCutProperness
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimBaseSmooth
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryStageGeometryEmbedded
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeRankTwoSubmersion

public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc
  DifferentialGeometry.Topology.Handle.closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

section CircleCorners

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

namespace BoundaryStageChainWithBounds

variable (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)
  {dec : BoundaryDecompositionSourceBufferedFive C.toChain} {zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
  (P : BoundaryStageGeometryOfBufferedDecomposition zc)

include C in
theorem range_ιcircle : range P.ιcircle = dec.bases.base 0 :=
  Subset.antisymm P.circle_range (C.base_zero_subset_range P)

include C in
theorem frontier_circle_cbase
    (hS : IsCompact (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen))
    {c' : P.cut.circleBaseOpen}
    (hc : c' ∈ frontier (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen)) :
    c'.1 ∈ P.cut.C₁ ∧ P.ιcircle c'.1 ∈ C.toChain.stageMap 0 '' dec.slim.remainder ∧
      P.ιcircle c'.1 ∉ relInterior (dec.bases.base 0)
        (C.toChain.stageMap 0 '' dec.slim.remainder) := by
  have hcS : c' ∈ (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen) :=
    hS.isClosed.frontier_subset hc
  have hmem : P.ιcircle c'.1 ∈ C.toChain.stageMap 0 '' dec.slim.remainder := by
    rw [← P.cut_C₁]
    exact ⟨c'.1, hcS, rfl⟩
  refine ⟨hcS, hmem, fun hri => ?_⟩
  obtain ⟨y', hy', hy'v⟩ := hri
  have hrange : ∀ b : P.circle.Base, P.ιcircle b ∈ dec.bases.base 0 := fun b =>
    P.circle_range ⟨b, rfl⟩
  let e : P.circle.Base → dec.bases.base 0 := fun b => ⟨P.ιcircle b, hrange b⟩
  have he : Continuous e := P.circle_ident.emb.continuous.subtype_mk _
  have hopen : IsOpen (e ⁻¹' interior (Subtype.val ⁻¹' (C.toChain.stageMap 0 ''
      dec.slim.remainder) : Set (dec.bases.base 0))) := isOpen_interior.preimage he
  have hcmem : c'.1 ∈ e ⁻¹' interior (Subtype.val ⁻¹' (C.toChain.stageMap 0 ''
      dec.slim.remainder) : Set (dec.bases.base 0)) := by
    have : e c'.1 = y' := Subtype.ext hy'v.symm
    rw [mem_preimage, this]
    exact hy'
  have hsub : e ⁻¹' interior (Subtype.val ⁻¹' (C.toChain.stageMap 0 ''
      dec.slim.remainder) : Set (dec.bases.base 0)) ⊆ P.cut.C₁ := by
    intro b hb
    have h1 : e b ∈ (Subtype.val ⁻¹' (C.toChain.stageMap 0 '' dec.slim.remainder) :
        Set (dec.bases.base 0)) := interior_subset hb
    have h2 : P.ιcircle b ∈ P.ιcircle '' P.cut.C₁ := by
      rw [P.cut_C₁]
      exact h1
    obtain ⟨b', hb', hbb⟩ := h2
    rw [← P.circle_ident.emb.injective hbb]
    exact hb'
  have hnhds : (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen) ∈ 𝓝 c' := by
    refine Filter.mem_of_superset ((hopen.preimage continuous_subtype_val).mem_nhds hcmem) ?_
    intro b hb
    exact hsub hb
  exact hc.2 (mem_interior_iff_mem_nhds.2 hnhds)

include C in
theorem circle_corners_surj {ι : Type*} (L : Finset ι)
    (φ : ι → BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) → ℝ)
    {O : Set (BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))} (hO : IsOpen O)
    (hιc : ContMDiff (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιcircle)
    {c' : P.cut.circleBaseOpen} (hyO : P.ιcircle c'.1 ∈ O)
    (hφ : ∀ f ∈ L, ContDiffOn ℝ ∞ (φ f) O)
    (hsurj : ∀ p ∈ dec.bases.fibre 0 (P.ιcircle c'.1),
      Surjective fun v : TangentSpace W.model p =>
        fun f : L => mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v) :
    Surjective fun w : TangentSpace (𝓡 2) c' =>
      fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ)
        (fun b : P.cut.circleBaseOpen => φ f (P.ιcircle b.1)) c' w := by
  have hy : P.ιcircle c'.1 ∈ dec.bases.base 0 := P.circle_range ⟨c'.1, rfl⟩
  obtain ⟨p, hp, hpf⟩ : ∃ p ∈ dec.bases.source 0, C.toChain.stageMap 0 p = P.ιcircle c'.1 := by
    rw [← dec.bases.image_eq 0] at hy
    exact hy
  have hpar : p ∈ P.circle.parent := by
    rw [← SetLike.mem_coe, P.circle_ident.parent_eq]
    exact hp
  have hproj : P.circle.proj ⟨p, hpar⟩ = c'.1 := by
    refine P.circle_ident.emb.injective ?_
    rw [P.circle_ident.proj_eq ⟨p, hpar⟩]
    exact hpf
  let z₀ : P.circle.restrictParent P.cut.circleBaseOpen :=
    ⟨p, P.circle.mem_restrictParent_of hpar (by rw [hproj]; exact c'.2)⟩
  let Pj := P.stageGeometry.circle.restrictProj P.cut.circleBaseOpen
  have hPx : Pj z₀ = c' := Subtype.ext hproj
  have hPj : ContMDiff W.model (𝓡 2) ∞ Pj := P.stageGeometry.circle.restrictProj_smooth _
  have hιV : ContMDiff (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ (fun b : P.cut.circleBaseOpen => P.ιcircle b.1) :=
    hιc.comp (contMDiff_subtype_val (I := 𝓡 2) (U := P.cut.circleBaseOpen))
  intro t
  obtain ⟨v, hv⟩ := hsurj p ⟨hp, hpf⟩ t
  refine ⟨mfderiv W.model (𝓡 2) Pj z₀ v, ?_⟩
  funext f
  have hfq : ContMDiffAt W.model 𝓘(ℝ, ℝ) ∞ (fun q => φ f (C.toChain.stageMap 0 q)) p := by
    have h1 : ContDiffAt ℝ ∞ (φ f) (C.toChain.stageMap 0 p) := by
      rw [hpf]
      exact (hφ f f.2).contDiffAt (hO.mem_nhds hyO)
    exact h1.contMDiffAt.comp p ((C.contMDiff_stageMap 0) p)
  have hlhs : mvfderiv W.model ((fun b : P.cut.circleBaseOpen => φ f (P.ιcircle b.1)) ∘ Pj) z₀ =
      mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p :=
    mvfderiv_comp_subtype_val P.cut.circleSource
      (f := fun q => φ f (C.toChain.stageMap 0 q))
      (g := (fun b : P.cut.circleBaseOpen => φ f (P.ιcircle b.1)) ∘ Pj)
      (fun z => congrArg (φ f)
        (P.circle_ident.proj_eq (P.stageGeometry.circle.restrictIncl _ z))) z₀
      (hfq.mdifferentiableAt (by simp))
  have hGd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ)
      (fun b : P.cut.circleBaseOpen => φ f (P.ιcircle b.1)) c' := by
    have h1 : ContDiffAt ℝ ∞ (φ f) (P.ιcircle c'.1) := (hφ f f.2).contDiffAt (hO.mem_nhds hyO)
    exact (h1.contMDiffAt.comp c' (hιV c')).mdifferentiableAt (by simp)
  have hchain := mvfderiv_comp_apply_of_eq (x := z₀) hGd (hPj.mdifferentiableAt (by simp)) hPx v
  have hvf : mvfderiv W.model (fun q => φ f (C.toChain.stageMap 0 q)) p v = t f := congrFun hv f
  have h2 : mvfderiv (𝓡 2) (fun b : P.cut.circleBaseOpen => φ f (P.ιcircle b.1)) c'
      (mfderiv W.model (𝓡 2) Pj z₀ v) = t f :=
    hchain.symm.trans ((congrArg (fun L => L v) hlhs).trans hvf)
  exact h2

include C in
theorem circle_corners_base (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hS : IsCompact (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen))
    (hιc : ContMDiff (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) ∞
      P.ιcircle)
    {c' : P.cut.circleBaseOpen}
    (hc : c' ∈ frontier (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen)) :
    ∃ U : TopologicalSpace.Opens P.cut.circleBaseOpen, c' ∈ U ∧
      ∃ (L : Finset (CircleFaceLabel dec.slim))
        (φ : CircleFaceLabel dec.slim → P.cut.circleBaseOpen → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c' = 0 ∧
          {b | b ∈ U ∧ b.1 ∈ P.cut.C₁ ∧ φ f b = 0} =
            {b | b ∈ U ∧ b.1 ∈ P.cut.C₁ ∧
              {z | C.toChain.stageMap 0 z = P.ιcircle b.1} ⊆ circleFaceSet dec.slim f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c' =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c' w) ∧
        (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen) ∩ U =
          {b | b ∈ U ∧ ∀ f ∈ L, φ f b ≤ 0} := by
  obtain ⟨hcC, hmem, hnri⟩ := C.frontier_circle_cbase P hS hc
  obtain ⟨O, L, φ, hO, hyO, hc1, hc2, hface, hsurj, hsign⟩ := geom.circleCorners _ hmem hnri
  have hιV : ContMDiff (𝓡 2) 𝓘(ℝ, BoundaryAmbient S.IntTag
      (Fin S.boundaryCollar.cusp.count)) ∞ (fun b : P.cut.circleBaseOpen => P.ιcircle b.1) :=
    hιc.comp (contMDiff_subtype_val (I := 𝓡 2) (U := P.cut.circleBaseOpen))
  let U : TopologicalSpace.Opens P.cut.circleBaseOpen :=
    ⟨(fun b : P.cut.circleBaseOpen => P.ιcircle b.1) ⁻¹' O, hO.preimage hιV.continuous⟩
  have hZ : ∀ b : P.cut.circleBaseOpen, P.ιcircle b.1 ∈ C.toChain.stageMap 0 ''
      dec.slim.remainder ↔ b.1 ∈ P.cut.C₁ := by
    intro b
    rw [← P.cut_C₁]
    exact ⟨fun h => by
      obtain ⟨b', hb', hbb⟩ := h
      rw [← P.circle_ident.emb.injective hbb]
      exact hb', fun h => ⟨b.1, h, rfl⟩⟩
  have hfib : ∀ b : P.cut.circleBaseOpen, {z | C.toChain.stageMap 0 z = P.ιcircle b.1} =
      dec.bases.fibre 0 (P.ιcircle b.1) := by
    intro b
    ext z
    constructor
    · intro hz
      refine ⟨?_, hz⟩
      rw [dec.bases.circle_source_eq, mem_preimage, hz]
      exact P.circle_range ⟨b.1, rfl⟩
    · intro hz
      exact hz.2
  refine ⟨U, hyO, L, fun f b => φ f (P.ιcircle b.1), hc1, hc2, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hsm, hφ0, hzero⟩ := hface f hf
    refine ⟨(hsm.contMDiffOn).comp hιV.contMDiffOn (fun b hb => hb), hφ0, ?_⟩
    ext b
    have hb := Set.ext_iff.1 hzero (P.ιcircle b.1)
    simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [hfib b]
    constructor
    · rintro ⟨hbU, hbC, h0⟩
      exact ⟨hbU, hbC, ((hb.1 ⟨hbU, (hZ b).2 hbC, h0⟩).2.2)⟩
    · rintro ⟨hbU, hbC, h0⟩
      exact ⟨hbU, hbC, ((hb.2 ⟨hbU, (hZ b).2 hbC, h0⟩).2.2)⟩
  · exact C.circle_corners_surj P L φ hO hιc hyO
      (fun f hf => (hface f hf).1) hsurj
  · ext b
    have hb := Set.ext_iff.1 hsign (P.ιcircle b.1)
    have hbase : P.ιcircle b.1 ∈ dec.bases.base 0 := P.circle_range ⟨b.1, rfl⟩
    constructor
    · rintro ⟨hbC, hbU⟩
      have := hb.1 ⟨(hZ b).2 hbC, hbU⟩
      exact ⟨hbU, this.2⟩
    · rintro ⟨hbU, hfs⟩
      have := hb.2 ⟨⟨hbU, hbase⟩, hfs⟩
      exact ⟨(hZ b).1 this.1, hbU⟩

end BoundaryStageChainWithBounds

end CircleCorners

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse

namespace BoundaryCircle

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  {P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)}
  {M : BoundaryCompletion W g}
  {Bscale : BoundaryScale W g w Λ}
  {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM}
  {Φ : BoundaryStage.Slots P M F} {D : BoundaryStage.AugmentedData P M Bscale F Φ}
  {Γ Sg eg : Fin 3 → ℝ} {DP : BoundaryStage.AugmentedPlaneModel P M Bscale F Φ Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}

local notation "BI" => BoundaryStage.BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
local notation "BA" => BoundaryAmbient BI (Fin P.cusp.count)



theorem circle_corners_base
    (C : BoundaryStage.WithBounds P M Bscale F Φ DP Kj Ξ c cw bcut bder κ cadj)
    (hmap : Φ.stageMap = BoundaryStage.boundaryOriginalMap P M Bscale F)
    (hcore : ∀ st, ⋃ m ∈ {m : BoundaryStage.MarkerIdx (M := M) (Bscale := Bscale) (F := F) |
        BoundaryStage.markerStage (M := M) (Bscale := Bscale) (F := F) m = st},
      BoundaryStage.markerCore7 M Bscale F m ⊆ Φ.stageCore st)
    (htr : boundaryTransportBall M Bscale β Δ V b)
    (hztm : boundaryTransportZeroBallMetrics M F)
    {dec : BoundaryStage.BoundaryDecompositionSourceBufferedFive C.toChain}
    {zc : BoundaryStage.BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec}
    (G : BoundaryStage.BoundaryStageGeometryOfBufferedDecomposition zc)
    (geom : BoundaryStage.BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hS : IsCompact (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen))
    (hιc : ContMDiff (𝓡 2) 𝓘(ℝ, BA) ∞ G.ιcircle)
    {c' : G.cut.circleBaseOpen}
    (hc : c' ∈ frontier (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen)) :
    ∃ U : TopologicalSpace.Opens G.cut.circleBaseOpen, c' ∈ U ∧
      ∃ (L : Finset (BoundaryStage.CircleFaceLabel dec.slim))
        (φ : BoundaryStage.CircleFaceLabel dec.slim → G.cut.circleBaseOpen → ℝ),
        1 ≤ L.card ∧ L.card ≤ 2 ∧
        (∀ f ∈ L, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ) ∞ (φ f) U ∧ φ f c' = 0 ∧
          {b | b ∈ U ∧ b.1 ∈ G.cut.C₁ ∧ φ f b = 0} =
            {b | b ∈ U ∧ b.1 ∈ G.cut.C₁ ∧
              {z | C.toChain.stageMap 0 z = G.ιcircle b.1} ⊆ BoundaryStage.circleFaceSet dec.slim f}) ∧
        (Surjective fun w : TangentSpace (𝓡 2) c' =>
          fun f : L => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (φ f) c' w) ∧
        (Subtype.val ⁻¹' G.cut.C₁ : Set G.cut.circleBaseOpen) ∩ U =
          {b | b ∈ U ∧ ∀ f ∈ L, φ f b ≤ 0} := by
  obtain ⟨hcC, hmem, hnri⟩ := BoundaryStage.frontier_circle_cbase (C := C.toChain) G hS hc
  obtain ⟨O, L, φ, hO, hyO, hc1, hc2, hface, hsurj, hsign⟩ := geom.circleCorners _ hmem hnri
  have hιV : ContMDiff (𝓡 2) 𝓘(ℝ, BoundaryAmbient BI
      (Fin P.cusp.count)) ∞ (fun b : G.cut.circleBaseOpen => G.ιcircle b.1) :=
    hιc.comp (contMDiff_subtype_val (I := 𝓡 2) (U := G.cut.circleBaseOpen))
  let U : TopologicalSpace.Opens G.cut.circleBaseOpen :=
    ⟨(fun b : G.cut.circleBaseOpen => G.ιcircle b.1) ⁻¹' O, hO.preimage hιV.continuous⟩
  have hZ : ∀ b : G.cut.circleBaseOpen, G.ιcircle b.1 ∈ C.toChain.stageMap 0 ''
      dec.slim.remainder ↔ b.1 ∈ G.cut.C₁ := by
    intro b
    rw [← G.cut_C₁]
    exact ⟨fun h => by
      obtain ⟨b', hb', hbb⟩ := h
      rw [← G.circle_ident.emb.injective hbb]
      exact hb', fun h => ⟨b.1, h, rfl⟩⟩
  have hfib : ∀ b : G.cut.circleBaseOpen, {z | C.toChain.stageMap 0 z = G.ιcircle b.1} =
      dec.bases.fibre 0 (G.ιcircle b.1) := by
    intro b
    ext z
    constructor
    · intro hz
      refine ⟨?_, hz⟩
      rw [dec.bases.circle_source_eq, mem_preimage, hz]
      exact G.circle_range ⟨b.1, rfl⟩
    · intro hz
      exact hz.2
  refine ⟨U, hyO, L, fun f b => φ f (G.ιcircle b.1), hc1, hc2, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨hsm, hφ0, hzero⟩ := hface f hf
    refine ⟨(hsm.contMDiffOn).comp hιV.contMDiffOn (fun b hb => hb), hφ0, ?_⟩
    ext b
    have hb := Set.ext_iff.1 hzero (G.ιcircle b.1)
    simp only [Set.mem_ofPred_eq] at hb ⊢
    rw [hfib b]
    constructor
    · rintro ⟨hbU, hbC, h0⟩
      exact ⟨hbU, hbC, ((hb.1 ⟨hbU, (hZ b).2 hbC, h0⟩).2.2)⟩
    · rintro ⟨hbU, hbC, h0⟩
      exact ⟨hbU, hbC, ((hb.2 ⟨hbU, (hZ b).2 hbC, h0⟩).2.2)⟩
  · exact BoundaryStage.FacesLabelsLayer.BoundaryStageChainWithBounds.circle_corners_surj C hmap hcore htr hztm G L φ hO hιc hyO
      (fun f hf => (hface f hf).1) hsurj
  · ext b
    have hb := Set.ext_iff.1 hsign (G.ιcircle b.1)
    have hbase : G.ιcircle b.1 ∈ dec.bases.base 0 := G.circle_range ⟨b.1, rfl⟩
    constructor
    · rintro ⟨hbC, hbU⟩
      have := hb.1 ⟨(hZ b).2 hbC, hbU⟩
      exact ⟨hbU, this.2⟩
    · rintro ⟨hbU, hfs⟩
      have := hb.2 ⟨⟨hbU, hbase⟩, hfs⟩
      exact ⟨(hZ b).1 this.1, hbU⟩




end BoundaryCircle

end DifferentialGeometry.Geometry.Collapse

end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter Topology
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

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
theorem exists_stageGeometry_circleCorners (dec : BoundaryDecompositionSourceBufferedFive C.toChain)
    (geom : BoundaryGeometricExportsSourceBufferedFive C.toChain dec)
    (hint : dec.bases.edgeParent ⊆ (W.interior : Set W.Carrier))
    (zc : BoundaryZeroCuspExitOfBufferedDecomposition C.toChain dec) :
    ∃ P : BoundaryStageGeometryOfBufferedDecomposition zc,
      ∀ c' ∈ frontier (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen),
        ∃ U : TopologicalSpace.Opens P.cut.circleBaseOpen, c' ∈ U ∧
          ∃ (L : Finset (CircleFaceLabel dec.slim))
            (φ : CircleFaceLabel dec.slim → P.cut.circleBaseOpen → ℝ),
            1 ≤ L.card ∧ L.card ≤ 2 ∧ (Subtype.val ⁻¹' P.cut.C₁ : Set P.cut.circleBaseOpen) ∩ U =
              {b | b ∈ U ∧ ∀ f ∈ L, φ f b ≤ 0} := by
  obtain ⟨P, -, -, hιc⟩ := C.exists_stageGeometry_with_embeddings dec geom hint zc
  refine ⟨P, fun c' hc' => ?_⟩
  obtain ⟨U, hU, L, φ, h1, h2, -, -, h5⟩ := C.circle_corners_base P geom
    (C.circle_cbase_compact P geom) hιc.contMDiff hc'
  exact ⟨U, hU, L, φ, h1, h2, h5⟩

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse

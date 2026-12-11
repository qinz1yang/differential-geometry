module

public import DifferentialGeometry.Geometry.Collapse.BoundaryStage.Indices
public import DifferentialGeometry.Geometry.Collapse.Boundary.Charts
public import DifferentialGeometry.Geometry.Collapse.BoundaryZeroSublevelForget
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCuspRequest
public import DifferentialGeometry.Geometry.Collapse.Boundary.BoundaryDataGeometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedOriginalMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedWeakEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInteriorKernels
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySlimCutoffOn
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedSupportSlot
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageOneCutoff
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfCompactModel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedCoreOfSublevel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace DifferentialGeometry.Geometry.Collapse

abbrev BoundaryAmbient (ι κ : Type) : Type :=
  DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : ι ⊕ κ => ℝ²)

def boundaryStageDomain (Δ : ℝ) : Fin 3 → ℝ :=
  ![10, 20 * Δ, 950000 * Δ]

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Collapse.BoundaryStage

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Boundary.connectedSpace_pieceInterior_top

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


def scaleMarker
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN)) :
    BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inl (scaleTag (M := M) (Bscale := Bscale) (F := F)))

def heightCoord
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (z : BoundaryAmbient (BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (Fin P.cusp.count)) : ℝ :=
  (blockVectorCLM (V := fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F))) z) 0

def stageCentres
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Fin 3 → Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  ![F.circle.centres, F.edgeB.centres, F.slim.centres]

open Classical in
def circleEta
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ² :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hj : j ∈ F.circle.centres then
    (let c := F.circle.chart j hj
     letI := (inducedMetricSpace M.metric).rescale (Bscale.rho j)⁻¹
       (inv_pos.mpr (Bscale.rho_pos j))
     c.coord)
  else fun _ => 0

open Classical in
def edgeEta
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hj : j ∈ F.edgeB.centres then F.edgeB.coordOfMem j hj else fun _ => 0

open Classical in
def slimEta
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (j : W.pieceInterior ⊤) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hj : j ∈ F.slim.centres then (F.slim.centre j hj).coord else fun _ => 0

def edgeHeightRaw
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (x : W.pieceInterior ⊤) : ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  F.edgeB.smoothing x / Bscale.rho x

def markerTag
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    MarkerIdx (M := M) (Bscale := Bscale) (F := F) →
      BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr j) => .inr (.inr (.inl j))

def markerCentre
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    MarkerIdx (M := M) (Bscale := Bscale) (F := F) → W.pieceInterior ⊤
  | .inl j => j.1
  | .inr (.inl j) => j.1
  | .inr (.inr j) => j.1

def markerStage
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    MarkerIdx (M := M) (Bscale := Bscale) (F := F) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 2
  | .inr (.inr _) => 1

def markerCore7
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    MarkerIdx (M := M) (Bscale := Bscale) (F := F) → Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace M.metric
  fun m => match m with
  | .inl j => {p | dist p j.1 < 200 * Bscale.rho j.1 ∧ ‖circleEta M Bscale F j.1 p‖ ≤ 7}
  | .inr (.inl j) => {p | dist p j.1 < 1000000 * Δ * Bscale.rho j.1 ∧
      |slimEta M Bscale F j.1 p| ≤ 7 * (100000 * Δ)}
  | .inr (.inr j) => {p | dist p j.1 < 100 * Δ * Bscale.rho j.1 ∧
      |edgeEta M Bscale F j.1 p| ≤ 7 * Δ ∧ edgeHeightRaw M Bscale F p ≤ 7 * Δ}

def zeroTag
    {M : BoundaryCompletion W g}
    {Bscale : BoundaryScale W g w Λ}
    {F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM} :
    ZeroIdx (M := M) (Bscale := Bscale) (F := F) →
      BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) :=
  fun k => .inr (.inr (.inr (.inl k)))

def zeroRadius
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius

def intRadius
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) → W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  fun t => match t with
  | .inl j => fun _ => Bscale.rho j.1
  | .inr (.inl j) => fun _ => Bscale.rho j.1
  | .inr (.inr (.inl j)) => fun _ => Bscale.rho j.1
  | .inr (.inr (.inr (.inl i))) => fun _ =>
      (F.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius
  | .inr (.inr (.inr (.inr _))) => fun x => Bscale.rho x

def intCutoff
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) → W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  fun t => match t with
  | .inl j => F.circle.cutoff j.1
  | .inr (.inl j) => F.slim.cutoff j.1
  | .inr (.inr (.inl j)) => F.edgeB.cutoff j.1
  | .inr (.inr (.inr (.inl i))) => fun x => Calculus.annularCutoff Calculus.cutoffProfile
      ((F.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 1
  | .inr (.inr (.inr (.inr true))) => F.edgeBMarker

def intCoord
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) → W.pieceInterior ⊤ → ℝ² :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  fun t => match t with
  | .inl j => F.circle.coord j.1
  | .inr (.inl j) => fun x =>
      planeAxis ((F.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
  | .inr (.inr (.inl j)) => fun x => planeAxis (F.edgeB.coord j.1 x)
  | .inr (.inr (.inr (.inl i))) => fun x =>
      planeAxis ((F.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 0
  | .inr (.inr (.inr (.inr true))) => fun x => planeAxis (F.edgeBHeight x)

def interiorMapOn
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (x : W.pieceInterior ⊤) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) => ℝ²) :=
  DifferentialGeometry.Geometry.Metric.blockMap (intRadius M Bscale F) (intCutoff M Bscale F) (intCoord M Bscale F) x

def intSlotW
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (t : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F)) (y : W.Carrier) :
    WithLp 2 (ℝ² × ℝ) :=
  match t with
  | .inr (.inr (.inr (.inr false))) => WithLp.toLp 2 (0, Bscale.rho y)
  | t => Subtype.val.extend (fun x => interiorMapOn M Bscale F x t) 0 y

def interiorMapW
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (y : W.Carrier) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) => ℝ²) :=
  WithLp.toLp 2 fun t => intSlotW M Bscale F t y

def boundaryOriginalMap
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (y : W.Carrier) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BoundaryIntTag (M := M) (Bscale := Bscale) (F := F) ⊕
      Fin P.cusp.count => ℝ²) :=
  Collapse.boundaryOriginalMap P.toBoundaryCollar (interiorMapW M Bscale F) y

theorem interiorMapW_val
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (x : W.pieceInterior ⊤) :
    interiorMapW M Bscale F x.val = interiorMapOn M Bscale F x := by
  refine congrArg (WithLp.toLp 2) (funext fun t => ?_)
  rcases t with j | j | j | i | b
  · simp only [intSlotW]
    exact Subtype.val_injective.extend_apply _ _ x
  · simp only [intSlotW]
    exact Subtype.val_injective.extend_apply _ _ x
  · simp only [intSlotW]
    exact Subtype.val_injective.extend_apply _ _ x
  · simp only [intSlotW]
    exact Subtype.val_injective.extend_apply _ _ x
  · cases b
    · simp only [intSlotW]
      change WithLp.toLp 2 ((0 : ℝ²), Bscale.rho x.val) =
        WithLp.toLp 2 ((Bscale.rho x * 1) • (0 : ℝ²), Bscale.rho x * 1)
      rw [mul_one, smul_zero]
    · simp only [intSlotW]
      exact Subtype.val_injective.extend_apply _ _ x

theorem boundaryOriginalMap_interior_projection
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (y : W.Carrier) :
    augmentedInteriorProj (boundaryOriginalMap P M Bscale F y) = interiorMapW M Bscale F y :=
  rfl

theorem boundaryOriginalMap_boundary_block
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (y : W.Carrier) (bb : Fin P.cusp.count) :
    boundaryOriginalMap P M Bscale F y (Sum.inr bb) = planeBlockEmbed (P.block bb y) :=
  rfl

theorem boundaryOriginalMap_safe
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {y : W.Carrier} {bb : Fin P.cusp.count} (hy : y ∈ P.safeBand bb) :
    boundaryOriginalMap P M Bscale F y (Sum.inr bb) =
      WithLp.toLp 2 (planeAxis (P.height bb y), (1 : ℝ)) :=
  Collapse.boundaryOriginalMap_safe P.toBoundaryCollar (interiorMapW M Bscale F) hy

theorem boundaryOriginalMap_eq_interior_extension_off_collar_support
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {y : W.Carrier} (hy : y ∉ ⋃ bb, tsupport (P.block bb)) :
    boundaryOriginalMap P M Bscale F y = augmentedInteriorIncl (interiorMapW M Bscale F y) :=
  Collapse.boundaryOriginalMap_eq_interior_extension_off_collar_support _ _ hy

theorem scaleMarker_boundaryOriginalMap
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (p : W.Carrier) :
    scaleMarker M Bscale F P (boundaryOriginalMap P M Bscale F p) = Bscale.rho p := by
  simp [scaleMarker, blockMarkerCLM, boundaryOriginalMap, Collapse.boundaryOriginalMap,
    boundaryAugmentedMap, interiorMapW, BoundaryStage.intSlotW]

theorem boundaryOriginalMap_edgePrime_formula
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    boundaryOriginalMap P M Bscale F x.val
        (Sum.inl (edgeTag (M := M) (Bscale := Bscale) (F := F))) =
      WithLp.toLp 2 ((Bscale.rho x * F.edgeBMarker x) •
          planeAxis (F.edgeBHeight x),
        Bscale.rho x * F.edgeBMarker x) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  change interiorMapW M Bscale F x.val
      (edgeTag (M := M) (Bscale := Bscale) (F := F)) = _
  rw [interiorMapW_val]
  rfl

theorem edgeHeightRaw_apply
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (x : W.pieceInterior ⊤) :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    edgeHeightRaw M Bscale F x = F.edgeB.smoothing x / Bscale.rho x :=
  rfl

def BoundarySeparatedCollar
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM) :
    Prop :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  (∀ i j : Fin P.cusp.count, i ≠ j →
    Disjoint ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
      ((P.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
    Disjoint {x | P.level i x ≤ 90} {y | P.level j y ≤ 90} ∧
    ∀ x y, P.level i x ≤ 90 → P.level j y ≤ 90 →
      ENNReal.ofReal 1 ≤ riemannianEDistOf g x y) ∧
  (∀ z (hz : z ∈ F.zero.centres) (i : Fin P.cusp.count),
    Disjoint (riemannianBallOf g z.val (F.zero.zero z hz).radius)
      ((P.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})) ∧
  Disjoint (⋃ z, ⋃ hz : z ∈ F.zero.centres,
      riemannianBallOf g z.val (F.zero.zero z hz).radius)
    (⋃ i, tsupport (P.toBoundaryCollar.block i))

open Classical in
def circleRow
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {h : boundaryCircleHeightAlignment θ P.toBoundaryCollar M Bscale F}
    (j : W.pieceInterior ⊤) (i : Fin P.cusp.count) : ℝ² →L[ℝ] ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hc : j ∈ F.forgetZeroSublevelTypes.circle.centres ∧
      ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (10 * Bscale.rho j) then
    (EuclideanSpace.proj (0 : Fin 1)).comp (Classical.choose (h j hc.1 i hc.2))
  else 0

open Classical in
def edgeRow
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {h : boundaryEdgeHeightAlignment θ P.toBoundaryCollar M Bscale F}
    (j : W.pieceInterior ⊤) (i : Fin P.cusp.count) : ℝ →L[ℝ] ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hc : j ∈ F.forgetZeroSublevelTypes.edgeB.centres ∧
      ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (20 * Δ * Bscale.rho j) then
    Classical.choose (h j hc.1 i hc.2) • ContinuousLinearMap.id ℝ ℝ
  else 0

open Classical in
def slimRow
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    {h : boundarySlimHeightAlignment θ P.toBoundaryCollar M Bscale F}
    (j : W.pieceInterior ⊤) (i : Fin P.cusp.count) : ℝ →L[ℝ] ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  if hc : j ∈ F.forgetZeroSublevelTypes.slim.centres ∧
      ∃ x ∈ tsupport (P.toBoundaryCollar.block i),
        riemannianEDistOf g j.val x < ENNReal.ofReal (950000 * Δ * Bscale.rho j) then
    Classical.choose (h j hc.1 i hc.2) • ContinuousLinearMap.id ℝ ℝ
  else 0

def boundaryList
    (P : BoundaryCollarWithProductOrSeparation W g K A δn (cuspTolerance (β 1) βd εN))
    (Bscale : BoundaryScale W g w Λ) {Δ : ℝ}
    (st : Fin 3) (a : W.pieceInterior ⊤) : Set (Fin P.cusp.count) :=
  P.toBoundaryCollar.boundarySupportList a.val (DifferentialGeometry.Geometry.Collapse.boundaryStageDomain Δ st * Bscale.rho a)

def zeroRadial
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) : W.pieceInterior ⊤ → ℝ :=
  letI := inducedMetricSpace M.metric
  letI := M.complete
  letI := F.instMetricN
  letI := F.instChartedN
  letI := F.instMetricC
  (F.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial

theorem nonempty_selectedSmoothCore_zeroSublevel
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) {a : ℝ}
    (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    Nonempty (SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ | zeroRadial M Bscale F k q ≤ a}) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  rcases F.zero_sublevel_types k.1 ((Set.Finite.mem_toFinset _).mp k.2) a ha with
    h | h | h | h | h
  · exact nonempty_selectedSmoothCore_of_compactModelSublevel h
  · exact nonempty_selectedSmoothCore_of_pointSoulCoreSublevel h
  · exact nonempty_selectedSmoothCore_of_circleSoulCoreSublevel h
  · exact nonempty_selectedSmoothCore_of_projectiveSoulCoreSublevel h
  · exact nonempty_selectedSmoothCore_of_kleinSoulCoreSublevel h

theorem nonempty_selectedSmoothCore_zero
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    Nonempty (SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ |
      zeroRadial M Bscale F k q ≤ 2 / 5}) :=
  nonempty_selectedSmoothCore_zeroSublevel M Bscale F k (a := 2 / 5) ⟨by norm_num, by norm_num⟩

def zeroSelectedCores
    (M : BoundaryCompletion W g)
    (Bscale : BoundaryScale W g w Λ)
    (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz oM)
    (k : ZeroIdx (M := M) (Bscale := Bscale) (F := F)) :
    SelectedSmoothCore.{0, 0} {q : W.pieceInterior ⊤ |
      zeroRadial M Bscale F k q ≤ 2 / 5} :=
  (nonempty_selectedSmoothCore_zero M Bscale F k).some

end DifferentialGeometry.Geometry.Collapse.BoundaryStage

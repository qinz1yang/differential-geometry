module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalSlimValue
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Slot

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem contMDiff_blockSlot {R ζ : M → ℝ} {η : M → V} {U : Set M} (hU : IsOpen U)
    (hη : ContMDiffOn I 𝓘(ℝ, V) ∞ η U) (hζ : ContMDiff I 𝓘(ℝ) ∞ ζ)
    (hR : ContMDiff I 𝓘(ℝ) ∞ R) (hsupp : tsupport ζ ⊆ U) :
    ContMDiff I 𝓘(ℝ, WithLp 2 (V × ℝ)) ∞
      (fun p => WithLp.toLp 2 ((R p * ζ p) • η p, R p * ζ p)) := by
  have hmark : ContMDiff I 𝓘(ℝ) ∞ fun p => R p * ζ p := hR.smul hζ
  have hvec : ContMDiff I 𝓘(ℝ, V) ∞ fun p => (R p * ζ p) • η p := by
    intro p
    by_cases hp : p ∈ tsupport ζ
    · exact ContMDiffAt.smul (hmark p) ((hη).contMDiffAt (hU.mem_nhds (hsupp hp)))
    · have hev : (fun q => (R q * ζ q) • η q) =ᶠ[𝓝 p] fun _ => (0 : V) := by
        filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hp] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ V ℝ).symm :
    (V × ℝ) →L[ℝ] WithLp 2 (V × ℝ)).contMDiff.comp (hvec.prodMk_space hmark)

theorem tsupport_blockSlot_subset (R ζ : M → ℝ) (η : M → V) :
    tsupport (fun p => WithLp.toLp 2 ((R p * ζ p) • η p, R p * ζ p)) ⊆ tsupport ζ := by
  refine closure_mono fun p hp => ?_
  rw [mem_support] at hp ⊢
  intro h0
  apply hp
  rw [h0, mul_zero, zero_smul]
  rfl

end Slot

section Coordinates

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p}

omit [CompleteSpace X] [SigmaCompactSpace X] in
open Classical in
def CircleFamilyOn.coord {β : ℕ → ℝ} {U₁ U₂ : Set X}
    (C : CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β U₁ U₂) (j : X) : X → ℝ² :=
  if hj : j ∈ C.centres then
    (let c := C.chart j hj
     letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
     c.coord)
  else 0

omit [CompleteSpace X] [SigmaCompactSpace X] in
theorem CircleFamilyOn.contMDiffOn_coord {β : ℕ → ℝ} {U₁ U₂ : Set X}
    (C : CircleFamilyOn 𝓘(ℝ, E3) X ρ hρ β U₁ U₂) {j : X} (hj : j ∈ C.centres) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ (C.coord j) (ball j (200 * ρ j)) := by
  have hc := C.chart_center j hj
  have hrj := hρ j
  unfold Collapse.CircleFamilyOn.coord
  rw [dite_eq_left hj]
  let c := C.chart j hj
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  have hc' : c.center = j := hc
  change ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ c.coord (@ball X mX.toPseudoMetricSpace j (200 * ρ j))
  refine c.contMDiffOn_coord.mono fun x hx => ?_
  have hd := @inv_mul_dist_lt_of_mem_ball X mX ρ j x 200 hrj hx
  change (ρ j)⁻¹ * @dist X mX.toDist x c.center < 200
  rw [hc']
  exact hd

theorem SlimCentreOn.contMDiffOn_coord {β₁ Δ σs : ℝ} {K : ℕ} {j : X}
    (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ c.coord (ball j (10 ^ 6 * Δ * ρ j)) := by
  have hr := hρ j
  have hsub : ball j (10 ^ 6 * Δ * ρ j) ⊆
      {x | (ρ j)⁻¹ * dist x j ≤ 10 ^ 6 * Δ} := fun x hx =>
    (inv_mul_dist_lt_of_mem_ball hr hx).le
  unfold Collapse.SlimCentreOn.coord
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  exact P.contMDiffOn_coord.mono (hsub.trans P.closedBall_subset_domain)

end Coordinates

section Transport

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contMDiff_extend_zero_of_tsupport_subset_transportBall
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (ĝ : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)) {f : W.pieceInterior ⊤ → V}
    {j : W.pieceInterior ⊤} {r R R' : ℝ} (hr : 0 < r) (hrR : r < R) (hrR' : r ≤ R') :
    letI := inducedMetricSpace ĝ
    Subtype.val '' Metric.ball j R = riemannianBallOf g j.val R →
    (∀ y ∈ Metric.ball j R', ∀ z ∈ Metric.ball j R',
      riemannianEDistOf g y.val z.val = edist y z) →
    tsupport f ⊆ Metric.ball j r →
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, V) ∞ f →
    ContMDiff W.model 𝓘(ℝ, V) ∞ (Subtype.val.extend f 0) := by
  letI : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  intro hball hdist hsupp hf
  have hKc : IsClosed (riemannianClosedBallOf g j.val r) :=
    Geometry.Metric.isClosed_riemannianClosedBallOf g j.val r
  have hKsub : riemannianClosedBallOf g j.val r ⊆ (W.pieceInterior ⊤ : Set W.Carrier) := by
    intro y hy
    have hy' : y ∈ riemannianBallOf g j.val R :=
      lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hrR)
    have hyball : y ∈ Subtype.val '' Metric.ball j R := hball.symm ▸ hy'
    obtain ⟨x, -, rfl⟩ := hyball
    exact x.2
  have hsupp' : tsupport f ⊆ Subtype.val ⁻¹' riemannianClosedBallOf g j.val r := by
    intro x hx
    have hxr : dist x j < r := hsupp hx
    have hx' : x ∈ Metric.ball j R' := lt_of_lt_of_le hxr hrR'
    have hj' : j ∈ Metric.ball j R' := mem_ball_self (lt_of_lt_of_le hr hrR')
    change riemannianEDistOf g j.val x.val ≤ ENNReal.ofReal r
    calc
      riemannianEDistOf g j.val x.val = edist j x := hdist j hj' x hx'
      _ = ENNReal.ofReal (dist j x) := edist_dist j x
      _ = ENNReal.ofReal (dist x j) := congrArg ENNReal.ofReal (dist_comm j x)
      _ ≤ ENNReal.ofReal r := ENNReal.ofReal_le_ofReal hxr.le
  exact Manifold.contMDiff_extend_zero_pieceInterior W hKc.isCompact
    (W.pieceInterior ⊤).isOpen hKsub subset_rfl hsupp' hf.contMDiffOn

end Transport

end DifferentialGeometry.Geometry.Collapse

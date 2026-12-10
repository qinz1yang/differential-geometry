module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCloud.AffineHeightDual
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollar
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightSupport
public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarSplittingContract
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingRankLocality
public import DifferentialGeometry.Geometry.Metric.Scaling.Rescale
public import DifferentialGeometry.Geometry.Metric.Approximation.EdgePoint
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRegionalBinding
public import DifferentialGeometry.Geometry.Metric.LocalIsometry
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundarySupportTransport
public import DifferentialGeometry.Geometry.Comparison.Volume.BoundaryOpenGeodesic
public import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.ScaledMinimizingDirections
public import DifferentialGeometry.Geometry.Geodesic.Rescaling
public import DifferentialGeometry.Geometry.Geodesic.Naturality.MetricLocality
import all DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

public section

set_option autoImplicit false

open DifferentialGeometry.Analysis (mvfderiv_comp_val)

noncomputable section

open Set Function Metric Manifold Bundle Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Geodesic.Equation DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable (W : CompactCarrier.{0}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem pieceInteriorMetric_eq_pullback :
    Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (g.restrictOpen (W.pieceInterior ⊤))
      (Manifold.interiorAtlasDiffeomorph W.model ∞ (M := W.pieceInterior ⊤)).symm := by
  let U := W.pieceInterior ⊤
  let Φ := Manifold.interiorAtlasDiffeomorph W.model ∞ (M := U)
  ext x v w
  have hΦ := (Φ.symm.contMDiff.contMDiffAt (x := x)).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt W.model W.model (Subtype.val : U → W.Carrier) (Φ.symm x) :=
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := W.model) U (Φ.symm x)).mdifferentiableAt
  have hcomp := mfderiv_comp x hval hΦ
  have hfun : (Subtype.val : U → W.Carrier) ∘ (Φ.symm : U → U) = Subtype.val := by
    funext z
    rfl
  rw [hfun] at hcomp
  rw [DifferentialGeometry.mfderiv_subtype_val (I := W.model) U (Φ.symm x)] at hcomp
  have hcompV := congrArg (fun B : TangentSpace (𝓡 3) x →L[ℝ]
    TangentSpace W.model (x : W.Carrier) => B v) hcomp
  have hcompW := congrArg (fun B : TangentSpace (𝓡 3) x →L[ℝ]
    TangentSpace W.model (x : W.Carrier) => B w) hcomp
  change mfderiv (𝓡 3) W.model (Subtype.val : U → W.Carrier) x v =
    mfderiv (𝓡 3) W.model Φ.symm x v at hcompV
  change mfderiv (𝓡 3) W.model (Subtype.val : U → W.Carrier) x w =
    mfderiv (𝓡 3) W.model Φ.symm x w at hcompW
  have hpull := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (g.restrictOpen U) Φ.symm x v w
  rw [SmoothRiemannianMetric.restrictOpen_inner] at hpull
  rw [Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric_inner W g ⊤ x v w, hpull]
  change g.inner (x : W.Carrier) (mfderiv (𝓡 3) W.model Subtype.val x v)
    (mfderiv (𝓡 3) W.model Subtype.val x w) = g.inner (x : W.Carrier)
      (mfderiv (𝓡 3) W.model Φ.symm x v) (mfderiv (𝓡 3) W.model Φ.symm x w)
  rw [hcompV, hcompW]

theorem hasGeodesicEquationAt_val (γ : ℝ → W.pieceInterior ⊤) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t)
    (hgeo : HasGeodesicEquationAt (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) γ t) :
    HasGeodesicEquationAt g (fun s => (γ s).val) t := by
  let U := W.pieceInterior ⊤
  let Φ := Manifold.interiorAtlasDiffeomorph W.model ∞ (M := U)
  rw [pieceInteriorMetric_eq_pullback] at hgeo
  have hmapped := Geodesic.Naturality.geoEq_mapCrossAt (g.restrictOpen U) Φ.symm γ t hγ hgeo
  change HasGeodesicEquationAt (g.restrictOpen U) γ t at hmapped
  exact (Comparison.Volume.boundaryOpen_geodesicEquation_iff (g := g) (U := U)
    (γ := γ) (t := t) (W.model.isInteriorPoint_iff_isInteriorPoint_val.mp
      BoundarylessManifold.isInteriorPoint)).mp hmapped

variable (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

theorem hasGeodesicEquationAt_val_of_completion
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (γ : ℝ → W.pieceInterior ⊤) (t : ℝ) (hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ t)
    (hgeo : HasGeodesicEquationAt ĝ γ t)
    (hD : ENNReal.ofReal 4 < distanceToBoundary W g (γ t)) :
    HasGeodesicEquationAt g (fun s => (γ s).val) t := by
  have hO : IsOpen {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 < distanceToBoundary W g x} :=
    (isOpen_lt_distanceToBoundary W g 4).preimage continuous_subtype_val
  have hev : ∀ᶠ x in 𝓝 (γ t), ∀ v w : TangentSpace (𝓡 3) x,
      ĝ.inner x v w = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x v w := by
    filter_upwards [hO.mem_nhds hD] with x hx v w
    rw [heq x (le_of_lt hx)]
  exact hasGeodesicEquationAt_val W g γ t hγ
    ((Geodesic.Naturality.hasGeodesicEquationAt_iff_of_metric_eventuallyEq ĝ (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤) hev).mp hgeo)

omit g in
theorem mdifferentiableAt_val (x : W.pieceInterior ⊤) :
    MDifferentiableAt (𝓡 3) W.model (Subtype.val : W.pieceInterior ⊤ → W.Carrier) x :=
  ((Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff x).mdifferentiableAt (by simp)

omit g in
theorem mvfderiv_comp_val {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : W.Carrier → F) (x : W.pieceInterior ⊤) (hf : MDifferentiableAt W.model 𝓘(ℝ, F) f x)
    (u : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => f y) x u =
      mvfderiv W.model f x (mfderiv (𝓡 3) W.model Subtype.val x u) := by
  exact DifferentialGeometry.Analysis.mvfderiv_comp_val f Subtype.val x hf
    (mdifferentiableAt_val W x) u

theorem inner_mfderiv_val
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (x : W.pieceInterior ⊤) (hx : ENNReal.ofReal 4 ≤ distanceToBoundary W g x)
    (u w : TangentSpace (𝓡 3) x) :
    g.inner x (mfderiv (𝓡 3) W.model Subtype.val x u) (mfderiv (𝓡 3) W.model Subtype.val x w) =
      ĝ.inner x u w := by
  rw [heq x hx, Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric_inner W g ⊤ x u w]

variable {K : ℕ} {A : ℝ → ℝ} {w₀ ε : ℝ}

theorem abs_mvfderiv_height_completion_le (P : BoundaryCollar W g K A w₀ ε)
    (hK : 1 ≤ K) (hε : ε ≤ 1 / 1000)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (i : Fin P.cusp.count) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (h2 : 2 ≤ p.2.val 0)
    (h98 : p.2.val 0 ≤ 98) (x : W.pieceInterior ⊤) (hx : x.val = (P.cusp.collar i).toFun p)
    (hD : ENNReal.ofReal 4 ≤ distanceToBoundary W g x) (u : TangentSpace (𝓡 3) x) :
    |mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => P.height i y) x u| ≤
      (1 + 2 * (ε + w₀)) * Real.sqrt (ĝ.inner x u u) := by
  have h := (P.cusp_norm_hessian hK hε i hp h2 h98).2.1
  rw [← hx] at h
  have hη : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height i) x :=
    ((P.contMDiff_height i) _).mdifferentiableAt (by simp)
  rw [mvfderiv_comp_val W (P.height i) x hη u, ← inner_mfderiv_val W g ĝ heq x hD]
  exact h _

theorem abs_mvfderiv_affineHeight_completion_le (P : BoundaryCollar W g K A w₀ ε)
    (hK : 1 ≤ K) (hε : ε ≤ 1 / 1000)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (i : Fin P.cusp.count) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (h2 : 2 ≤ p.2.val 0)
    (h98 : p.2.val 0 ≤ 98) (x : W.pieceInterior ⊤) (hx : x.val = (P.cusp.collar i).toFun p)
    (hD : ENNReal.ofReal 4 ≤ distanceToBoundary W g x) (a : ℝ) {R : ℝ} (hR : 0 < R)
    (u : TangentSpace (𝓡 3) x) :
    |mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => (P.height i y - a) / R) x u| ≤
      (1 + 2 * (ε + w₀)) *
        Real.sqrt ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) ĝ).inner x u u) := by
  have hη : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height i) x :=
    ((P.contMDiff_height i) _).mdifferentiableAt (by simp)
  have hηv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y : W.pieceInterior ⊤ => P.height i y) x :=
    hη.comp x (mdifferentiableAt_val W x)
  exact abs_mvfderiv_affineHeight_le ĝ hηv a hR
    (abs_mvfderiv_height_completion_le W g ĝ P hK hε heq i hp h2 h98 x hx hD) u

theorem cusp_taylor_completion (P : BoundaryCollar W g K A w₀ ε) (hK : 1 ≤ K)
    (hε : ε ≤ 1 / 1000)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (i : Fin P.cusp.count) {R a : ℝ} (hR : 0 < R) (c : ℝ → W.pieceInterior ⊤) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (hc : ∀ t ∈ Icc 0 ℓ, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c t)
    (hgeo : ∀ t ∈ Icc 0 ℓ, HasGeodesicEquationAt ĝ c t)
    (hD : ∀ t ∈ Icc 0 ℓ, ENNReal.ofReal 4 < distanceToBoundary W g (c t))
    (hspeed : ∀ t ∈ Icc 0 ℓ,
      ĝ.inner (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t 1) ≤ R ^ 2)
    (x : W.pieceInterior ⊤) (hx0 : c 0 = x) (v : TangentSpace (𝓡 3) x)
    (hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 1 = v)
    {p : CuspHalfSpace} (hp : (P.cusp.collar i).toFun p = x.val)
    (h2 : 2 + 2 * R * ℓ ≤ p.2.val 0) (h98 : p.2.val 0 + 2 * R * ℓ ≤ 98) :
    |mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => (P.height i y - a) / R) x v -
      ((P.height i (c ℓ) - a) / R - (P.height i x - a) / R) / ℓ| ≤ R * ℓ := by
  let cW : ℝ → W.Carrier := fun s => (c s).val
  let dc (t : ℝ) : TangentSpace (𝓡 3) (c t) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t 1
  let dcW (t : ℝ) : TangentSpace W.model (cW t) :=
    mfderiv 𝓘(ℝ, ℝ) W.model cW t ((NormedSpace.fromTangentSpace t).symm 1)
  let dval (t : ℝ) : TangentSpace (𝓡 3) (c t) →L[ℝ] TangentSpace W.model (cW t) :=
    mfderiv (𝓡 3) W.model Subtype.val (c t)
  let F (y : W.pieceInterior ⊤) (u : E3) : ℝ :=
    |mvfderiv (𝓡 3) (fun z : W.pieceInterior ⊤ => (P.height i z - a) / R) y u -
      ((P.height i (c ℓ) - a) / R - (P.height i y - a) / R) / ℓ|
  have hp0 : (P.cusp.collar i).toFun p = (c 0).val :=
    hp.trans (congrArg (fun y : W.pieceInterior ⊤ => y.val) hx0).symm
  have hIcc : ∀ t ∈ Icc (0 : ℝ) (0 + ℓ), t ∈ Icc 0 ℓ := fun t ht => by rwa [zero_add] at ht
  have hvalc : ContMDiff (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior ⊤ → W.Carrier) :=
    (Comparison.Volume.BishopGromovBoundaryBuffer.isLocalDiffeomorph_pieceInterior_val W ⊤).contMDiff
  have hc' : ∀ t ∈ Icc (0 : ℝ) (0 + ℓ), ContMDiffAt 𝓘(ℝ, ℝ) W.model 2 cW t := fun t ht =>
    ((hvalc (c t)).comp t (hc t (hIcc t ht))).of_le (by simp)
  have hgeo' : ∀ t ∈ Icc (0 : ℝ) (0 + ℓ), HasGeodesicEquationAt g cW t :=
    fun t ht => hasGeodesicEquationAt_val_of_completion W g ĝ heq c t (hc t (hIcc t ht))
      (hgeo t (hIcc t ht)) (hD t (hIcc t ht))
  have hvel : ∀ t ∈ Icc (0 : ℝ) ℓ, dcW t = dval t (dc t) := by
    intro t ht
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t := (hc t ht).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp t (mdifferentiableAt_val W (c t)) hcd
    change mfderiv 𝓘(ℝ, ℝ) W.model (Subtype.val ∘ c) t 1 = _
    exact congrArg (fun B : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ]
      TangentSpace W.model (cW t) => B 1) hcomp
  have hspeed' : ∀ t ∈ Icc (0 : ℝ) (0 + ℓ), g.inner (cW t) (dcW t) (dcW t) ≤ R ^ 2 := by
    intro t ht
    have ht' := hIcc t ht
    calc
      g.inner (cW t) (dcW t) (dcW t) =
          g.inner (cW t) (dval t (dc t)) (dval t (dc t)) :=
        congrArg (fun u : TangentSpace W.model (cW t) => g.inner (cW t) u u) (hvel t ht')
      _ = ĝ.inner (c t) (dc t) (dc t) :=
        inner_mfderiv_val W g ĝ heq (c t) (le_of_lt (hD t ht')) (dc t) (dc t)
      _ ≤ R ^ 2 := hspeed t ht'
  have htay := (P.cusp_taylor hK hε i (a := a) hR cW 0 ℓ hℓ hc'
    hgeo' hspeed' hp0 h2 h98).2
  have h0 : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  have hU : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y : W.pieceInterior ⊤ => (P.height i y - a) / R) (c 0) := by
    have hη : MDifferentiableAt W.model 𝓘(ℝ, ℝ) (P.height i) (c 0) :=
      ((P.contMDiff_height i) _).mdifferentiableAt (by simp)
    have hηv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ)
        (fun y : W.pieceInterior ⊤ => P.height i y) (c 0) :=
      hη.comp (c 0) (mdifferentiableAt_val W (c 0))
    have hφ : DifferentiableAt ℝ (fun t : ℝ => (t - a) / R) (P.height i (c 0)) :=
      (differentiableAt_id.sub_const a).div_const R
    exact DifferentiableAt.comp_mdifferentiableAt (f := fun y : W.pieceInterior ⊤ => P.height i y)
      hφ hηv
  have hderiv := DifferentialGeometry.Analysis.Calculus.deriv_comp_mfderiv_along
    (I := 𝓡 3) (fun y : W.pieceInterior ⊤ => (P.height i y - a) / R)
    c 0 hU ((hc 0 h0).mdifferentiableAt (by simp))
  rw [zero_add] at htay
  have hbound : F (c 0) (dc 0) ≤ R * ℓ :=
    (congrArg (fun z : ℝ =>
      |z - ((P.height i (c ℓ) - a) / R - (P.height i (c 0) - a) / R) / ℓ|) hderiv).symm.le.trans htay
  exact (congrArg₂ F hx0 hv).symm.le.trans hbound

theorem distanceToBoundary_gt_of_metric_eq_on_ge_four [ConnectedSpace W.Carrier]
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n C : ℝ} (hC : 0 ≤ C)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 32 * C ≤ n) :
    letI := inducedMetricSpace ĝ
    ∀ j : W.pieceInterior ⊤, ENNReal.ofReal 5 < distanceToBoundary W g j →
      4 * C * ρ j ≤ 1 → ∀ y : W.pieceInterior ⊤, dist y j < 4 * C * ρ j →
        ENNReal.ofReal 4 < distanceToBoundary W g y := by
  intro j hj hCρ y hy
  have himg := (subtype_image_ball_eq_riemannianBall_and_edist_eq W g ĝ heq ρ hρ hC hbcp hn j hj).1
  have hyb : y.val ∈ riemannianBallOf g j.val (4 * C * ρ j) := by
    rw [← himg]
    exact ⟨y, hy, rfl⟩
  have hr : 0 ≤ 4 * C * ρ j :=
    mul_nonneg (mul_nonneg (by norm_num) hC) (hρ j).le
  have hsum : 4 * C * ρ j + 4 ≤ 5 := by
    calc
      4 * C * ρ j + 4 ≤ 1 + 4 := add_le_add hCρ le_rfl
      _ = 5 := by norm_num
  have hp : ENNReal.ofReal (4 * C * ρ j + 4) ≤ distanceToBoundary W g j :=
    le_of_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hsum) hj)
  exact riemannianBallOf_subset_lt_distanceToBoundary W g hr (by norm_num) hp hyb

section Rescaled

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X]

theorem radialScaled_geodesic_facts (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
    (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)) {R : ℝ}
    (hR : 0 < R) (x : X) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hw : (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).inner x w w = 1)
    (Γ : ℝ → X)
    (hΓ : Γ = (let hMc : CompleteSpace X := ‹CompleteSpace X›
      letI := mX.rescale R⁻¹ (inv_pos.mpr hR)
      letI := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
      letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
        Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
      letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
        radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
      letI : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
      let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
        scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
      have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
      intrinsicGeodesic gR hnR x w)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) ∞ Γ ∧ (∀ t, HasGeodesicEquationAt g Γ t) ∧ Γ 0 = x ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) Γ 0 1 = w ∧
      (∀ t, g.inner (Γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) Γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) Γ t 1) = R ^ 2) ∧
      ∀ t, 0 ≤ t → dist x (Γ t) ≤ R * t := by
  have hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR := mX.rescale R⁻¹ (inv_pos.mpr hR)
  let _ := radialScaledBundle g R⁻¹ (inv_pos.mpr hR)
  let _ : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g).toContinuousRiemannianMetric)
  let _ : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric R⁻¹ (inv_pos.mpr hR)
  let _ : CompleteSpace X := (mX.rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
  let gR : SmoothRiemannianMetric 𝓘(ℝ, E3) X :=
    scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) g
  have hnR : IsMetricNorm (I := 𝓘(ℝ, E3)) (M := X) gR := isMetricNorm_of_riemannianBundle gR
  have hΓ' : Γ = intrinsicGeodesic gR hnR x w := hΓ
  rw [hΓ']
  have hRi : 0 < R⁻¹ := inv_pos.mpr hR
  refine ⟨intrinsicGeodesic_contMDiff gR hnR x w, fun t => ?_, intrinsicGeodesic_zero gR hnR x w,
    intrinsicGeodesic_mfderiv_zero gR hnR x w, fun t => ?_, fun t ht => ?_⟩
  · exact (DifferentialGeometry.Geometry.isGeodesic_scaleMetric_iff (R⁻¹ ^ 2) (pow_pos hRi 2)).mp
      (intrinsicGeodesic_isGeodesic gR hnR x w) t
  · have h := Exponential.intrinsicGeodesic_speedSq_eq gR hnR x w t
    change R⁻¹ ^ 2 * g.inner _ _ _ = R⁻¹ ^ 2 * g.inner x w w at h
    have hw' : R⁻¹ ^ 2 * g.inner x w w = 1 := hw
    rw [hw'] at h
    have hR2 : R ^ 2 * R⁻¹ ^ 2 = 1 := by
      rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hR.ne')]
    calc _ = R ^ 2 * (R⁻¹ ^ 2 * g.inner (intrinsicGeodesic gR hnR x w t)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (intrinsicGeodesic gR hnR x w) t 1)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E3) (intrinsicGeodesic gR hnR x w) t 1)) := by
            rw [← mul_assoc, hR2, one_mul]
      _ = R ^ 2 := by rw [h, mul_one]
  · have h := Exponential.intrinsicGeodesic_riemannianEDist_le gR hnR x w ht
    rw [intrinsicGeodesic_zero, ← IsRiemannianManifold.out, hw, Real.sqrt_one, one_mul,
      sub_zero, @edist_dist X mR.toPseudoMetricSpace] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff ht).mp h
    rw [MetricSpace.rescale_dist] at h'
    rw [inv_mul_le_iff₀ hR] at h'
    exact h'

end Rescaled

theorem taylor_test [ConnectedSpace W.Carrier] (P : BoundaryCollar W g K A w₀ ε)
    (hK : 1 ≤ K) (hε : ε ≤ 1 / 1000)
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Comparison.Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    (ρ : W.Carrier → ℝ) (hρ : ∀ p, 0 < ρ p) {n C : ℝ} (hC : 0 ≤ C)
    (hbcp : ∀ p, 0 < distanceToBoundary W g p →
      n * (distanceToBoundary W g p).toReal / ((distanceToBoundary W g p).toReal + 3) <
        (distanceToBoundary W g p).toReal / ρ p)
    (hn : 32 * C ≤ n) (i : Fin P.cusp.count) {R a : ℝ} (hR : 0 < R) :
    letI := inducedMetricSpace ĝ
    ∀ (_ : CompleteSpace (W.pieceInterior ⊤)) (j : W.pieceInterior ⊤),
      ENNReal.ofReal 5 < distanceToBoundary W g j → 4 * C * ρ j ≤ 1 →
      ∀ (x : W.pieceInterior ⊤) (w : TangentSpace (𝓡 3) x),
      (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) ĝ).inner x w w = 1 →
      ∀ (Γ : ℝ → W.pieceInterior ⊤), Γ = (let hMc : CompleteSpace (W.pieceInterior ⊤) := ‹_›
        letI := (inducedMetricSpace ĝ).rescale R⁻¹ (inv_pos.mpr hR)
        letI := radialScaledBundle ĝ R⁻¹ (inv_pos.mpr hR)
        letI : IsContinuousRiemannianBundle E3
            (fun x : W.pieceInterior ⊤ => TangentSpace (𝓡 3) x) :=
          Bundle.instIsContinuousRiemannianBundle ((scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) ĝ).toContinuousRiemannianMetric)
        letI : IsRiemannianManifold (𝓡 3) (W.pieceInterior ⊤) :=
          radialScaledManifold (m := inducedMetricSpace ĝ) ĝ (inducedMetricSpace_hmetric ĝ) R⁻¹
            (inv_pos.mpr hR)
        letI : CompleteSpace (W.pieceInterior ⊤) :=
          ((inducedMetricSpace ĝ).rescale_completeSpace_iff R⁻¹ (inv_pos.mpr hR)).mpr hMc
        let gR : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤) :=
          scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) ĝ
        have hnR : IsMetricNorm (I := 𝓡 3) (M := W.pieceInterior ⊤) gR :=
          isMetricNorm_of_riemannianBundle gR
        intrinsicGeodesic gR hnR x w) →
      ∀ ℓ : ℝ, 0 < ℓ → dist x j + R * ℓ < 4 * C * ρ j →
      ∀ p : CuspHalfSpace, (P.cusp.collar i).toFun p = x.val →
      2 + 2 * R * ℓ ≤ p.2.val 0 → p.2.val 0 + 2 * R * ℓ ≤ 98 →
      |mvfderiv (𝓡 3) (fun y : W.pieceInterior ⊤ => (P.height i y - a) / R) x w -
        ((P.height i (Γ ℓ) - a) / R - (P.height i x - a) / R) / ℓ| ≤ R * ℓ := by
  intro hc j hj hCρ x w hw Γ hΓ ℓ hℓ hdist p hp h2 h98
  let instM : MetricSpace (W.pieceInterior ⊤) := inducedMetricSpace ĝ
  obtain ⟨hsm, hgeo, h0, hvel, hsp, hd⟩ :=
    @radialScaled_geodesic_facts (W.pieceInterior ⊤) instM _ _ hc _ ĝ
      (inducedMetricSpace_hmetric ĝ) R hR x w hw Γ hΓ
  have hD : ∀ t ∈ Icc 0 ℓ, ENNReal.ofReal 4 < distanceToBoundary W g (Γ t) := by
    intro t ht
    refine distanceToBoundary_gt_of_metric_eq_on_ge_four W g ĝ heq ρ hρ hC hbcp hn j hj hCρ (Γ t) ?_
    calc
      dist (Γ t) j ≤ dist (Γ t) x + dist x j := dist_triangle (Γ t) x j
      _ ≤ R * t + dist x j := add_le_add ((dist_comm (Γ t) x).trans_le (hd t ht.1)) le_rfl
      _ ≤ R * ℓ + dist x j :=
        add_le_add (mul_le_mul_of_nonneg_left ht.2 hR.le) le_rfl
      _ = dist x j + R * ℓ := add_comm _ _
      _ < 4 * C * ρ j := hdist
  exact cusp_taylor_completion W g ĝ P hK hε heq i hR Γ ℓ hℓ (fun t _ => hsm t)
    (fun t _ => hgeo t) hD (fun t _ => le_of_eq (hsp t)) x h0 w hvel hp h2 h98

end DifferentialGeometry.Geometry.Collapse

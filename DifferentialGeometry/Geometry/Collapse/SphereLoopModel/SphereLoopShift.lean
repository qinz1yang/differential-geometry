module

public import DifferentialGeometry.Analysis.Asymptotics.PeriodicBounds
public import DifferentialGeometry.Analysis.Calculus.ContDiff.AffineDerivative
public import DifferentialGeometry.Geometry.Collapse.SphereLoopModel.SphereLoopCover
public import DifferentialGeometry.Geometry.Exponential.Flat.TorusType
public import DifferentialGeometry.Geometry.Metric.Product.Circle
import all DifferentialGeometry.Topology.Attachment.CappingComponents

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff
open scoped EuclideanSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
attribute [local instance] sphereCompact
  intrinsicMetric intrinsicUniform intrinsicEMetric intrinsicPseudoMetric intrinsicBundle
  cylinderRiemannian cylinderContinuous cylinderComplete

namespace DifferentialGeometry.Geometry.Collapse

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "IC" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
local notation "gS2" => roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)
local notation "gR1" => DifferentialGeometry.euclideanMetric (E := ℝ)

def circleCoverS (ℓ a : ℝ) : ℝ → AddCircle (1 : ℝ) :=
  fun t => (((t + a) / ℓ : ℝ) : AddCircle (1 : ℝ))

def loopCoverS (ℓ a : ℝ) : sphereCylinder → SphereLoop :=
  Prod.map id (circleCoverS ℓ a)

theorem circleCoverS_contMDiff (ℓ a : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (circleCoverS ℓ a) :=
  AddCircle.contMDiff_coe.comp (DifferentialGeometry.Analysis.contDiff_affine_div ℓ a).contMDiff

theorem loopCoverS_contMDiff (ℓ a : ℝ) : ContMDiff IC IC ∞ (loopCoverS ℓ a) :=
  contMDiff_id.prodMap (circleCoverS_contMDiff ℓ a)

theorem mfderiv_circleCoverS (ℓ a : ℝ) (t : ℝ) (v : TangentSpace 𝓘(ℝ, ℝ) t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t v =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ)
        (tangentReal ((t + a) / ℓ) (ℓ⁻¹ * realOfTangent v)) := by
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
    (fun s : ℝ => (((s + a) / ℓ : ℝ) : AddCircle (1 : ℝ))) t v = _
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ)))
      ((t + a) / ℓ) :=
    AddCircle.contMDiff_coe.mdifferentiableAt (by decide)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t :=
    (DifferentialGeometry.Analysis.contDiff_affine_div ℓ a).contMDiff.mdifferentiableAt (by decide)
  have hcomp : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => (((s + a) / ℓ : ℝ) : AddCircle (1 : ℝ))) t =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t) :=
    mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := fun s : ℝ => (s + a) / ℓ) (g := fun s : ℝ => (s : AddCircle (1 : ℝ))) t h1 h2
  have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t v =
      tangentReal ((t + a) / ℓ) (ℓ⁻¹ * realOfTangent v) := by
    rw [mfderiv_eq_fderiv]
    have : HasFDerivAt (fun s : ℝ => (s + a) / ℓ) (ℓ⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) t := by
      simpa only [div_eq_inv_mul, id] using ((hasFDerivAt_id t).add_const a).const_mul ℓ⁻¹
    rw [this.fderiv]
    rfl
  rw [hcomp]
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ))
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s + a) / ℓ) t v) = _
  exact congrArg
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) ((t + a) / ℓ)) hd

theorem mfderiv_loopCoverS (ℓ a : ℝ) (x : sphereCylinder) (v : TangentSpace IC x) :
    mfderiv IC IC (loopCoverS ℓ a) x v =
      (v.1, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) x.2 v.2) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (id : S2 → S2) x.1 := mdifferentiableAt_id
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) x.2 :=
    (circleCoverS_contMDiff ℓ a).mdifferentiableAt (by decide)
  have := mfderiv_prodMap (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (J := 𝓡 2) (J' := 𝓘(ℝ, ℝ))
    (p := x) h1 h2
  change mfderiv IC IC (Prod.map id (circleCoverS ℓ a)) x v = _
  rw [this]
  simp [mfderiv_id]
  rfl

theorem circleCoverS_inner (ℓ a : ℝ) (hℓ : 0 < ℓ) (t : ℝ)
    (u v : TangentSpace 𝓘(ℝ, ℝ) t) :
    (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner (circleCoverS ℓ a t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t v) =
        (gR1).inner t u v := by
  rw [mfderiv_circleCoverS, mfderiv_circleCoverS]
  change (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner
    ((((t + a) / ℓ : ℝ)) : AddCircle (1 : ℝ)) _ _ = _
  rw [scaleMetric_inner]
  have h := AddCircle.flatMetric_inner_mfderiv_coe ((t + a) / ℓ) (ℓ⁻¹ * realOfTangent u)
    (ℓ⁻¹ * realOfTangent v)
  rw [DifferentialGeometry.euclideanMetric_inner, h]
  change ℓ ^ 2 * (ℓ⁻¹ * realOfTangent u * (ℓ⁻¹ * realOfTangent v)) =
    inner ℝ (realOfTangent u) (realOfTangent v)
  rw [real_inner_comm, real_inner_eq_re_inner]
  simp
  field_simp

theorem loopCoverS_inner (ℓ a : ℝ) (hℓ : 0 < ℓ) (x : sphereCylinder)
    (v w : TangentSpace IC x) :
    (loopMetric ℓ hℓ).inner (loopCoverS ℓ a x)
      (mfderiv IC IC (loopCoverS ℓ a) x v)
      (mfderiv IC IC (loopCoverS ℓ a) x w) = slimSphereMetric.inner x v w := by
  have hp : ∀ (y : SphereLoop) (u b : TangentSpace IC y),
      (loopMetric ℓ hℓ).inner y u b =
        (gS2).inner y.1 u.1 b.1 +
          (scaleMetric (ℓ ^ 2) (pow_pos hℓ 2) AddCircle.flatMetric).inner y.2 u.2 b.2 :=
    fun y u b => SmoothRiemannianMetric.prod_inner _ _ y u b
  have hq : ∀ (u b : TangentSpace IC x), slimSphereMetric.inner x u b =
      (gS2).inner x.1 u.1 b.1 +
        (gR1).inner x.2 u.2 b.2 :=
    fun u b => SmoothRiemannianMetric.prod_inner _ _ x u b
  rw [hq, hp, mfderiv_loopCoverS, mfderiv_loopCoverS]
  congr 1
  exact circleCoverS_inner ℓ a hℓ x.2 v.2 w.2

theorem mfderiv_circleCoverS_injective (ℓ a : ℝ) (hℓ : 0 < ℓ) (t : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (circleCoverS ℓ a) t) := by
  intro u b hub
  rw [mfderiv_circleCoverS, mfderiv_circleCoverS] at hub
  have h3 := (AddCircle.bijective_mfderiv_coe ((t + a) / ℓ)).1 hub
  have h4 : ℓ⁻¹ * realOfTangent u = ℓ⁻¹ * realOfTangent b := h3
  have h5 : realOfTangent u = realOfTangent b :=
    mul_left_cancel₀ (inv_ne_zero hℓ.ne') h4
  exact h5

theorem loopCoverS_isLocalDiffeomorph (ℓ a : ℝ) (hℓ : 0 < ℓ) :
    IsLocalDiffeomorph IC IC ∞ (loopCoverS ℓ a) := by
  refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    (loopCoverS_contMDiff ℓ a) (fun x v w hvw => ?_) rfl
  rw [mfderiv_loopCoverS, mfderiv_loopCoverS] at hvw
  obtain ⟨h1, h2⟩ := Prod.mk.inj hvw
  exact Prod.ext h1 (mfderiv_circleCoverS_injective ℓ a hℓ x.2 h2)

theorem loopCoverS_isCoveringMap (ℓ a : ℝ) (hℓ : 0 < ℓ) :
    IsCoveringMap (loopCoverS ℓ a) ∧ Function.Surjective (loopCoverS ℓ a) :=
  isCoveringMap_of_isLocalIsometry slimSphereMetric (loopMetric ℓ hℓ)
    cylinderMetricComplete (loopCoverS_isLocalDiffeomorph ℓ a hℓ)
    (loopCoverS_inner ℓ a hℓ)

theorem loopCoverS_eq_iff {ℓ : ℝ} (a : ℝ) (hℓ : 0 < ℓ) {x y : sphereCylinder} :
    loopCoverS ℓ a x = loopCoverS ℓ a y ↔ x.1 = y.1 ∧ ∃ n : ℤ, y.2 = x.2 + n * ℓ := by
  change (x.1, circleCoverS ℓ a x.2) = (y.1, circleCoverS ℓ a y.2) ↔ _
  rw [Prod.mk.injEq]
  refine and_congr_right fun _ => ?_
  change (((x.2 + a) / ℓ : ℝ) : AddCircle (1 : ℝ)) = (((y.2 + a) / ℓ : ℝ) : AddCircle (1 : ℝ)) ↔ _
  rw [DifferentialGeometry.Geometry.FlatSurface.addCircle_coe_eq_coe_iff]
  refine exists_congr fun n => ?_
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    field_simp
    ring

theorem localPull_loopMetricS (ℓ a : ℝ) (hℓ : 0 < ℓ) :
    localPullMetric (loopMetric ℓ hℓ) (loopCoverS ℓ a)
      (loopCoverS_isLocalDiffeomorph ℓ a hℓ) = slimSphereMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner]
  exact loopCoverS_inner ℓ a hℓ x v w

theorem loopDist_le_cylS (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) ≤ dist x y := by
  have h := Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph slimSphereMetric
    (loopMetric ℓ hℓ) (loopCoverS ℓ a) (loopCoverS_isLocalDiffeomorph ℓ a hℓ)
    (c := 1) one_pos (fun x v => by rw [loopCoverS_inner, one_mul]) x y
  rw [Real.sqrt_one, _root_.ENNReal.ofReal_one, one_mul, cyl_edist] at h
  exact ENNReal.toReal_le_of_le_ofReal dist_nonneg h


theorem loopDist_eq_iInf (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
      ⨅ y' : {y' : sphereCylinder // loopCoverS ℓ a y' = loopCoverS ℓ a y},
        dist x y'.val := by
  have hbdd : BddBelow (Set.range fun y' :
      {y' : sphereCylinder // loopCoverS ℓ a y' = loopCoverS ℓ a y} =>
      dist x y'.val) :=
    ⟨0, by rintro _ ⟨y', rfl⟩; exact dist_nonneg⟩
  have hne : Nonempty {y' : sphereCylinder //
      loopCoverS ℓ a y' = loopCoverS ℓ a y} := ⟨⟨y, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine @le_ciInf ℝ {y' : sphereCylinder //
        loopCoverS ℓ a y' = loopCoverS ℓ a y} _ hne _ _ ?_
    intro y'
    simpa only [y'.property] using loopDist_le_cylS ℓ a hℓ x y'.val
  · have h := le_edistOf_of_coveringMap_localPullMetric slimSphereMetric (loopMetric ℓ hℓ)
      (loopCoverS_isLocalDiffeomorph ℓ a hℓ)
      (loopCoverS_isCoveringMap ℓ a hℓ).1 (localPull_loopMetricS ℓ a hℓ)
      (r := ENNReal.ofReal (⨅ y' : {y' : sphereCylinder //
        loopCoverS ℓ a y' = loopCoverS ℓ a y}, dist x y'.val))
      x (loopCoverS ℓ a y) (fun x' hx' => by
        rw [cyl_edist]
        exact ENNReal.ofReal_le_ofReal (ciInf_le hbdd ⟨x', hx'⟩))
    have hfin := riemannianEDistOf_ne_top (loopMetric ℓ hℓ)
      (loopCoverS ℓ a x) (loopCoverS ℓ a y)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h

theorem loopDist_eq_iInf_round (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
      ⨅ n : ℤ, Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2 - n * ℓ) ^ 2) := by
  have hdistX : ∀ x y : sphereCylinder, dist x y =
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2) := by
    intro x y
    rw [← Real.sqrt_sq (dist_nonneg (x := x) (y := y)), cyl_sq_dist]
    congr 1
    ring
  have hcover : ∀ x y : sphereCylinder, loopCoverS ℓ a x = loopCoverS ℓ a y ↔
      x.1 = y.1 ∧ ∃ n : ℤ, y.2 = x.2 + n * ℓ := fun x y => loopCoverS_eq_iff a hℓ
  have hdist : ∀ x y : sphereCylinder,
      loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
        ⨅ y' : {y' : sphereCylinder //
          loopCoverS ℓ a y' = loopCoverS ℓ a y}, dist x y'.val :=
    loopDist_eq_iInf ℓ a hℓ
  have h := dist_eq_iInf_of_covering_cylinder (l := ℓ) hℓ
    (dZ := sphereDist) (dY := loopDist ℓ hℓ)
    (fst := Prod.fst) (snd := Prod.snd) (mk := Prod.mk) (cover := loopCoverS ℓ a)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hdistX hcover hdist x y
  simpa only [Prod.fst, Prod.snd] using h

theorem loopDist_eq_cylS_of_round (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) =
      dist x (y.1, y.2 + round ((x.2 - y.2) / ℓ) * ℓ) := by
  rw [loopDist_eq_iInf_round ℓ a hℓ x y]
  have hbdd : BddBelow (Set.range fun n : ℤ =>
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2 - n * ℓ) ^ 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.sqrt_nonneg _⟩
  have h0 : (⨅ n : ℤ, Real.sqrt (sphereDist x.1 y.1 ^ 2 +
      (x.2 - y.2 - n * ℓ) ^ 2)) =
      Real.sqrt (sphereDist x.1 y.1 ^ 2 +
        (x.2 - y.2 - round ((x.2 - y.2) / ℓ) * ℓ) ^ 2) := by
    refine le_antisymm ?_ ?_
    · simpa using ciInf_le hbdd (round ((x.2 - y.2) / ℓ))
    · refine le_ciInf fun n => ?_
      refine Real.sqrt_le_sqrt ?_
      exact add_le_add (le_refl _) (AddCircle.sq_sub_round_le hℓ x.2 y.2 n)
  rw [h0]
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) dist_nonneg).mp
  rw [Real.sq_sqrt (by positivity), cyl_sq_dist]
  ring

theorem loopDist_eq_cylS_of_close (ℓ a : ℝ) (hℓ : 0 < ℓ) (x y : sphereCylinder)
    (hxy : |x.2 - y.2| ≤ ℓ / 2) :
    loopDist ℓ hℓ (loopCoverS ℓ a x) (loopCoverS ℓ a y) = dist x y := by
  rw [loopDist_eq_iInf_round ℓ a hℓ x y]
  have hmin : ∀ n : ℤ, (x.2 - y.2) ^ 2 ≤ (x.2 - y.2 - n * ℓ) ^ 2 :=
    fun n => DifferentialGeometry.Analysis.sq_le_sq_sub_int_mul ℓ (x.2 - y.2) hℓ hxy n
  have hbdd : BddBelow (Set.range fun n : ℤ =>
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2 - n * ℓ) ^ 2)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact Real.sqrt_nonneg _⟩
  have h0 : (⨅ n : ℤ, Real.sqrt (sphereDist x.1 y.1 ^ 2 +
      (x.2 - y.2 - n * ℓ) ^ 2)) =
      Real.sqrt (sphereDist x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2) := by
    refine le_antisymm ?_ ?_
    · simpa using ciInf_le hbdd 0
    refine le_ciInf fun n => ?_
    refine Real.sqrt_le_sqrt ?_
    exact add_le_add (le_refl _) (hmin n)
  rw [h0]
  rw [show sphereDist x.1 y.1 ^ 2 + (x.2 - y.2) ^ 2 = dist x y ^ 2 by
    rw [cyl_sq_dist]
    ring]
  exact Real.sqrt_sq dist_nonneg

end DifferentialGeometry.Geometry.Collapse

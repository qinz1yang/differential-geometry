module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.BufferedEdgeCutoff
public import DifferentialGeometry.Geometry.Collapse.FiniteBlockMap
public import DifferentialGeometry.Geometry.Collapse.LocalExport.LocalChartFamilyWithZero
public import DifferentialGeometry.Geometry.Fibration.EdgeSupportRows
public import DifferentialGeometry.Geometry.Fibration.SupportRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section Transition

def edgeTransition (y : ℝ) : ℝ := 1 - CutoffProfile.value (1 + y)

theorem edgeTransition_contDiff : ContDiff ℝ ∞ edgeTransition :=
  contDiff_const.sub (CutoffProfile.contDiff.comp (contDiff_const.add contDiff_id))

theorem edgeTransition_eq_zero {y : ℝ} (hy : y ≤ 0) : edgeTransition y = 0 := by
  rw [edgeTransition, CutoffProfile.one_of_le_one (by linarith), sub_self]

theorem edgeTransition_eq_one {y : ℝ} (hy : 1 ≤ y) : edgeTransition y = 1 := by
  rw [edgeTransition, CutoffProfile.zero_of_two_le (by linarith), sub_zero]

theorem edgeTransition_mem_Icc (y : ℝ) : edgeTransition y ∈ Icc (0 : ℝ) 1 := by
  have h := CutoffProfile.mem_Icc (1 + y)
  rw [edgeTransition]
  constructor <;> linarith [h.1, h.2]

theorem edgeTransition_monotone : Monotone edgeTransition := fun a b hab => by
  have := CutoffProfile.antitone_value (show 1 + a ≤ 1 + b by linarith)
  rw [edgeTransition, edgeTransition]
  linarith

theorem abs_deriv_edgeTransition_le (y : ℝ) :
    |deriv edgeTransition y| ≤ max 1 CutoffProfile.derivBound := by
  have hd : HasDerivAt edgeTransition (-(deriv CutoffProfile.value (1 + y) * 1)) y := by
    have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 y := (hasDerivAt_id y).const_add 1
    have h2 := ((CutoffProfile.contDiff.differentiable (by simp)) (1 + y)).hasDerivAt.comp y h1
    exact h2.const_sub 1
  rw [hd.deriv, abs_neg, mul_one]
  exact (CutoffProfile.abs_deriv_le_derivBound (1 + y)).trans (le_max_right _ _)

theorem descendingIntervalProfile_eq_one_sub_cfsRamp (a b x : ℝ) :
    descendingIntervalProfile a b x = 1 - cfsRamp edgeTransition a b x := by
  rw [descendingIntervalProfile, cfsRamp, edgeTransition, sub_sub_cancel]

theorem edgeHeightProfile_eq_one_sub_cfsRamp (x : ℝ) :
    edgeHeightProfile x = 1 - cfsRamp edgeTransition 8 9 x :=
  descendingIntervalProfile_eq_one_sub_cfsRamp 8 9 x

theorem edgeCoordinateProfile_eq_one_sub_cfsRamp_abs (s : ℝ) :
    edgeCoordinateProfile s = 1 - cfsRamp edgeTransition 8 9 |s| := by
  have h0 : ∀ t : ℝ, t ≤ 8 → cfsRamp edgeTransition 8 9 t = 0 := fun t ht =>
    cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ht
  have hdef : edgeCoordinateProfile s =
      (1 - cfsRamp edgeTransition 8 9 (-s)) * (1 - cfsRamp edgeTransition 8 9 s) := by
    rw [edgeCoordinateProfile, intervalPlateauProfile, descendingIntervalProfile_eq_one_sub_cfsRamp,
      descendingIntervalProfile_eq_one_sub_cfsRamp, neg_neg, neg_neg]
  rw [hdef]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs, h0 (-s) (by linarith), sub_zero, one_mul]
  · rw [abs_of_nonpos hs, h0 s (by linarith), sub_zero, mul_one]

end Transition

section EdgeSmooth

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type u} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}

theorem EdgeFamily.contMDiffOn_coord
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X} (hj : j ∈ F.centres) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.coord j) (ball j (100 * Δ * ρ j)) := by
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hsub : ∀ x ∈ ball j (100 * Δ * ρ j), (ρ j)⁻¹ * @dist X mX.toDist x j ≤ 100 * Δ := by
    intro x hx
    exact (inv_mul_dist_lt_of_mem_ball hrj hx).le
  unfold EdgeFamily.coord
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  refine C.contMDiffOn_coord.mono fun x hx => C.closedBall_subset_domain ?_
  rw [hc']
  exact hsub x hx

theorem EdgeFamily.cutoff_eq_formula
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X} (hj : j ∈ F.centres)
    {x : X} (hx : x ∈ ball j (100 * Δ * ρ j)) :
    F.cutoff j x = edgeCoordinateProfile (F.coord j x / Δ) *
      edgeHeightProfile (F.smoothing x / ρ x / Δ) := by
  have hd : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hrx := hρ x
  let Fs := F.smoothing
  have hq : Fs x / ρ j / (Δ * (ρ x / ρ j)) = Fs x / ρ x / Δ := by
    field_simp
  unfold EdgeFamily.coord
  rw [dite_eq_left hj]
  unfold EdgeFamily.cutoff
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  have hmem : x ∈ ball C.center (100 * Δ) := by
    rw [hc']
    exact hd
  change (Subtype.val : ball C.center (100 * Δ) → X).extend
      (fun y => edgeCoordinateProfile (C.coord y.val / Δ) *
        edgeHeightProfile (Fs y.val / ρ j / (Δ * (ρ y.val / ρ j)))) 0
      (⟨x, hmem⟩ : ball C.center (100 * Δ)).val =
    edgeCoordinateProfile (C.coord x / Δ) * edgeHeightProfile (Fs x / ρ x / Δ)
  rw [Subtype.val_injective.extend_apply]
  simp only [hq]

theorem EdgeFamily.contMDiffAt_height_of_collar
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X} (hj : j ∈ F.centres)
    {x : X} (hx : x ∈ ball j (100 * Δ * ρ j)) (hcoord : |F.coord j x| ≤ 10 * Δ)
    (h1 : Δ / 10 ≤ F.smoothing x / ρ x) (h2 : F.smoothing x / ρ x ≤ 10 * Δ) :
    ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => F.smoothing y / ρ y) x := by
  have hd : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hrx := hρ x
  let Fs := F.smoothing
  have hq : ∀ y, Fs y / ρ j / (ρ y / ρ j) = Fs y / ρ y := fun y => by
    have := hρ y
    field_simp
  unfold EdgeFamily.coord at hcoord
  rw [dite_eq_left hj] at hcoord
  let C := F.chart j hj
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  have hmem : x ∈ ball C.center (100 * Δ) := by
    rw [hc']
    exact hd
  have hcoord' : |C.coord x| ≤ 10 * Δ := hcoord
  have h1' : Δ / 10 ≤ Fs x / ρ j / (ρ x / ρ j) := by rw [hq]; exact h1
  have h2' : Fs x / ρ j / (ρ x / ρ j) ≤ 10 * Δ := by rw [hq]; exact h2
  obtain ⟨-, -, hJ, -⟩ := C.collar x hmem hcoord' h1' h2'
  have hpos : (0 : ℝ) < 300 * (ρ x / ρ j) := by positivity
  have hopen : IsOpen (ball x (300 * (ρ x / ρ j))) := isOpen_ball
  have hJx := hJ.contMDiffAt (hopen.mem_nhds (mem_ball_self hpos))
  have hproj := ContMDiffAt.comp x
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contMDiff.contMDiffAt)
    hJx
  refine hproj.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change Fs y / ρ y = Fs y / ρ j / (ρ y / ρ j)
  exact (hq y).symm

theorem EdgeFamily.contMDiff_cutoff_of_margin
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) (hΔ : 0 < Δ)
    (hρc : Continuous ρ) {j : X} (hm : tsupport (F.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.cutoff j) := by
  by_cases hj : j ∈ F.centres
  swap
  · have h0 : F.cutoff j = fun _ => 0 := by
      funext x
      unfold EdgeFamily.cutoff
      rw [dite_eq_right hj]
      rfl
    rw [h0]
    exact contMDiff_const
  intro x
  by_cases hx : x ∈ tsupport (F.cutoff j)
  swap
  · have h0 : F.cutoff j =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  have hxb := hm hx
  have hball : ball j (100 * Δ * ρ j) ∈ 𝓝 x := isOpen_ball.mem_nhds hxb
  have heq : F.cutoff j =ᶠ[𝓝 x] fun y => edgeCoordinateProfile (F.coord j y / Δ) *
      edgeHeightProfile (F.smoothing y / ρ y / Δ) := by
    filter_upwards [hball] with y hy
    exact F.cutoff_eq_formula hj hy
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hcoordAt : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.coord j) x :=
    (F.contMDiffOn_coord hj).contMDiffAt hball
  have hprof : ContDiff ℝ ∞ fun t : ℝ => edgeCoordinateProfile (t / Δ) :=
    edgeProfiles_contDiff.1.comp (contDiff_id.div_const Δ)
  have hhprof : ContDiff ℝ ∞ fun t : ℝ => edgeHeightProfile (t / Δ) :=
    edgeProfiles_contDiff.2.1.comp (contDiff_id.div_const Δ)
  have hA : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => edgeCoordinateProfile (F.coord j y / Δ)) x :=
    hprof.contMDiff.contMDiffAt.comp x hcoordAt
  have hsc : Continuous fun y => F.smoothing y / ρ y / Δ :=
    (F.lipschitz_smoothing.continuous.div hρc fun y => (hρ y).ne').div_const Δ
  by_cases h8 : F.smoothing x / ρ x / Δ < 8
  · have hB : (fun y => edgeHeightProfile (F.smoothing y / ρ y / Δ)) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hsc.continuousAt.eventually (gt_mem_nhds h8)] with y hy
      exact descendingIntervalProfile_one (by norm_num) hy.le
    exact hA.mul (contMDiffAt_const.congr_of_eventuallyEq hB)
  by_cases h9 : 9 < F.smoothing x / ρ x / Δ
  · have hB : (fun y => edgeHeightProfile (F.smoothing y / ρ y / Δ)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hsc.continuousAt.eventually (lt_mem_nhds h9)] with y hy
      exact descendingIntervalProfile_zero (by norm_num) hy.le
    exact hA.mul (contMDiffAt_const.congr_of_eventuallyEq hB)
  rw [not_lt] at h8 h9
  by_cases hcx : |F.coord j x| ≤ 9 * Δ
  · have hFx : F.smoothing x / ρ x = Δ * (F.smoothing x / ρ x / Δ) := by
      field_simp
    have hH := F.contMDiffAt_height_of_collar hj hxb (by linarith)
      (by rw [hFx]; nlinarith) (by rw [hFx]; nlinarith)
    exact hA.mul (hhprof.contMDiff.contMDiffAt.comp x hH)
  · rw [not_le] at hcx
    have hcc : ContinuousAt (F.coord j) x := hcoordAt.continuousAt
    have hA0 : (fun y => edgeCoordinateProfile (F.coord j y / Δ)) =ᶠ[𝓝 x] fun _ => 0 := by
      rcases lt_abs.mp hcx with hpos | hneg
      · filter_upwards [hcc.eventually (lt_mem_nhds hpos)] with y hy
        refine intervalPlateauProfile_zero_right (by norm_num) ?_
        rw [le_div_iff₀ hΔ]
        linarith
      · have hneg' : F.coord j x < -(9 * Δ) := by linarith
        filter_upwards [hcc.eventually (gt_mem_nhds hneg')] with y hy
        refine intervalPlateauProfile_zero_left (by norm_num) ?_
        rw [div_le_iff₀ hΔ]
        linarith
    have hprod0 : (fun y => edgeCoordinateProfile (F.coord j y / Δ) *
        edgeHeightProfile (F.smoothing y / ρ y / Δ)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hA0] with y hy
      rw [hy, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hprod0

end EdgeSmooth

section GlobalMap

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

def planeAxis : ℝ →L[ℝ] ℝ² :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

theorem planeAxis_apply (t : ℝ) : planeAxis t = t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  rfl

theorem norm_planeAxis (t : ℝ) : ‖planeAxis t‖ = |t| := by
  have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
    rw [PiLp.norm_single, norm_one]
  rw [planeAxis_apply, norm_smul, h1, mul_one, Real.norm_eq_abs]

def cgpEdgeH (u : ℝ) : ℝ :=
  cfsRamp edgeTransition (1 / 5) (3 / 10) u * (1 - cfsRamp edgeTransition 8 9 u)

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

abbrev GlobalBlockIndex (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) : Type :=
  L.circle.finite_centres.toFinset ⊕ L.slim.finite_centres.toFinset ⊕
    L.edge.finite_centres.toFinset ⊕ Z.finite_centres.toFinset ⊕ Bool

def cgpHeight (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (x : X) : ℝ :=
  L.edge.smoothing x / ρ x

def cgpEdgeSum (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (x : X) : ℝ :=
  ∑ j : L.edge.finite_centres.toFinset, L.edge.cutoff j x

def cgpEdgeMarker (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (x : X) : ℝ :=
  cgpEdgeH (cgpHeight L x / Δ) * cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum L x)

def cgpRadius (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) : GlobalBlockIndex L Z → X → ℝ
  | .inl j => fun _ => ρ j
  | .inr (.inl j) => fun _ => ρ j
  | .inr (.inr (.inl j)) => fun _ => ρ j
  | .inr (.inr (.inr (.inl i))) => fun _ =>
      (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius
  | .inr (.inr (.inr (.inr _))) => ρ

def cgpCutoff (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) : GlobalBlockIndex L Z → X → ℝ
  | .inl j => L.circle.cutoff j
  | .inr (.inl j) => L.slim.cutoff j
  | .inr (.inr (.inl j)) => L.edge.cutoff j
  | .inr (.inr (.inr (.inl i))) => fun x =>
      Calculus.annularCutoff Calculus.cutoffProfile ((Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 1
  | .inr (.inr (.inr (.inr true))) => cgpEdgeMarker L

def cgpCoord (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) : GlobalBlockIndex L Z → X → ℝ²
  | .inl j =>
      let c := L.circle.chart j.1 ((Set.Finite.mem_toFinset _).mp j.2)
      letI := mX.rescale (ρ j.1)⁻¹ (inv_pos.mpr (hρ j.1))
      c.coord
  | .inr (.inl j) => fun x =>
      planeAxis ((L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
  | .inr (.inr (.inl j)) => fun x => planeAxis (L.edge.coord j x)
  | .inr (.inr (.inr (.inl i))) => fun x =>
      planeAxis ((Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial x)
  | .inr (.inr (.inr (.inr false))) => fun _ => 0
  | .inr (.inr (.inr (.inr true))) => fun x => planeAxis (cgpHeight L x)

def cgpGlobalMap (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) :
    X → BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) :=
  blockMap (cgpRadius L Z) (cgpCutoff L Z) (cgpCoord L Z)

section Domains

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

def cgpEdgeDomain : Set X :=
  {x | ∃ j ∈ L.edge.centres, x ∈ ball j (100 * Δ * ρ j) ∧ |L.edge.coord j x| < 10 * Δ ∧
    Δ / 10 < cgpHeight L x ∧ cgpHeight L x < 10 * Δ}

def cgpDomain : GlobalBlockIndex L Z → Set X
  | .inl j => ball j.1 (200 * ρ j.1)
  | .inr (.inl j) => ball j.1 (10 ^ 6 * Δ * ρ j.1)
  | .inr (.inr (.inl j)) => ball j.1 (100 * Δ * ρ j.1)
  | .inr (.inr (.inr (.inl i))) =>
      Classical.choose (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1
  | .inr (.inr (.inr (.inr false))) => univ
  | .inr (.inr (.inr (.inr true))) => cgpEdgeDomain L

theorem continuous_cgpHeight : Continuous (cgpHeight L) :=
  L.edge.lipschitz_smoothing.continuous.div L.contMDiff_scale.continuous fun x => (hρ x).ne'

theorem isOpen_cgpEdgeDomain : IsOpen (cgpEdgeDomain L) := by
  have h : cgpEdgeDomain L = ⋃ j ∈ L.edge.centres, (ball j (100 * Δ * ρ j) ∩
      L.edge.coord j ⁻¹' Ioo (-(10 * Δ)) (10 * Δ)) ∩
      cgpHeight L ⁻¹' Ioo (Δ / 10) (10 * Δ) := by
    ext x
    simp only [cgpEdgeDomain, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ioo,
      abs_lt, exists_prop]
    constructor
    · rintro ⟨j, hj, hx, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨j, hj, ⟨hx, h1, h2⟩, h3, h4⟩
    · rintro ⟨j, hj, ⟨hx, h1, h2⟩, h3, h4⟩
      exact ⟨j, hj, hx, ⟨h1, h2⟩, h3, h4⟩
  rw [h]
  refine isOpen_biUnion fun j hj => IsOpen.inter ?_ (isOpen_Ioo.preimage (continuous_cgpHeight L))
  exact (L.edge.contMDiffOn_coord hj).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_Ioo

end Domains

section Pieces

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

theorem continuous_cgpEdgeSum (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (cgpEdgeSum L) := by
  unfold cgpEdgeSum
  refine contMDiff_finsetSum fun j _ => ?_
  exact L.edge.contMDiff_cutoff_of_margin hΔ L.contMDiff_scale.continuous
    (hmargin j.1 ((Set.Finite.mem_toFinset _).mp j.2))

theorem exists_edge_cutoff_ne_zero_of_half_le {x : X} (hx : 1 / 2 ≤ cgpEdgeSum L x) :
    ∃ j ∈ L.edge.centres, L.edge.cutoff j x ≠ 0 := by
  have hne : cgpEdgeSum L x ≠ 0 := by linarith
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨j.1, (Set.Finite.mem_toFinset _).mp j.2, hj⟩

theorem cgpEdgeH_contDiff : ContDiff ℝ ∞ cgpEdgeH :=
  (contDiff_cfsRamp edgeTransition_contDiff _ _).mul
    (contDiff_const.sub (contDiff_cfsRamp edgeTransition_contDiff _ _))

theorem cgpEdgeH_eq_zero_of_le {u : ℝ} (hu : u ≤ 1 / 5) : cgpEdgeH u = 0 := by
  rw [cgpEdgeH, cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) hu,
    zero_mul]

theorem cgpEdgeH_eq_zero_of_ge {u : ℝ} (hu : 9 ≤ u) : cgpEdgeH u = 0 := by
  rw [cgpEdgeH, cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num) hu,
    sub_self, mul_zero]

theorem mem_cgpEdgeDomain_of (hΔ : 0 < Δ) {j x : X} (hjx : L.edge.cutoff j x ≠ 0)
    (h1 : Δ / 5 ≤ cgpHeight L x) (h2 : cgpHeight L x ≤ 9 * Δ) : x ∈ cgpEdgeDomain L := by
  obtain ⟨hj, hball, hcoord, -⟩ := L.edge.mem_of_cutoff_ne_zero hΔ hjx
  have hrj := hρ j
  refine ⟨j, hj, ?_, by linarith, by linarith, by linarith⟩
  have h := (inv_mul_lt_iff₀ hrj).mp hball
  rw [mem_ball]
  linarith

theorem contMDiff_cgpEdgeMarker (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (cgpEdgeMarker L) := by
  have hsum := continuous_cgpEdgeSum L hΔ hmargin
  have hht := continuous_cgpHeight L
  intro x
  by_cases hx : cgpEdgeSum L x < 1 / 2
  · have h0 : cgpEdgeMarker L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hsum.continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      rw [cgpEdgeMarker, cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy)
        (by norm_num) hy.le, mul_zero]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  rw [not_lt] at hx
  obtain ⟨j, -, hjx⟩ := exists_edge_cutoff_ne_zero_of_half_le L hx
  have hcont : Continuous fun y => cgpHeight L y / Δ := hht.div_const Δ
  by_cases hlow : cgpHeight L x / Δ < 1 / 5
  · have h0 : cgpEdgeMarker L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hlow)] with y hy
      rw [cgpEdgeMarker, cgpEdgeH_eq_zero_of_le hy.le, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  by_cases hhigh : 9 < cgpHeight L x / Δ
  · have h0 : cgpEdgeMarker L =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hhigh)] with y hy
      rw [cgpEdgeMarker, cgpEdgeH_eq_zero_of_ge hy.le, zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq h0
  rw [not_lt] at hlow hhigh
  have h1 : Δ / 5 ≤ cgpHeight L x := by
    rw [le_div_iff₀ hΔ] at hlow
    linarith
  have h2 : cgpHeight L x ≤ 9 * Δ := by
    rw [div_le_iff₀ hΔ] at hhigh
    linarith
  obtain ⟨k, hk, hxk, hck, hk1, hk2⟩ := mem_cgpEdgeDomain_of L hΔ hjx h1 h2
  have hH : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (cgpHeight L) x :=
    L.edge.contMDiffAt_height_of_collar hk hxk hck.le hk1.le hk2.le
  have hA : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => cgpEdgeH (cgpHeight L y / Δ)) x :=
    (cgpEdgeH_contDiff.comp (contDiff_id.div_const Δ)).contMDiff.contMDiffAt.comp x hH
  have hB : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum L y)) x :=
    (contDiff_cfsRamp edgeTransition_contDiff _ _).contMDiff.contMDiffAt.comp x (hsum x)
  exact hA.mul hB

theorem tsupport_cgpEdgeMarker_subset (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    tsupport (cgpEdgeMarker L) ⊆ cgpEdgeDomain L := by
  have hsum := (continuous_cgpEdgeSum L hΔ hmargin).continuous
  have hht := continuous_cgpHeight L
  let S : Set X := {x | Δ / 5 ≤ cgpHeight L x ∧ cgpHeight L x ≤ 9 * Δ ∧ 1 / 2 ≤ cgpEdgeSum L x}
  have hS : IsClosed S :=
    (isClosed_le continuous_const hht).inter ((isClosed_le hht continuous_const).inter
      (isClosed_le continuous_const hsum))
  have hsupp : Function.support (cgpEdgeMarker L) ⊆ S := by
    intro x hx
    have hx' : cgpEdgeMarker L x ≠ 0 := hx
    rw [cgpEdgeMarker] at hx'
    have hH : cgpEdgeH (cgpHeight L x / Δ) ≠ 0 := left_ne_zero_of_mul hx'
    have hR : cfsRamp edgeTransition (1 / 2) 1 (cgpEdgeSum L x) ≠ 0 :=
      right_ne_zero_of_mul hx'
    refine ⟨?_, ?_, ?_⟩
    · by_contra hlt
      apply hH
      refine cgpEdgeH_eq_zero_of_le ?_
      rw [div_le_iff₀ hΔ]
      linarith [not_le.mp hlt]
    · by_contra hlt
      apply hH
      refine cgpEdgeH_eq_zero_of_ge ?_
      rw [le_div_iff₀ hΔ]
      linarith [not_le.mp hlt]
    · by_contra hlt
      exact hR (cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num)
        (not_le.mp hlt).le)
  intro x hx
  obtain ⟨h1, h2, h3⟩ := closure_minimal hsupp hS hx
  obtain ⟨j, -, hjx⟩ := exists_edge_cutoff_ne_zero_of_half_le L h3
  exact mem_cgpEdgeDomain_of L hΔ hjx h1 h2

end Pieces

theorem contMDiff_cgpGlobalMap
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z) := by
  have hplane : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ²) ∞ planeAxis := planeAxis.contMDiff
  refine contMDiff_blockMap (U := cgpDomain L Z) (fun i => ?_) (fun i => ?_) (fun i => ?_)
    (fun i => ?_) (fun i => ?_)
  · rcases i with j | j | j | i | bb
    · exact isOpen_ball
    · exact isOpen_ball
    · exact isOpen_ball
    · exact (Classical.choose_spec
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1).1
    · cases bb
      · exact isOpen_univ
      · exact isOpen_cgpEdgeDomain L
  · rcases i with j | j | j | i | bb
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      have hc := L.circle.chart_center j.1 hj
      have hrj := hρ j.1
      let c := L.circle.chart j.1 hj
      let mR : MetricSpace X := mX.rescale (ρ j.1)⁻¹ (inv_pos.mpr (hρ j.1))
      have hc' : c.center = j.1 := hc
      change ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ∞ c.coord (@ball X mX.toPseudoMetricSpace j.1
        (200 * ρ j.1))
      refine c.contMDiffOn_coord.mono fun x hx => ?_
      have hd := @inv_mul_dist_lt_of_mem_ball X mX ρ j.1 x 200 hrj hx
      change (ρ j.1)⁻¹ * @dist X mX.toDist x c.center < 200
      rw [hc']
      exact hd
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      exact hplane.comp_contMDiffOn (L.slim.centre j.1 hj).contMDiffOn_coord
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      exact hplane.comp_contMDiffOn (L.edge.contMDiffOn_coord hj)
    · have hO := Classical.choose_spec
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1
      exact hplane.comp_contMDiffOn hO.2.2
    · cases bb
      · exact contMDiffOn_const
      · refine hplane.comp_contMDiffOn fun x hx => ?_
        obtain ⟨k, hk, hxk, hck, h1, h2⟩ := hx
        exact (L.edge.contMDiffAt_height_of_collar hk hxk hck.le h1.le h2.le).contMDiffWithinAt
  · rcases i with j | j | j | i | bb
    · exact L.circle.contMDiff_cutoff j.1 ((Set.Finite.mem_toFinset _).mp j.2)
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      change ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.slim.cutoff j.1)
      unfold SlimFamily.cutoff
      rw [dite_eq_left hj]
      exact (L.slim.centre j.1 hj).contMDiff_cutoff
    · exact L.edge.contMDiff_cutoff_of_margin hΔ L.contMDiff_scale.continuous
        (hmargin j.1 ((Set.Finite.mem_toFinset _).mp j.2))
    · have hspec :=
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.2.2.2.2.2.2.2.2.2.2
      exact hspec.choose_spec.2.2.1
    · cases bb
      · exact contMDiff_const
      · exact contMDiff_cgpEdgeMarker L hΔ hmargin
  · rcases i with j | j | j | i | bb
    · exact contMDiff_const
    · exact contMDiff_const
    · exact contMDiff_const
    · exact contMDiff_const
    · cases bb
      · exact L.contMDiff_scale
      · exact L.contMDiff_scale
  · rcases i with j | j | j | i | bb
    · exact L.circle.tsupport_subset_ball j.1 ((Set.Finite.mem_toFinset _).mp j.2)
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      obtain ⟨h1, h2, h3, -⟩ := slim_row L hΔ hj
      exact h1.trans (h2.trans h3)
    · exact hmargin j.1 ((Set.Finite.mem_toFinset _).mp j.2)
    · have hO := Classical.choose_spec
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.1
      have hspec :=
        (Z.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radial_spec.2.2.2.2.2.2.2.2.2.2.2
      have hts := hspec.choose_spec.2.2.2.2.2.1
      refine hts.trans (fun x hx => hO.2.1 ⟨?_, ?_⟩)
      · linarith [hx.1]
      · linarith [hx.2]
    · cases bb
      · exact subset_univ _
      · exact tsupport_cgpEdgeMarker_subset L hΔ hmargin

section Identities

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

abbrev cgpScaleTag : GlobalBlockIndex L Z := .inr (.inr (.inr (.inr false)))

abbrev cgpEdgeTag : GlobalBlockIndex L Z := .inr (.inr (.inr (.inr true)))

abbrev cgpEdgeBlockTag (j : L.edge.finite_centres.toFinset) : GlobalBlockIndex L Z := .inr (.inr (.inl j))

theorem cgpGlobalMap_scale (p : X) : (cgpGlobalMap L Z p (cgpScaleTag L Z)).snd = ρ p := by
  change ρ p * 1 = ρ p
  rw [mul_one]

theorem cgpGlobalMap_edgeMarker (p : X) :
    (cgpGlobalMap L Z p (cgpEdgeTag L Z)).snd = ρ p * cgpEdgeMarker L p :=
  rfl

theorem cgpGlobalMap_edgeCoord (p : X) :
    (cgpGlobalMap L Z p (cgpEdgeTag L Z)).fst =
      (ρ p * cgpEdgeMarker L p) • planeAxis (cgpHeight L p) :=
  rfl

theorem cgpGlobalMap_edgeBlock (j : L.edge.finite_centres.toFinset) (p : X) :
    (cgpGlobalMap L Z p (cgpEdgeBlockTag L Z j)).fst =
        (ρ j * L.edge.cutoff j p) • planeAxis (L.edge.coord j p) ∧
      (cgpGlobalMap L Z p (cgpEdgeBlockTag L Z j)).snd = ρ j * L.edge.cutoff j p :=
  ⟨rfl, rfl⟩

theorem cgpHeight_nonneg (p : X) : 0 ≤ cgpHeight L p :=
  div_nonneg (L.edge.smoothing_nonneg p) (hρ p).le

theorem cgpEdgeH_mem_Icc (u : ℝ) : cgpEdgeH u ∈ Icc (0 : ℝ) 1 := by
  have h1 := cfsRamp_mem_Icc edgeTransition_mem_Icc (1 / 5) (3 / 10) u
  have h2 := cfsRamp_mem_Icc edgeTransition_mem_Icc 8 9 u
  rw [cgpEdgeH]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem cgpEdgeH_eq_of_le {u : ℝ} (hu : 3 / 10 ≤ u) :
    cgpEdgeH u = 1 - cfsRamp edgeTransition 8 9 u := by
  rw [cgpEdgeH, cfsRamp_eq_one (fun y hy => edgeTransition_eq_one hy) (by norm_num) hu,
    one_mul]

theorem cgpEdgeCutoff_mem_Icc (hΔ : 0 < Δ) (j x : X) : L.edge.cutoff j x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : L.edge.cutoff j x = 0
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨hj, hball, -, -⟩ := L.edge.mem_of_cutoff_ne_zero hΔ h
  have hx : x ∈ ball j (100 * Δ * ρ j) := by
    have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
    rw [mem_ball]
    linarith
  rw [L.edge.cutoff_eq_formula hj hx]
  have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (L.edge.coord j x / Δ)
  have h2 := descendingIntervalProfile_mem_Icc 8 9 (L.edge.smoothing x / ρ x / Δ)
  change intervalPlateauProfile (-9) (-8) 8 9 (L.edge.coord j x / Δ) *
    descendingIntervalProfile 8 9 (L.edge.smoothing x / ρ x / Δ) ∈ Icc (0 : ℝ) 1
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem cgpEdgeMarker_mem_Icc (p : X) : cgpEdgeMarker L p ∈ Icc (0 : ℝ) 1 := by
  have h1 := cgpEdgeH_mem_Icc (cgpHeight L p / Δ)
  have h2 := cfsRamp_mem_Icc edgeTransition_mem_Icc (1 / 2) 1 (cgpEdgeSum L p)
  rw [cgpEdgeMarker]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem norm_cgpGlobalMap_edgeCoord (p : X) :
    ‖(cgpGlobalMap L Z p (cgpEdgeTag L Z)).fst‖ = ρ p * cgpHeight L p * cgpEdgeMarker L p := by
  rw [cgpGlobalMap_edgeCoord, norm_smul, norm_planeAxis, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (hρ p).le (cgpEdgeMarker_mem_Icc L p).1),
    abs_of_nonneg (cgpHeight_nonneg L p)]
  ring

theorem edge_identity {j : X} (hj : j ∈ L.edge.centres) {p : X}
    (hp : p ∈ ball j (100 * Δ * ρ j)) (hη : |L.edge.coord j p| < 8 * Δ) (hΔ : 0 < Δ) :
    L.edge.cutoff j p = 1 - cfsRamp edgeTransition 8 9 (cgpHeight L p / Δ) := by
  rw [L.edge.cutoff_eq_formula hj hp, edgeCoordinateProfile_eq_one_sub_cfsRamp_abs,
    edgeHeightProfile_eq_one_sub_cfsRamp]
  have h0 : cfsRamp edgeTransition 8 9 |L.edge.coord j p / Δ| = 0 := by
    refine cfsRamp_eq_zero (fun y hy => edgeTransition_eq_zero hy) (by norm_num) ?_
    rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
    linarith
  rw [h0, sub_zero, one_mul]
  rfl

theorem edgeCutoff_eq_zero_of_not_mem (hΔ : 0 < Δ) {j p : X}
    (hp : p ∉ ball j (100 * Δ * ρ j)) : L.edge.cutoff j p = 0 := by
  by_contra h
  obtain ⟨-, hball, -, -⟩ := L.edge.mem_of_cutoff_ne_zero hΔ h
  apply hp
  have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
  rw [mem_ball]
  linarith

end Identities

theorem globalBlockMap_smooth_and_block_identities (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z) ∧
      (∀ p, (cgpGlobalMap L Z p (cgpScaleTag L Z)).snd = ρ p) ∧
      (∀ p, ‖(cgpGlobalMap L Z p (cgpEdgeTag L Z)).fst‖ =
          ρ p * cgpHeight L p * cgpEdgeMarker L p ∧
        (cgpGlobalMap L Z p (cgpEdgeTag L Z)).snd = ρ p * cgpEdgeMarker L p) ∧
      (∀ p, 0 ≤ cgpHeight L p) ∧
      (∀ p, cgpEdgeMarker L p = cgpEdgeH (cgpHeight L p / Δ) *
        cfsRamp edgeTransition (1 / 2) 1
          (∑ j : L.edge.finite_centres.toFinset, L.edge.cutoff j p)) ∧
      (∀ u, cgpEdgeH u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, 3 / 10 ≤ u → cgpEdgeH u = 1 - cfsRamp edgeTransition 8 9 u) ∧
      (∀ (j : L.edge.finite_centres.toFinset) p,
        (cgpGlobalMap L Z p (cgpEdgeBlockTag L Z j)).fst =
            (ρ j * L.edge.cutoff j p) • planeAxis (L.edge.coord j p) ∧
          (cgpGlobalMap L Z p (cgpEdgeBlockTag L Z j)).snd = ρ j * L.edge.cutoff j p) ∧
      (∀ j p, L.edge.cutoff j p ∈ Icc (0 : ℝ) 1) ∧
      (∀ j p, p ∉ ball j (100 * Δ * ρ j) → L.edge.cutoff j p = 0) ∧
      (∀ j ∈ L.edge.centres, ∀ p ∈ ball j (100 * Δ * ρ j), |L.edge.coord j p| < 8 * Δ →
        L.edge.cutoff j p = 1 - cfsRamp edgeTransition 8 9 (cgpHeight L p / Δ)) :=
  ⟨contMDiff_cgpGlobalMap L Z hΔ he hmargin, cgpGlobalMap_scale L Z,
    fun p => ⟨norm_cgpGlobalMap_edgeCoord L Z p, cgpGlobalMap_edgeMarker L Z p⟩,
    cgpHeight_nonneg L, fun _ => rfl, cgpEdgeH_mem_Icc, fun _ hu => cgpEdgeH_eq_of_le hu,
    cgpGlobalMap_edgeBlock L Z, fun j p => cgpEdgeCutoff_mem_Icc L hΔ j p,
    fun _ _ hp => edgeCutoff_eq_zero_of_not_mem L hΔ hp,
    fun _ hj _ hp hη => edge_identity L hj hp hη hΔ⟩

end GlobalMap

section Wrapper

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc δ εr e T V : ℝ}

local instance instMetricN_C14KA
    (W : LocalChartFamilyWithZero X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc δ εr e T V)
    (a : X) : MetricSpace (W.N a) :=
  W.instMetricN a

local instance instChartedN_C14KA
    (W : LocalChartFamilyWithZero X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc δ εr e T V)
    (a : X) : ChartedSpace E3 (W.N a) :=
  W.instChartedN a

local instance instMetricC_C14KA
    (W : LocalChartFamilyWithZero X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc δ εr e T V)
    (a : X) : MetricSpace (W.C a) :=
  W.instMetricC a

abbrev cgpGlobalMap'
    (W : LocalChartFamilyWithZero X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc δ εr e T V) :
    X → BlockSpace (fun _ : GlobalBlockIndex W.toLocalChartFamily W.zero => ℝ²) :=
  cgpGlobalMap W.toLocalChartFamily W.zero

theorem contMDiff_cgpGlobalMap'
    (W : LocalChartFamilyWithZero X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc δ εr e T V)
    (hΔ : 0 < Δ) (he : e ≤ 1 / 8)
    (hmargin : ∀ j ∈ W.edge.centres, tsupport (W.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex W.toLocalChartFamily W.zero => ℝ²)) ∞
      (cgpGlobalMap' W) :=
  contMDiff_cgpGlobalMap W.toLocalChartFamily W.zero hΔ he hmargin

end Wrapper

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAffineHeightEdge
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryLocalChartFamilyWithEdgeFamily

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

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

section EdgeOn

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {β : ℕ → ℝ} {Δ σc μ b s b' s' ε γc βc : ℝ}
  {U₁ U₂ : Set X}

namespace EdgeFamilyOn

open Classical in
def coord (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (j : X) :
    X → ℝ :=
  if hj : j ∈ F.centres then F.coordOfMem j hj else 0

theorem coord_eq_coordOfMem_of_mem (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)
    {j : X} (hj : j ∈ F.centres) : F.coord j = F.coordOfMem j hj := by
  unfold coord
  rw [dite_eq_left hj]

open Classical in
def cutoff (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂) (j : X) :
    X → ℝ :=
  if hj : j ∈ F.centres then
    let C := F.chart j hj
    let Fs := F.smoothing
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    letI := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    letI : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    letI : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    (Subtype.val : ball C.center (100 * Δ) → X).extend
      (fun x => edgeCoordinateProfile (C.coord x.val / Δ) *
        edgeHeightProfile (Fs x.val / ρ j / (Δ * (ρ x.val / ρ j)))) 0
  else 0

variable (F : EdgeFamilyOn X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc U₁ U₂)

theorem contMDiffOn_coord {j : X} (hj : j ∈ F.centres) :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.coord j) (ball j (100 * Δ * ρ j)) := by
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hsub : ∀ x ∈ ball j (100 * Δ * ρ j), (ρ j)⁻¹ * @dist X mX.toDist x j ≤ 100 * Δ := by
    intro x hx
    exact (inv_mul_dist_lt_of_mem_ball hrj hx).le
  rw [F.coord_eq_coordOfMem_of_mem hj]
  unfold EdgeFamilyOn.coordOfMem
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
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

theorem cutoff_eq_formula {j : X} (hj : j ∈ F.centres) {x : X}
    (hx : x ∈ ball j (100 * Δ * ρ j)) :
    F.cutoff j x = edgeCoordinateProfile (F.coord j x / Δ) *
      edgeHeightProfile (F.smoothing x / ρ x / Δ) := by
  have hd : (ρ j)⁻¹ * dist x j < 100 * Δ := inv_mul_dist_lt_of_mem_ball (hρ j) hx
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hrx := hρ x
  let Fs := F.smoothing
  have hq : Fs x / ρ j / (Δ * (ρ x / ρ j)) = Fs x / ρ x / Δ := by
    field_simp
  rw [F.coord_eq_coordOfMem_of_mem hj]
  unfold EdgeFamilyOn.coordOfMem
  unfold EdgeFamilyOn.cutoff
  rw [dite_eq_left hj]
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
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

theorem contMDiffAt_height_of_collar {j : X} (hj : j ∈ F.centres) {x : X}
    (hx : x ∈ ball j (100 * Δ * ρ j)) (hcoord : |F.coord j x| ≤ 10 * Δ)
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
  rw [F.coord_eq_coordOfMem_of_mem hj] at hcoord
  unfold EdgeFamilyOn.coordOfMem at hcoord
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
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

theorem mem_of_cutoff_ne_zero (hΔ : 0 < Δ) {j x : X} (h : F.cutoff j x ≠ 0) :
    j ∈ F.centres ∧ (ρ j)⁻¹ * dist x j < 100 * Δ ∧ |F.coord j x| < 9 * Δ ∧
      F.smoothing x / ρ x < 9 * Δ := by
  by_cases hj : j ∈ F.centres
  swap
  · exfalso
    apply h
    unfold EdgeFamilyOn.cutoff
    rw [dite_eq_right hj]
    rfl
  refine ⟨hj, ?_⟩
  have hc := F.chart_center j hj
  have hrj := hρ j
  have hrx := hρ x
  let Fs := F.smoothing
  have hq : Fs x / ρ j / (Δ * (ρ x / ρ j)) = Fs x / ρ x / Δ := by
    field_simp
  rw [F.coord_eq_coordOfMem_of_mem hj]
  unfold EdgeFamilyOn.coordOfMem
  unfold EdgeFamilyOn.cutoff at h
  rw [dite_eq_left hj] at h
  let C := F.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hc' : C.center = j := hc
  change (Subtype.val : ball C.center (100 * Δ) → X).extend
      (fun y => edgeCoordinateProfile (C.coord y.val / Δ) *
        edgeHeightProfile (Fs y.val / ρ j / (Δ * (ρ y.val / ρ j)))) 0 x ≠ 0 at h
  by_cases hmem : x ∈ ball C.center (100 * Δ)
  swap
  · exfalso
    apply h
    rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hmem (ha ▸ a.property))]
    rfl
  have hval := h
  rw [show x = ((⟨x, hmem⟩ : ball C.center (100 * Δ)) : X) from rfl,
    Subtype.val_injective.extend_apply] at hval
  have hball : (ρ j)⁻¹ * @dist X mX.toDist x j < 100 * Δ := by
    have hm : x ∈ ball C.center (100 * Δ) := hmem
    rw [hc'] at hm
    exact hm
  have hcoord : edgeCoordinateProfile (C.coord x / Δ) ≠ 0 := left_ne_zero_of_mul hval
  have hheight : edgeHeightProfile (Fs x / ρ j / (Δ * (ρ x / ρ j))) ≠ 0 :=
    right_ne_zero_of_mul hval
  refine ⟨hball, ?_, ?_⟩
  · change |C.coord x| < 9 * Δ
    rw [abs_lt]
    constructor
    · by_contra hle
      apply hcoord
      refine intervalPlateauProfile_zero_left (by norm_num) ?_
      rw [div_le_iff₀ hΔ]
      linarith
    · by_contra hle
      apply hcoord
      refine intervalPlateauProfile_zero_right (by norm_num) ?_
      rw [le_div_iff₀ hΔ]
      linarith
  · by_contra hle
    apply hheight
    rw [hq]
    refine descendingIntervalProfile_zero (by norm_num) ?_
    rw [le_div_iff₀ hΔ]
    linarith

theorem cutoff_eq_zero_of_notMem_ball (hΔ : 0 < Δ) {j x : X}
    (hx : x ∉ ball j (100 * Δ * ρ j)) : F.cutoff j x = 0 := by
  by_contra h
  obtain ⟨-, hball, -, -⟩ := F.mem_of_cutoff_ne_zero hΔ h
  apply hx
  have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
  rw [mem_ball]
  linarith

theorem cutoff_mem_Icc (hΔ : 0 < Δ) (j x : X) : F.cutoff j x ∈ Icc (0 : ℝ) 1 := by
  by_cases h : F.cutoff j x = 0
  · rw [h]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨hj, hball, -, -⟩ := F.mem_of_cutoff_ne_zero hΔ h
  have hx : x ∈ ball j (100 * Δ * ρ j) := by
    have hh := (inv_mul_lt_iff₀ (hρ j)).mp hball
    rw [mem_ball]
    linarith
  rw [F.cutoff_eq_formula hj hx]
  have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (F.coord j x / Δ)
  have h2 := descendingIntervalProfile_mem_Icc 8 9 (F.smoothing x / ρ x / Δ)
  change intervalPlateauProfile (-9) (-8) 8 9 (F.coord j x / Δ) *
    descendingIntervalProfile 8 9 (F.smoothing x / ρ x / Δ) ∈ Icc (0 : ℝ) 1
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem contMDiff_cutoff_of_margin (hΔ : 0 < Δ) (hρc : Continuous ρ) {j : X}
    (hm : tsupport (F.cutoff j) ⊆ ball j (100 * Δ * ρ j)) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.cutoff j) := by
  by_cases hj : j ∈ F.centres
  swap
  · have h0 : F.cutoff j = fun _ => 0 := by
      funext x
      unfold EdgeFamilyOn.cutoff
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

end EdgeFamilyOn

end EdgeOn

section LinkB

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

namespace LocalChartFamilyWithEdgeFamilyOn

variable (F : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
  V vs U₁ U₂ Ue₁ Ue₂)

theorem exists_edgeB_link (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100) (hτ : τ < 1 / 10) {j : X}
    (hj : j ∈ F.edgeB.centres) :
    ∃ Q : X → WithLp 2 (ℝ × ℝ), Q j = 0 ∧ (∀ x, 0 ≤ (Q x).snd) ∧
      (∀ x y, (ρ j)⁻¹ * dist x j < 200 * Δ → (ρ j)⁻¹ * dist y j < 200 * Δ →
        |dist (Q x) (Q y) - (ρ j)⁻¹ * dist x y| ≤ τ * Δ) ∧
      (∀ z ∈ closure {y : X | @isEdgePoint.{0, 0} X (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y)))
          y Δ b' s'}, (ρ j)⁻¹ * dist z j < 120 * Δ → (Q z).snd < Δ / 10) ∧
      (∀ x, (ρ j)⁻¹ * dist x j < 100 * Δ → |F.edgeB.coord j x - (Q x).fst| ≤ Δ / 100) := by
  have hco := F.edgeB_coarse j hj
  have hcen := F.edgeB.chart_center j hj
  have hcoordeq := F.edgeB.coord_eq_coordOfMem_of_mem hj
  let C := F.edgeB.chart j hj
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  have hcen' : C.center = j := hcen
  obtain ⟨h0, hdist, hnn, -, hlow, -⟩ := hco
  let Qn : X → WithLp 2 (ℝ × ℝ) := C.Qn
  let Q : X → WithLp 2 (ℝ × ℝ) := fun x => WithLp.toLp 2 ((Qn x).fst, max 0 (Qn x).snd)
  have hQ : ∀ x, (ρ j)⁻¹ * @dist X mX.toDist x j < 200 * Δ → Q x = Qn x := by
    intro x hx
    have h := hnn x hx
    change WithLp.toLp 2 ((Qn x).fst, max 0 (Qn x).snd) = Qn x
    rw [max_eq_right h]
    rfl
  have hτΔ : τ * Δ < Δ / 10 := by nlinarith only [hτ, hΔ]
  refine ⟨Q, ?_, fun x => le_max_left _ _, ?_, ?_, ?_⟩
  · rw [hQ j (by rw [@dist_self X mX.toPseudoMetricSpace j, mul_zero]; positivity)]
    exact h0
  · intro x y hx hy
    rw [hQ x hx, hQ y hy]
    exact hdist x hx y hy
  · intro z hz hzj
    have hz' : (ρ j)⁻¹ * @dist X mX.toDist z j < 200 * Δ := by linarith only [hzj, hΔ]
    rw [hQ z hz']
    exact (hlow z ⟨hz, show (ρ j)⁻¹ * @dist X mX.toDist z j < 190 * Δ by
      linarith only [hzj, hΔ]⟩).trans_lt hτΔ
  · intro x hx
    have hx' : (ρ j)⁻¹ * @dist X mX.toDist x j < 200 * Δ := by linarith only [hx, hΔ]
    rw [hQ x hx', hcoordeq]
    unfold EdgeFamilyOn.coordOfMem
    have hxc : x ∈ @ball X mR.toPseudoMetricSpace C.center (100 * Δ) := by
      rw [hcen']
      exact hx
    have hv := C.value x hxc
    rw [← C.Qn_fst x] at hv
    have hμΔ : μ * Δ ≤ Δ / 100 := by nlinarith only [hμ, hΔ]
    change |C.coord x - (Qn x).fst| ≤ Δ / 100
    linarith only [hv, hμΔ]

theorem tsupport_edgeB_cutoff_subset (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) {j : X} (hj : j ∈ F.edgeB.centres) :
    tsupport (F.edgeB.cutoff j) ⊆ closedBall j (14 * Δ * ρ j) ∧
      closedBall j (14 * Δ * ρ j) ⊆ ball j (20 * Δ * ρ j) ∧
      tsupport (F.edgeB.cutoff j) ⊆ ball j (100 * Δ * ρ j) := by
  obtain ⟨Q, hQ0, hQnn, hQdist, hQlow, hlink⟩ :=
    F.exists_edgeB_link hΔ hμ (by linarith only [hτ]) hj
  have hrj := hρ j
  have hpE := F.edgeB.mem_closure_weakEdge hj
  have hpt : ∀ x, F.edgeB.cutoff j x ≠ 0 → dist x j ≤ 14 * Δ * ρ j := by
    intro x hx
    obtain ⟨-, hball, hcoord, hheight⟩ := F.edgeB.mem_of_cutoff_ne_zero hΔ hx
    have hrx := hρ x
    have hdxj : dist x j < 100 * Δ * ρ j := by
      rw [inv_mul_lt_iff₀ hrj] at hball
      linarith only [hball]
    have hρx : ρ x ≤ 101 / 100 * ρ j := by
      have hlip := F.lipschitz_scale.dist_le_mul x j
      rw [Real.coe_toNNReal _ hΛ, Real.dist_eq] at hlip
      have h1 : Λ * dist x j ≤ Λ * (100 * Δ * ρ j) := mul_le_mul_of_nonneg_left hdxj.le hΛ
      have h2 : Λ * (100 * Δ * ρ j) ≤ 1 / 100 * ρ j := by
        nlinarith only [mul_le_mul_of_nonneg_right hΔΛ hrj.le]
      linarith only [(abs_le.mp hlip).2, h1, h2]
    have hval := F.edgeB.smoothing_value j hj x
    have hFx : F.edgeB.smoothing x < 9 * Δ * ρ x := by
      rwa [div_lt_iff₀ hrx] at hheight
    have hinf : infDist x (closure {y : X | @isEdgePoint.{0, 0} X
        (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}) < 46 * Δ / 5 * ρ j := by
      have h9 : 9 * Δ * ρ x ≤ 9 * Δ * (101 / 100 * ρ j) :=
        mul_le_mul_of_nonneg_left hρx (by positivity)
      have hμ' : μ * (Δ * ρ j) ≤ 1 / 10 * (Δ * ρ j) :=
        mul_le_mul_of_nonneg_right (by linarith only [hμ]) (by positivity)
      have := mul_pos hΔ hrj
      linarith only [hFx, h9, hμ', this, (abs_lt.mp hval).1]
    obtain ⟨z, hz, hxz⟩ := (infDist_lt_iff ⟨j, hpE⟩).mp hinf
    have hk := @edge_support_kernel X
      (mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))).toPseudoMetricSpace
      Q (F.edgeB.coord j) (closure {y : X | @isEdgePoint.{0, 0} X
        (mX.rescale (ρ y)⁻¹ (inv_pos.mpr (hρ y))) y Δ b' s'}) j Δ (τ * Δ) hΔ
      (by nlinarith only [hτ, hΔ]) hQ0 hQnn (fun x hx y hy => hQdist x y hx hy)
      (fun z hz => hQlow z hz.1 hz.2) (fun x hx => hlink x hx) x hball hcoord
      ⟨z, hz, (show (ρ j)⁻¹ * dist x z < 46 * Δ / 5 by
        rw [inv_mul_lt_iff₀ hrj]; linarith only [hxz])⟩
    have hk' : (ρ j)⁻¹ * dist x j < 14 * Δ := hk
    rw [inv_mul_lt_iff₀ hrj] at hk'
    linarith only [hk']
  have hS : tsupport (F.edgeB.cutoff j) ⊆ closedBall j (14 * Δ * ρ j) :=
    closure_minimal (fun x hx => mem_closedBall.mpr (hpt x hx)) isClosed_closedBall
  have hpos := mul_pos hΔ hrj
  have hB : closedBall j (14 * Δ * ρ j) ⊆ ball j (20 * Δ * ρ j) :=
    closedBall_subset_ball (by nlinarith only [hpos])
  exact ⟨hS, hB, hS.trans (hB.trans (_root_.Metric.ball_subset_ball (by nlinarith only [hpos])))⟩

theorem contMDiff_edgeB_cutoff (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (j : X) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F.edgeB.cutoff j) := by
  by_cases hj : j ∈ F.edgeB.centres
  · exact F.edgeB.contMDiff_cutoff_of_margin hΔ F.contMDiff_scale.continuous
      (F.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2
  · have h0 : F.edgeB.cutoff j = fun _ => 0 := by
      funext x
      unfold EdgeFamilyOn.cutoff
      rw [dite_eq_right hj]
      rfl
    rw [h0]
    exact contMDiff_const

end LocalChartFamilyWithEdgeFamilyOn

end LinkB

end DifferentialGeometry.Geometry.Collapse

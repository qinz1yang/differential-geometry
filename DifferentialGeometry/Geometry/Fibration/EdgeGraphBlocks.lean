module

public import DifferentialGeometry.Analysis.Calculus.AffineComposition
public import DifferentialGeometry.Analysis.Calculus.AffineCompositionStability
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Geometry.Fibration.EdgeGraphModel
public import DifferentialGeometry.Topology.Manifold.LocalExtrema
public import DifferentialGeometry.Topology.MetricSpace.WithLpProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

open Set Filter Function
open scoped Topology Manifold ContDiff

open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Collapse

section EdgeGraphKernel

open DifferentialGeometry.Analysis

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section ManifoldGeneric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hasMFDerivAt_clm_comp_scaled (Lf : G →L[ℝ] F) {W : ℝ → G} {c : M → ℝ} {x : M}
    (r s : ℝ) (hc : MDifferentiableAt I 𝓘(ℝ, ℝ) c x) (hW : DifferentiableAt ℝ W (s * c x)) :
    HasMFDerivAt I 𝓘(ℝ, F) (fun y => r • Lf (W (s * c y))) x
      ((r • Lf.comp ((fderiv ℝ W (s * c x)).comp (s • ContinuousLinearMap.id ℝ ℝ))).comp
        (mfderiv I 𝓘(ℝ, ℝ) c x)) := by
  have h1 : HasFDerivAt (fun u : ℝ => s * u) (s • ContinuousLinearMap.id ℝ ℝ) (c x) := by
    have h := (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := c x)
    have h' := h.const_smul s
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [smul_eq_mul]
  have h2 := hW.hasFDerivAt.comp (c x) h1
  have h3 := (Lf.hasFDerivAt.comp (c x) h2).const_smul r
  have h4 := h3.hasMFDerivAt.comp x hc.hasMFDerivAt
  exact h4

theorem mvfderiv_split (Lf : G →L[ℝ] F) {B : M → F} {W W₀ : ℝ → G} {c ψ : M → ℝ} {x : M}
    {r s R : ℝ} (hB : ∀ᶠ y in 𝓝 x, B y = r • Lf (W (s * c y)) + ψ y • (R • Lf (W₀ (c y))))
    (hc : MDifferentiableAt I 𝓘(ℝ, ℝ) c x) (hW : DifferentiableAt ℝ W (s * c x))
    (hW₀ : DifferentiableAt ℝ W₀ (c x)) (hψ : MDifferentiableAt I 𝓘(ℝ, ℝ) ψ x) (hψ0 : ψ x = 0)
    (hdψ : mvfderiv I ψ x = 0) (w : TangentSpace I x) :
    B x = r • Lf (W (s * c x)) ∧
      mvfderiv I B x w = r • Lf (fderiv ℝ W (s * c x) (s * mvfderiv I c x w)) := by
  have hBx := Filter.Eventually.self_of_nhds hB
  have hV := hasMFDerivAt_clm_comp_scaled Lf r s hc hW
  have hE : MDifferentiableAt I 𝓘(ℝ, F) (fun y => R • Lf (W₀ (c y))) x := by
    have h3 := ((Lf.hasFDerivAt.comp (c x) hW₀.hasFDerivAt).const_smul R).hasMFDerivAt.comp x
      hc.hasMFDerivAt
    exact h3.mdifferentiableAt
  have hPE : MDifferentiableAt I 𝓘(ℝ, F) (fun y => ψ y • (R • Lf (W₀ (c y)))) x :=
    hψ.smul hE
  have hcongr : mfderiv I 𝓘(ℝ, F) B x =
      mfderiv I 𝓘(ℝ, F) (fun y => r • Lf (W (s * c y)) + ψ y • (R • Lf (W₀ (c y)))) x :=
    Filter.EventuallyEq.mfderiv_eq hB
  have hsum : mvfderiv I (fun y => r • Lf (W (s * c y)) + ψ y • (R • Lf (W₀ (c y)))) x =
      mvfderiv I (fun y => r • Lf (W (s * c y))) x +
        mvfderiv I (fun y => ψ y • (R • Lf (W₀ (c y)))) x :=
    mvfderiv_fun_add hV.mdifferentiableAt hPE
  have hprod : mvfderiv I (fun y => ψ y • (R • Lf (W₀ (c y)))) x = 0 := by
    rw [mvfderiv_fun_smul hψ hE, hψ0, hdψ, zero_smul, zero_add]
    ext v
    simp
  refine ⟨by rw [hBx, hψ0, zero_smul, add_zero], ?_⟩
  have step1 : mvfderiv I B x w =
      mvfderiv I (fun y => r • Lf (W (s * c y)) + ψ y • (R • Lf (W₀ (c y)))) x w := by
    rw [DifferentialGeometry.Analysis.mvfderiv_apply, DifferentialGeometry.Analysis.mvfderiv_apply, hcongr]
    rfl
  have step2 : mvfderiv I (fun y => r • Lf (W (s * c y)) + ψ y • (R • Lf (W₀ (c y)))) x w =
      mvfderiv I (fun y => r • Lf (W (s * c y))) x w := by
    rw [hsum, add_apply, hprod, zero_apply, add_zero]
  rw [step1, step2, DifferentialGeometry.Analysis.mvfderiv_apply, hV.mfderiv]
  rfl

end ManifoldGeneric

section Algebra

theorem block_split (φ : ℝ → ℝ) {R r s : ℝ} (hs : s ≠ 0) (hrs : r * s = R) (ζ c : ℝ) :
    (WithLp.toLp 2 ((R * ζ) • planeAxis c, R * ζ) : WithLp 2 (ℝ² × ℝ)) =
      r • blockLift (scaledCutoffBlock s φ (s * c)) +
        (ζ - φ c) • (R • blockLift (WithLp.toLp 2 (c, 1))) := by
  have hsc : s⁻¹ • (s * c) = c := by
    rw [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hP : ∀ a : ℝ, planeAxis a = a • planeAxis 1 := fun a => by
    rw [← map_smul, smul_eq_mul, mul_one]
  refine DifferentialGeometry.Metric.withLp_prod_ext ?_ ?_
  · simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, blockLift_apply,
      scaledCutoffBlock, hsc]
    rw [hP (φ c • (s * c)), hP c, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [smul_eq_mul, ← hrs]
    ring
  · simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd, blockLift_apply,
      scaledCutoffBlock, hsc, smul_eq_mul]
    rw [← hrs]
    ring

theorem own_block_split (R ζ c : ℝ) :
    (WithLp.toLp 2 ((R * ζ) • planeAxis c, R * ζ) : WithLp 2 (ℝ² × ℝ)) =
      R • blockLift (WithLp.toLp 2 (1 * c, 1)) +
        (ζ - 1) • (R • blockLift (WithLp.toLp 2 (c, 1))) := by
  refine DifferentialGeometry.Metric.withLp_prod_ext ?_ ?_
  · simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, blockLift_apply, one_mul]
    rw [smul_smul, ← add_smul]
    congr 1
    ring
  · simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd, blockLift_apply,
      smul_eq_mul]
    ring

end Algebra

section Compare

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem block_compare (Lf : WithLp 2 (ℝ × ℝ) →L[ℝ] F) (hLf : ∀ m, ‖Lf m‖ = ‖m‖)
    {W : ℝ → WithLp 2 (ℝ × ℝ)} (hW : ContDiff ℝ 2 W) {B θ r u du σ c a da : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) (hθ1 : θ ≤ 1)
    (hr : r ≠ 0) (hu : |u - (σ * a + c)| ≤ θ) (hdu : |du - σ * da| ≤ θ) (hσ : |σ| ≤ 1)
    (hda : |da| ≤ 2) {b db : F} (hb : b = r • Lf (W u)) (hdb : db = r • Lf (fderiv ℝ W u du)) :
    ‖r⁻¹ • b - Lf (W (σ * a + c))‖ ≤ 4 * B * θ ∧
      ‖r⁻¹ • db - Lf (fderiv ℝ W (σ * a + c) (σ * da))‖ ≤ 4 * B * θ := by
  have hdv : |σ * da| ≤ 2 := by
    rw [abs_mul]
    calc |σ| * |da| ≤ 1 * 2 := mul_le_mul hσ hda (abs_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  obtain ⟨hv, hd⟩ := c1_pointwise_sub_le_of_derivative_bounds hW hB h1 h2 hθ1 hu hdu hdv
  rw [hb, hdb, inv_smul_smul₀ hr, inv_smul_smul₀ hr, ← map_sub, ← map_sub, hLf, hLf]
  exact ⟨hv, hd⟩

theorem tag_compare (Lf : WithLp 2 (ℝ × ℝ) →L[ℝ] F) (hLf : ∀ m, ‖Lf m‖ = ‖m‖)
    {W : ℝ → WithLp 2 (ℝ × ℝ)} (hW : ContDiff ℝ 2 W) {B θ r s u du σ c a da : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ y, ‖fderiv ℝ W y‖ ≤ B) (h2 : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) (hθ1 : θ ≤ 1)
    (hr : r ≠ 0) (hu : |s * u - (σ * a + c)| < θ) (hdu : |s * du - σ * da| < θ) (hσ : |σ| ≤ 1)
    (hda : |da| ≤ 2) {comp : ℝ → F} (hcomp : comp = fun a => Lf (W (σ * a + c))) {b db : F}
    (hb : b = r • Lf (W (s * u))) (hdb : db = r • Lf (fderiv ℝ W (s * u) (s * du))) :
    ‖r⁻¹ • b - comp a‖ ≤ 4 * B * θ ∧ ‖r⁻¹ • db - fderiv ℝ comp a da‖ ≤ 4 * B * θ := by
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  subst hcomp
  rw [DifferentialGeometry.Analysis.Calculus.fderiv_clm_comp_affine Lf hWd]
  exact block_compare Lf hLf hW hB h1 h2 hθ1 hr hu.le hdu.le hσ hda hb hdb

end Compare

end EdgeGraphKernel

section EdgeGraphModelApplications

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem egpModelGraph_lower_bound
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) {i : X}
    (hi : i ∈ L.edge.centres) (sgn c : GlobalBlockIndex L Z → ℝ) (a x : ℝ) :
    ‖x‖ ≤ ‖fderiv ℝ (egpModelGraph L Z i sgn c) a x‖ := by
  let j : L.edge.finite_centres.toFinset := ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  have hcomp := fderiv_blockGraph_apply
    (fun t => (contDiff_egpModelComponent L Z i sgn c t).differentiable (by simp)) a x
    (.inr (.inr (.inl j)))
  have hown : egpModelComponent L Z i sgn c (.inr (.inr (.inl j))) =
      fun a => blockLift (WithLp.toLp 2 (a, (1 : ℝ))) := by
    simp only [egpModelComponent, j, ite_true]
  obtain ⟨v₁, hv₁def⟩ : ∃ v : WithLp 2 (ℝ × ℝ), v = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨v₀, hv₀def⟩ : ∃ v : WithLp 2 (ℝ × ℝ), v = WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) := ⟨_, rfl⟩
  have hfun : (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) =
      fun a => ContinuousLinearMap.toSpanSingleton ℝ v₁ a + v₀ := by
    funext a
    rw [ContinuousLinearMap.toSpanSingleton_apply, hv₁def, hv₀def, ← WithLp.toLp_smul,
      ← WithLp.toLp_add]
    congr 1
    simp
  have hv₁ : ‖v₁‖ = 1 := by
    rw [hv₁def, WithLp.prod_norm_eq_of_L2]
    simp
  have hd : HasFDerivAt (fun a : ℝ => ContinuousLinearMap.toSpanSingleton ℝ v₁ a + v₀)
      (ContinuousLinearMap.toSpanSingleton ℝ v₁) a :=
    (ContinuousLinearMap.toSpanSingleton ℝ v₁).hasFDerivAt.add_const v₀
  have hW0d : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hW0x : fderiv ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) a x =
      x • v₁ := by
    rw [hfun, hd.fderiv]
    rfl
  have hval : fderiv ℝ (egpModelComponent L Z i sgn c (.inr (.inr (.inl j)))) a x =
      blockLift (x • v₁) := by
    rw [hown]
    change fderiv ℝ (fun y : ℝ => blockLift (WithLp.toLp 2 (y, (1 : ℝ)) :
      WithLp 2 (ℝ × ℝ))) a x = _
    rw [ContinuousLinearMap.comp_fderiv_apply blockLift (hW0d a), hW0x]
  have hnorm : ‖blockLift (x • v₁)‖ = ‖x‖ := by
    rw [norm_blockLift_apply, norm_smul, hv₁, mul_one]
  calc ‖x‖ = ‖fderiv ℝ (egpModelGraph L Z i sgn c) a x (.inr (.inr (.inl j)))‖ := by
        rw [← hnorm, ← hval, ← hcomp]
        rfl
    _ ≤ ‖fderiv ℝ (egpModelGraph L Z i sgn c) a x‖ := PiLp.norm_apply_le _ _

end EdgeGraphModelApplications

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

section Coordinate

theorem EdgeFamily.coord_lipschitz_max
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {j : X} (hj : j ∈ F.centres)
    (y z : X) : |F.coord j y - F.coord j z| ≤ max (1 + σc) 0 / ρ j * dist y z := by
  have hrj := hρ j
  have he : ((Real.toNNReal (1 + σc) : NNReal) : ℝ) * ((ρ j)⁻¹ * dist y z) =
      max (1 + σc) 0 / ρ j * dist y z := by
    rw [Real.coe_toNNReal']
    field_simp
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
  have h := C.lipschitz.dist_le_mul y z
  change |C.coord y - C.coord z| ≤
    ((Real.toNNReal (1 + σc) : NNReal) : ℝ) * ((ρ j)⁻¹ * @dist X mX.toDist y z) at h
  change |C.coord y - C.coord z| ≤ max (1 + σc) 0 / ρ j * @dist X mX.toDist y z
  linarith

theorem EdgeFamily.abs_deriv_le_max
    (F : EdgeFamily X g hmetric ρ hρ β Δ σc μ b s b' s' ε γc βc) {i : X} (hi : i ∈ F.centres)
    {x : X} (hx : x ∈ ball i (100 * Δ * ρ i)) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hw : (ρ i)⁻¹ ^ 2 * g.inner x w w = 1) :
    |mvfderiv 𝓘(ℝ, E3) (F.coord i) x w| ≤ max (1 + σc) 0 := by
  have hri := hρ i
  have hud : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (F.coord i) x :=
    ((F.contMDiffOn_coord hi).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_univ (mem_univ x) hud
    (fun y _ z _ => F.coord_lipschitz_max hi y z) w
  have hg : g.inner x w w = ρ i ^ 2 := by
    have h2 : (ρ i)⁻¹ ^ 2 * ρ i ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hri.ne', one_pow]
    have h3 : (ρ i)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hri.ne')
    exact mul_left_cancel₀ h3 (hw.trans h2.symm)
  rw [hg, Real.sqrt_sq hri.le] at h
  have he : max (1 + σc) 0 / ρ i * ρ i = max (1 + σc) 0 := by field_simp
  linarith

end Coordinate

section Tags

theorem block_bounds :
    0 ≤ 50 * (egpProfileConst + 1) ∧ 50 * (edgeProfileDerivativeBound + 1) ≤
      50 * (egpProfileConst + 1) ∧ 50 * (sgpProfileBound + 1) ≤ 50 * (egpProfileConst + 1) ∧
      50 * (zeroProfileBound + 1) ≤ 50 * (egpProfileConst + 1) := by
  have hP := one_le_egpProfileConst
  have hPe : edgeProfileDerivativeBound ≤ egpProfileConst := le_max_left _ _
  have hPs : sgpProfileBound ≤ egpProfileConst := (le_max_left _ _).trans (le_max_right _ _)
  have hPz : zeroProfileBound ≤ egpProfileConst := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem own_tag
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 0 < Δ)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    {i : X} (hi : i ∈ L.edge.centres) (sgn c : GlobalBlockIndex L Z → ℝ)
    (j : L.edge.finite_centres.toFinset) (hj : j.1 = i) {x : X}
    (hx : x ∈ ball i (100 * Δ * ρ i)) (hη : |L.edge.coord i x| ≤ 8 * Δ)
    (ht : cgpHeight L x ≤ 8 * Δ) (w : TangentSpace 𝓘(ℝ, E3) x) :
    (ρ i)⁻¹ • cgpGlobalMap L Z x (.inr (.inr (.inl j))) =
        egpModelComponent L Z i sgn c (.inr (.inr (.inl j))) (L.edge.coord i x) ∧
      (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap L Z y (.inr (.inr (.inl j)))) x w =
        fderiv ℝ (egpModelComponent L Z i sgn c (.inr (.inr (.inl j)))) (L.edge.coord i x)
          (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w) := by
  rcases j with ⟨j, hjm⟩
  dsimp only at hj
  subst hj
  have hri := hρ j
  have hζ1 : L.edge.cutoff j x = 1 := L.edge.cutoff_eq_one_of_le hΔ hi hx hη ht
  have hζle : ∀ y, L.edge.cutoff j y ≤ 1 := fun y => (cgpEdgeCutoff_mem_Icc L hΔ j y).2
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edge.cutoff j) x :=
    (L.edge.contMDiff_cutoff_of_margin hΔ L.contMDiff_scale.continuous (hmargin j hi)
      x).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => L.edge.cutoff j y - 1) x :=
    hζd.sub mdifferentiableAt_const
  have hmax : IsLocalMax (fun y => L.edge.cutoff j y - 1) x :=
    Eventually.of_forall fun y => by
      change L.edge.cutoff j y - 1 ≤ L.edge.cutoff j x - 1
      rw [hζ1]
      linarith [hζle y]
  have hdψ := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint
  have hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edge.coord j) x :=
    ((L.edge.contMDiffOn_coord hi).contMDiffAt (isOpen_ball.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, cgpGlobalMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))) =
      ρ j • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
        (1 * L.edge.coord j y)) + (L.edge.cutoff j y - 1) • (ρ j • blockLift
          ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) (L.edge.coord j y))) :=
    Eventually.of_forall fun y => own_block_split (ρ j) (L.edge.cutoff j y) (L.edge.coord j y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => cgpGlobalMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))))
    (W := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := L.edge.coord j) (ψ := fun y => L.edge.cutoff j y - 1)
    (r := ρ j) (s := 1) (R := ρ j) hB hcd (hW₀ _) (hW₀ _) hψd (by rw [hζ1, sub_self]) hdψ w
  have hown : egpModelComponent L Z j sgn c (.inr (.inr (.inl ⟨j, hjm⟩))) =
      fun y : ℝ => blockLift (WithLp.toLp 2 (y, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)) := by
    simp only [egpModelComponent, ite_true]
  rw [hown, ContinuousLinearMap.comp_fderiv_apply blockLift (hW₀ _), hv, hd,
    inv_smul_smul₀ hri.ne', inv_smul_smul₀ hri.ne', one_mul, one_mul]
  exact ⟨rfl, rfl⟩

theorem edge_tag
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ)
    (hmargin : ∀ j ∈ L.edge.centres, tsupport (L.edge.cutoff j) ⊆ ball j (100 * Δ * ρ j))
    {i : X} (sgn c : GlobalBlockIndex L Z → ℝ) (j : L.edge.finite_centres.toFinset) (hji : j.1 ≠ i)
    (hjl : j.1 ∈ egpEdgeList L i) (hs : 99 / 100 ≤ ρ j.1 / ρ i) {θ : ℝ} (hθ1 : θ ≤ 1)
    (hσ : |sgn (.inr (.inr (.inl j)))| ≤ 1) {x : X} (hxj : x ∈ ball j.1 (100 * Δ * ρ j.1))
    (ht : cgpHeight L x ≤ 8 * Δ) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hu : |ρ j.1 / ρ i * L.edge.coord j.1 x - (sgn (.inr (.inr (.inl j))) * L.edge.coord i x +
      c (.inr (.inr (.inl j))))| < θ)
    (hdu : |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3) (L.edge.coord j.1) x w -
      sgn (.inr (.inr (.inl j))) * mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w| < θ)
    (hda : |mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w| ≤ 2) :
    ‖(ρ i)⁻¹ • cgpGlobalMap L Z x (.inr (.inr (.inl j))) -
        egpModelComponent L Z i sgn c (.inr (.inr (.inl j))) (L.edge.coord i x)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ ∧
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap L Z y (.inr (.inr (.inl j)))) x w -
        fderiv ℝ (egpModelComponent L Z i sgn c (.inr (.inr (.inl j)))) (L.edge.coord i x)
          (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w)‖ ≤ 4 * (50 * (egpProfileConst + 1)) * θ := by
  rcases j with ⟨j, hjm⟩
  dsimp only at hji hjl hs hxj hσ hu hdu ⊢
  have hΔ0 : 0 < Δ := by linarith
  have hri := hρ i
  have hrj := hρ j
  have hjc : j ∈ L.edge.centres := (Set.Finite.mem_toFinset _).mp hjm
  obtain ⟨sj, hsjdef⟩ : ∃ sj : ℝ, sj = ρ j / ρ i := ⟨_, rfl⟩
  rw [← hsjdef] at hs hu hdu
  have hsj0 : sj ≠ 0 := by rw [hsjdef]; exact (div_pos hrj hri).ne'
  have hrs : ρ i * sj = ρ j := by rw [hsjdef]; field_simp
  have hζd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edge.cutoff j) x :=
    (L.edge.contMDiff_cutoff_of_margin hΔ0 L.contMDiff_scale.continuous (hmargin j hjc)
      x).mdifferentiableAt (by simp)
  have hcc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (L.edge.coord j) x :=
    (L.edge.contMDiffOn_coord hjc).contMDiffAt (isOpen_ball.mem_nhds hxj)
  have hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (L.edge.coord j) x :=
    hcc.mdifferentiableAt (by simp)
  have hφd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => scaledEdgeCoordinateProfile Δ (L.edge.coord j y)) x :=
    ((contDiff_scaledEdgeCoordinateProfile Δ).contMDiff.contMDiffAt.comp x
      hcc).mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => L.edge.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edge.coord j y)) x :=
    hζd.sub hφd
  have hψ0 : L.edge.cutoff j x - scaledEdgeCoordinateProfile Δ (L.edge.coord j x) = 0 := by
    rw [L.edge.cutoff_eq_coordinateProfile_of_le hΔ0 hjc hxj ht, sub_eq_zero]
    rfl
  have hmax : IsLocalMax
      (fun y => L.edge.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edge.coord j y)) x := by
    filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
    change L.edge.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edge.coord j y) ≤
      L.edge.cutoff j x - scaledEdgeCoordinateProfile Δ (L.edge.coord j x)
    rw [hψ0, L.edge.cutoff_eq_formula hjc hy]
    have h1 := intervalPlateauProfile_mem_Icc (-9) (-8) 8 9 (L.edge.coord j y / Δ)
    have h2 := descendingIntervalProfile_mem_Icc 8 9 (L.edge.smoothing y / ρ y / Δ)
    change intervalPlateauProfile (-9) (-8) 8 9 (L.edge.coord j y / Δ) *
        descendingIntervalProfile 8 9 (L.edge.smoothing y / ρ y / Δ) -
      intervalPlateauProfile (-9) (-8) 8 9 (L.edge.coord j y / Δ) ≤ 0
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hdψ := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hWd : Differentiable ℝ (scaledModelBlock Δ sj) :=
    (contDiff_scaledModelBlock Δ sj).differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, cgpGlobalMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))) =
      ρ i • blockLift (scaledModelBlock Δ sj (sj * L.edge.coord j y)) +
        (L.edge.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edge.coord j y)) •
          (ρ j • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) :
            WithLp 2 (ℝ × ℝ))) (L.edge.coord j y))) :=
    Eventually.of_forall fun y =>
      block_split (scaledEdgeCoordinateProfile Δ) hsj0 hrs (L.edge.cutoff j y)
        (L.edge.coord j y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => cgpGlobalMap L Z y (.inr (.inr (.inl ⟨j, hjm⟩))))
    (W := scaledModelBlock Δ sj)
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := L.edge.coord j)
    (ψ := fun y => L.edge.cutoff j y - scaledEdgeCoordinateProfile Δ (L.edge.coord j y))
    (r := ρ i) (s := sj) (R := ρ j) hB hcd (hWd _) (hW₀ _) hψd hψ0 hdψ w
  have hcomp : egpModelComponent L Z i sgn c (.inr (.inr (.inl ⟨j, hjm⟩))) =
      fun a => blockLift (scaledModelBlock Δ sj
        (sgn (.inr (.inr (.inl ⟨j, hjm⟩))) * a + c (.inr (.inr (.inl ⟨j, hjm⟩))))) := by
    simp only [egpModelComponent, hji, hjl, ite_true, ite_false, hsjdef]
  obtain ⟨hB0, hBe, -, -⟩ := block_bounds
  have hb := scaledModelBlock_derivative_bounds hΔ hs
  exact tag_compare blockLift norm_blockLift_apply
    ((contDiff_scaledModelBlock Δ sj).of_le (by simp)) hB0
    (fun y => (hb y).1.trans hBe) (fun y => (hb y).2.trans hBe) hθ1 hri.ne' hu hdu hσ hda hcomp
    hv hd

theorem slim_tag {Lmax : ℝ}
    (L : LocalChartFamilyQ X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 1 ≤ Δ) {i : X}
    (sgn c : GlobalBlockIndex L.toLocalChartFamily Z → ℝ) (j : L.slim.finite_centres.toFinset)
    (hjl : j.1 ∈ egpSlimList L.toLocalChartFamily i) (hs : 99 / 100 ≤ ρ j.1 / ρ i) {θ : ℝ}
    (hθ1 : θ ≤ 1) (hσ : |sgn (.inr (.inl j))| ≤ 1) {x : X}
    (hxj : x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1)) (w : TangentSpace 𝓘(ℝ, E3) x)
    (hu : |ρ j.1 / ρ i * (L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x -
      (sgn (.inr (.inl j)) * L.edge.coord i x + c (.inr (.inl j)))| < θ)
    (hdu : |ρ j.1 / ρ i * mvfderiv 𝓘(ℝ, E3)
        (L.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x w -
      sgn (.inr (.inl j)) * mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w| < θ)
    (hda : |mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w| ≤ 2) :
    ‖(ρ i)⁻¹ • cgpGlobalMap L.toLocalChartFamily Z x (.inr (.inl j)) -
        egpModelComponent L.toLocalChartFamily Z i sgn c (.inr (.inl j)) (L.edge.coord i x)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ ∧
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => cgpGlobalMap L.toLocalChartFamily Z y (.inr (.inl j))) x w -
        fderiv ℝ (egpModelComponent L.toLocalChartFamily Z i sgn c (.inr (.inl j)))
          (L.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ := by
  rcases j with ⟨j, hjm⟩
  dsimp only at hjl hs hxj hσ hu hdu ⊢
  have hΔ0 : 0 < Δ := by linarith
  have hri := hρ i
  have hrj := hρ j
  have hjc : j ∈ L.slim.centres := (Set.Finite.mem_toFinset _).mp hjm
  obtain ⟨sj, hsjdef⟩ : ∃ sj : ℝ, sj = ρ j / ρ i := ⟨_, rfl⟩
  rw [← hsjdef] at hs hu hdu
  have hsj0 : sj ≠ 0 := by rw [hsjdef]; exact (div_pos hrj hri).ne'
  have hrs : ρ i * sj = ρ j := by rw [hsjdef]; field_simp
  obtain ⟨cj, hcjdef⟩ : ∃ cj : X → ℝ, cj = (L.slim.centre j hjc).coord := ⟨_, rfl⟩
  have hcc : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ cj x := by
    rw [hcjdef]
    exact (slim_row L.toLocalChartFamily hΔ0 hjc).2.2.2.contMDiffAt
      (isOpen_ball.mem_nhds hxj)
  have hcd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) cj x := hcc.mdifferentiableAt (by simp)
  have hcut : ∀ y ∈ ball j (10 ^ 6 * Δ * ρ j),
      L.slim.cutoff j y = sgpProfile (10 ^ 5 * Δ) (cj y) := by
    intro y hy
    have h := L.slim_cutoff_apply hjc y
    have hy' : dist y j < 10 ^ 6 * Δ * ρ j := hy
    simp only [hy', ↓reduceIte] at h
    unfold SlimFamily.cutoff
    rw [dite_eq_left hjc, h, hcjdef]
    rfl
  have hψev : (fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) =ᶠ[𝓝 x]
      fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds hxj] with y hy
    rw [hcut y hy, sub_self]
  have hψ0 : L.slim.cutoff j x - sgpProfile (10 ^ 5 * Δ) (cj x) = 0 := hψev.self_of_nhds
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) x :=
    mdifferentiableAt_const.congr_of_eventuallyEq hψev
  have hmax : IsLocalMax (fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) x := by
    filter_upwards [hψev] with y hy
    change L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y) ≤
      L.slim.cutoff j x - sgpProfile (10 ^ 5 * Δ) (cj x)
    rw [hy, hψ0]
  have hdψ := hmax.mvfderiv_eq_zero (I := 𝓘(ℝ, E3)) BoundarylessManifold.isInteriorPoint
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hWd : Differentiable ℝ (sgpModelBlock (10 ^ 5 * Δ) sj) :=
    (contDiff_sgpModelBlock (10 ^ 5 * Δ) sj).differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, cgpGlobalMap L.toLocalChartFamily Z y (.inr (.inl ⟨j, hjm⟩)) =
      ρ i • blockLift (sgpModelBlock (10 ^ 5 * Δ) sj (sj * cj y)) +
        (L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y)) •
          (ρ j • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) :
            WithLp 2 (ℝ × ℝ))) (cj y))) := by
    refine Eventually.of_forall fun y => ?_
    rw [hcjdef]
    exact block_split (sgpProfile (10 ^ 5 * Δ)) hsj0 hrs (L.slim.cutoff j y)
      ((L.slim.centre j hjc).coord y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => cgpGlobalMap L.toLocalChartFamily Z y (.inr (.inl ⟨j, hjm⟩)))
    (W := sgpModelBlock (10 ^ 5 * Δ) sj)
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := cj) (ψ := fun y => L.slim.cutoff j y - sgpProfile (10 ^ 5 * Δ) (cj y))
    (r := ρ i) (s := sj) (R := ρ j) hB hcd (hWd _) (hW₀ _) hψd hψ0 hdψ w
  have hcomp : egpModelComponent L.toLocalChartFamily Z i sgn c (.inr (.inl ⟨j, hjm⟩)) =
      fun a => blockLift (sgpModelBlock (10 ^ 5 * Δ) sj
        (sgn (.inr (.inl ⟨j, hjm⟩)) * a + c (.inr (.inl ⟨j, hjm⟩)))) := by
    simp only [egpModelComponent, hjl, ite_true, hsjdef]
  obtain ⟨hB0, -, hBs, -⟩ := block_bounds
  have hℓ : 1 ≤ 10 ^ 5 * Δ := by linarith
  have hb := sgpModelBlock_derivative_bounds hℓ hs
  rw [← hcjdef] at hu hdu
  exact tag_compare blockLift norm_blockLift_apply
    ((contDiff_sgpModelBlock (10 ^ 5 * Δ) sj).of_le (by simp)) hB0
    (fun y => (hb y).1.trans hBs) (fun y => (hb y).2.trans hBs) hθ1 hri.ne' hu hdu hσ hda hcomp
    hv hd

theorem zero_tag
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) {i : X}
    (sgn c : GlobalBlockIndex L Z → ℝ) (k : Z.finite_centres.toFinset)
    (hkl : k.1 ∈ zeroMeetingList Z i (20 * Δ))
    (hs : 1 ≤ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i) {θ : ℝ}
    (hθ1 : θ ≤ 1) (hσ : |sgn (.inr (.inr (.inr (.inl k))))| ≤ 1) {x : X}
    (hrad : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)
    (w : TangentSpace 𝓘(ℝ, E3) x)
    (hu : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i *
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x -
      (sgn (.inr (.inr (.inr (.inl k)))) * L.edge.coord i x + c (.inr (.inr (.inr (.inl k)))))| <
        θ)
    (hdu : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / ρ i * mvfderiv 𝓘(ℝ, E3)
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x w -
      sgn (.inr (.inr (.inr (.inl k)))) * mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w| < θ)
    (hda : |mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w| ≤ 2) :
    ‖(ρ i)⁻¹ • cgpGlobalMap L Z x (.inr (.inr (.inr (.inl k)))) -
        egpModelComponent L Z i sgn c (.inr (.inr (.inr (.inl k)))) (L.edge.coord i x)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ ∧
      ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
          (fun y => cgpGlobalMap L Z y (.inr (.inr (.inr (.inl k))))) x w -
        fderiv ℝ (egpModelComponent L Z i sgn c (.inr (.inr (.inr (.inl k)))))
          (L.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w)‖ ≤
        4 * (50 * (egpProfileConst + 1)) * θ := by
  rcases k with ⟨k, hkm⟩
  dsimp only at hkl hs hσ hrad hu hdu ⊢
  have hri := hρ i
  have hkc : k ∈ Z.centres := (Set.Finite.mem_toFinset _).mp hkm
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = (Z.zero k hkc).radius := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : X → ℝ, u₀ = (Z.zero k hkc).radial := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀def⟩ : ∃ s₀ : ℝ, s₀ = R₀ / ρ i := ⟨_, rfl⟩
  rw [← hR₀, ← hs₀def, ← hu₀] at hu hdu
  rw [← hR₀, ← hs₀def] at hs
  rw [← hu₀] at hrad
  have hs₀0 : s₀ ≠ 0 := by linarith
  have hrs : ρ i * s₀ = R₀ := by rw [hs₀def]; field_simp
  have hψ : (fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) =
      fun _ => (0 : ℝ) := funext fun y => sub_self _
  have hψd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) x := by
    rw [hψ]
    exact mdifferentiableAt_const
  have hdψ : mvfderiv 𝓘(ℝ, E3)
      (fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) x = 0 := by
    rw [hψ]
    exact mvfderiv_const 0
  have hW₀ : Differentiable ℝ (fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ))) :=
    own_block_bounds.1.differentiable (by simp)
  have hWd : Differentiable ℝ (zeroModelBlock s₀) :=
    (contDiff_zeroModelBlock s₀).differentiable (by simp)
  have hB : ∀ᶠ y in 𝓝 x, cgpGlobalMap L Z y (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))) =
      ρ i • blockLift (zeroModelBlock s₀ (s₀ * u₀ y)) +
        (annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y)) •
          (R₀ • blockLift ((fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) :
            WithLp 2 (ℝ × ℝ))) (u₀ y))) := by
    refine Eventually.of_forall fun y => ?_
    have hrs' : ρ i * s₀ = (Z.zero k hkc).radius := by rw [hrs, hR₀]
    rw [hR₀, hu₀]
    exact block_split (R := (Z.zero k hkc).radius) (annularCutoff cutoffProfile) hs₀0 hrs'
      (annularCutoff cutoffProfile ((Z.zero k hkc).radial y)) ((Z.zero k hkc).radial y)
  obtain ⟨hv, hd⟩ := mvfderiv_split (I := 𝓘(ℝ, E3)) blockLift
    (B := fun y => cgpGlobalMap L Z y (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))))
    (W := zeroModelBlock s₀)
    (W₀ := fun a : ℝ => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ × ℝ)))
    (c := u₀)
    (ψ := fun y => annularCutoff cutoffProfile (u₀ y) - annularCutoff cutoffProfile (u₀ y))
    (r := ρ i) (s := s₀) (R := R₀) hB hrad (hWd _) (hW₀ _) hψd (sub_self _) hdψ w
  have hcomp : egpModelComponent L Z i sgn c (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))) =
      fun a => blockLift (zeroModelBlock s₀
        (sgn (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))) * a +
          c (.inr (.inr (.inr (.inl ⟨k, hkm⟩)))))) := by
    simp only [egpModelComponent, hkl, ite_true, hs₀def, hR₀]
  obtain ⟨hB0, -, -, hBz⟩ := block_bounds
  have hb := zeroModelBlock_derivative_bounds hs
  exact tag_compare blockLift norm_blockLift_apply
    ((contDiff_zeroModelBlock s₀).of_le (by simp)) hB0
    (fun y => (hb y).1.trans hBz) (fun y => (hb y).2.trans hBz) hθ1 hri.ne' hu hdu hσ hda hcomp
    hv hd

theorem unlisted_tag
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : X)
    (sgn c : GlobalBlockIndex L Z → ℝ) (t : GlobalBlockIndex L Z) (hl : ¬ egpModelListed L Z i t) {x : X}
    (hx : x ∉ tsupport (cgpCutoff L Z t)) (w : TangentSpace 𝓘(ℝ, E3) x) :
    (ρ i)⁻¹ • cgpGlobalMap L Z x t - egpModelComponent L Z i sgn c t (L.edge.coord i x) = 0 ∧
      (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap L Z y t) x w -
        fderiv ℝ (egpModelComponent L Z i sgn c t) (L.edge.coord i x)
          (mvfderiv 𝓘(ℝ, E3) (L.edge.coord i) x w) = 0 := by
  have h0 := egpModelComponent_eq_zero L Z i sgn c t hl
  have hval : cgpGlobalMap L Z x t = 0 := by
    change blockMap (cgpRadius L Z) (cgpCutoff L Z) (cgpCoord L Z) x t = 0
    rw [blockMap_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_smul]
    rfl
  have hder : mvfderiv 𝓘(ℝ, E3) (fun y => cgpGlobalMap L Z y t) x w = 0 :=
    DifferentialGeometry.Geometry.Metric.mvfderiv_blockMap_apply_eq_zero_of_notMem_tsupport (R := cgpRadius L Z) (η := cgpCoord L Z) hx w
  rw [h0, hval, hder, smul_zero]
  refine ⟨by simp, ?_⟩
  rw [fderiv_zero]
  simp

end Tags

end DifferentialGeometry.Geometry.Collapse

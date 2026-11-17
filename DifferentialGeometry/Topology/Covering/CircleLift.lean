module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Analysis.Complex.Argument
public import DifferentialGeometry.Topology.Covering.SmoothLift
public import DifferentialGeometry.Topology.Manifold.AddCircle.CircleDiffeomorphism

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem exists_contMDiff_lift_circle {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X] {I : ModelWithCorners ℝ E H}
    [SimplyConnectedSpace X] {f : X → Circle} (hf : ContMDiff I (𝓡 1) ∞ f) :
    ∃ F : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ ∀ x, Circle.exp (F x) = f x := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let g : X → AddCircle (1 : ℝ) := fun x => AddCircle.diffeomorphCircle.symm (f x)
  have hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g :=
    AddCircle.diffeomorphCircle.symm.contMDiff.comp hf
  obtain ⟨a₀, ha₀⟩ := QuotientAddGroup.mk_surjective (g x₀)
  obtain ⟨F, -, hF, hFs⟩ := exists_smooth_lift_of_simplyConnected
    (p := fun t : ℝ => (t : AddCircle (1 : ℝ))) (AddCircle.isCoveringMap_coe (p := (1 : ℝ)))
    (AddCircle.isLocalDiffeomorph_coe) g hg x₀ a₀ ha₀
  refine ⟨fun x => 2 * Real.pi * F x, ?_, fun x => ?_⟩
  · exact (contDiff_const.mul contDiff_id).contMDiff.comp hFs
  have h1 : ((F x : ℝ) : AddCircle (1 : ℝ)) = AddCircle.diffeomorphCircle.symm (f x) := hF x
  rw [← AddCircle.diffeomorphCircle_apply_coe]
  rw [h1]
  exact AddCircle.diffeomorphCircle.apply_symm_apply (f x)

section Lift

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiffOn_of_circleExp_eq {O : Set M} (hO : IsOpen O) {φ : M → Circle}
    (hφ : ContMDiffOn I (𝓡 1) ∞ φ O) {F : M → ℝ} (hF : ContinuousOn F O)
    (hFφ : ∀ y ∈ O, Circle.exp (F y) = φ y) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O := by
  intro y hy
  have hφy : ContMDiffAt I (𝓡 1) ∞ φ y := (hφ y hy).contMDiffAt (hO.mem_nhds hy)
  let G : M → ℝ := fun y' => F y + Complex.arg ((φ y' * (φ y)⁻¹ : Circle) : ℂ)
  have hG : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ G y :=
    contMDiffAt_const.add ((Complex.contMDiffAt_circle_arg_mul_inv (φ y)).comp y hφy)
  have hGy : G y = F y := by
    change F y + Complex.arg ((φ y * (φ y)⁻¹ : Circle) : ℂ) = F y
    rw [mul_inv_cancel, Circle.coe_one, Complex.arg_one, add_zero]
  have hcont : ContinuousAt (fun y' => F y' - G y') y :=
    ((hF y hy).continuousAt (hO.mem_nhds hy)).sub hG.continuousAt
  have hsmall : ∀ᶠ y' in 𝓝 y, F y' - G y' ∈ Metric.ball (0 : ℝ) (2 * Real.pi) := by
    have h0 : F y - G y = 0 := by rw [hGy, sub_self]
    refine hcont.preimage_mem_nhds ?_
    rw [h0]
    exact Metric.ball_mem_nhds 0 Real.two_pi_pos
  refine (hG.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hsmall, hO.mem_nhds hy] with y' hy' hy'O
  have hexp : Circle.exp (F y') = Circle.exp (G y') := by
    change Circle.exp (F y') = Circle.exp (F y + Complex.arg ((φ y' * (φ y)⁻¹ : Circle) : ℂ))
    rw [Circle.exp_add, Circle.exp_arg, hFφ y' hy'O, hFφ y hy, mul_comm, inv_mul_cancel_right]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hexp
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, hm, add_sub_cancel_left, abs_mul,
    abs_of_pos Real.two_pi_pos] at hy'
  have hm1 : |(m : ℝ)| < 1 := by
    have h := Real.two_pi_pos
    nlinarith
  have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm1)
  rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]

theorem exists_continuousOn_circleExp_lift [LocallyPathConnectedSpace M] {O : Set M}
    (hO : IsOpen O) (hsc : IsSimplyConnected O) {φ : M → Circle} (hφ : ContinuousOn φ O) :
    ∃ F : M → ℝ, ContinuousOn F O ∧ ∀ y ∈ O, Circle.exp (F y) = φ y := by
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hO
    (g := fun y => (φ y : ℂ)) (continuous_subtype_val.comp_continuousOn hφ)
    (by
      rintro ⟨y, -, hy⟩
      exact Circle.coe_ne_zero _ hy)
  refine ⟨fun y => (f y).im, Complex.continuous_im.comp_continuousOn hfc, fun y hy => ?_⟩
  have h1 : Complex.exp (f y) = φ y := hf hy
  have h2 : (f y).re = 0 := by
    have h3 := congrArg (fun z : ℂ => ‖z‖) h1
    simp only [Complex.norm_exp, Circle.norm_coe] at h3
    exact Real.exp_eq_one_iff _ |>.mp h3
  apply Subtype.ext
  change Complex.exp (((f y).im : ℂ) * Complex.I) = φ y
  rw [← h1]
  congr 1
  apply Complex.ext <;> simp [h2]

theorem exists_contMDiffOn_circleExp_lift_of_convex [LocallyPathConnectedSpace M] {ε : M → ℂ}
    (hε : _root_.Topology.IsEmbedding ε) (hD : Convex ℝ (range ε)) {O : Set ℂ} (hO : IsOpen O)
    (hOc : Convex ℝ O) {φ : M → Circle} (hφ : ContMDiffOn I (𝓡 1) ∞ φ (ε ⁻¹' O)) :
    ∃ F : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F (ε ⁻¹' O) ∧
      ∀ y ∈ ε ⁻¹' O, Circle.exp (F y) = φ y := by
  have hKo : IsOpen (ε ⁻¹' O) := hO.preimage hε.continuous
  rcases (ε ⁻¹' O).eq_empty_or_nonempty with hK | hK
  · refine ⟨fun _ => 0, contMDiffOn_const, fun y hy => ?_⟩
    rw [hK] at hy
    exact absurd hy (notMem_empty y)
  have hconv : Convex ℝ (ε '' (ε ⁻¹' O)) := by
    rw [image_preimage_eq_inter_range]
    exact hOc.inter hD
  have : ContractibleSpace (ε '' (ε ⁻¹' O)) := hconv.contractibleSpace (hK.image ε)
  have : ContractibleSpace (ε ⁻¹' O) := (hε.homeomorphImage (ε ⁻¹' O)).contractibleSpace
  have hsc : IsSimplyConnected (ε ⁻¹' O) := inferInstanceAs (SimplyConnectedSpace (ε ⁻¹' O))
  obtain ⟨F, hFc, hF⟩ := exists_continuousOn_circleExp_lift hKo hsc hφ.continuousOn
  exact ⟨F, contMDiffOn_of_circleExp_eq hKo hφ hFc hF, hF⟩

end Lift

end DifferentialGeometry.Topology

namespace ContinuousMap

theorem exists_real_lift_of_nullhomotopic {X : Type*} [TopologicalSpace X]
    (g : C(X, Circle)) (hg : g.Nullhomotopic) :
    ∃ l : C(X, ℝ), ∀ x, Circle.exp (l x) = g x := by
  obtain ⟨y, ⟨H⟩⟩ := hg
  obtain ⟨a, ha⟩ := Circle.exp_surjective y
  have hcov : IsCoveringMap Circle.exp := Circle.isCoveringMap_exp
  have hzero : ∀ x, H.symm (0, x) = Circle.exp a := fun x =>
    (H.symm.apply_zero x).trans ha.symm
  let L := hcov.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const X a) hzero
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun x => ?_⟩
  exact (congrFun (hcov.liftHomotopy_lifts H.symm.toContinuousMap
    (ContinuousMap.const X a) hzero) (1, x)).trans (H.symm.apply_one x)

end ContinuousMap

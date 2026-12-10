module

public import DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.ClosedManifold
public import DifferentialGeometry.Analysis.Elliptic.Lichnerowicz
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.MeasureTheory.Function.L2Space
import all Mathlib.MeasureTheory.Measure.OpenPos
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Elliptic



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Heat.Semigroup

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

def spectralBasisFun
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : Spectral.Scalar.NonzeroResolventEigenvalue (I := I) (M := M) g,
        Fin (Module.finrank ℝ (Spectral.Scalar.Spectrum.resolventEigenspace (I := I) (M := M) g μ.val))) :
    M → ℝ :=
  fun x => (Spectral.Scalar.resolventEigenbasisSigma (I := I) (M := M) g i) x

theorem laplacianEigenfunction_smooth_representative
    (g : SmoothRiemannianMetric I M)
    (i : Σ μ : Spectral.Scalar.NonzeroResolventEigenvalue (I := I) (M := M) g,
        Fin (Module.finrank ℝ (Spectral.Scalar.Spectrum.resolventEigenspace (I := I) (M := M) g μ.val))) :
    ∃ s : Regularity.SmoothScalar g,
      spectralBasisFun (I := I) (M := M) g i =ᵐ[
        riemannianVolumeMeasure (I := I) (M := M) g] s.toFun ∧
      (∀ x : M, ΔG (I := I) g ⟨s.toFun, s.smooth⟩ x =
        -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) * s.toFun x) := by
  classical
  set μ_g : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ_g_def
  set b_i : Lp ℝ 2 μ_g := Spectral.Scalar.resolventEigenbasisSigma (I := I) (M := M) g i with hb_i_def
  set lam : ℝ := Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val with hlam_def
  obtain ⟨u_smooth, hu_smooth_smooth, hu_smooth_ae⟩ :=
    Heat.Smoothing.Regularity.heatSemigroup_smooth_representative_of_closed
      (I := I) (M := M) g (t := (1 : ℝ)) zero_lt_one b_i
  have h_heat_basis : heatSemigroup (I := I) (M := M) g 1 b_i =
      Real.exp (-lam * 1) • b_i := by
    exact heatSemigroup_apply_basis (I := I) (M := M) g (t := (1 : ℝ))
      zero_le_one i
  have h_exp_smul_ae :
      ((Real.exp (-lam * 1) • b_i :
        Lp ℝ 2 μ_g) : M → ℝ) =ᵐ[μ_g] u_smooth := by
    exact h_heat_basis ▸ hu_smooth_ae
  have h_exp_simp : Real.exp (-lam * 1) = Real.exp (-lam) := by
    rw [mul_one]
  rw [h_exp_simp] at h_exp_smul_ae
  set f : M → ℝ := Real.exp lam • u_smooth with hf_def
  have hf_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    change ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => Real.exp lam * u_smooth x)
    exact contMDiff_const.mul hu_smooth_smooth
  have h_bi_ae_f : ((b_i : Lp ℝ 2 μ_g) : M → ℝ) =ᵐ[μ_g] f := by
    have h_smul_coe : ((Real.exp (-lam) • b_i :
        Lp ℝ 2 μ_g) : M → ℝ) =ᵐ[μ_g]
        Real.exp (-lam) • ((b_i : Lp ℝ 2 μ_g) : M → ℝ) :=
      Lp.coeFn_smul _ _
    have h_pointwise_ae :
        Real.exp (-lam) • ((b_i : Lp ℝ 2 μ_g) : M → ℝ) =ᵐ[μ_g] u_smooth :=
      h_smul_coe.symm.trans h_exp_smul_ae
    have h_exp_inv : Real.exp lam * Real.exp (-lam) = 1 := by
      rw [← Real.exp_add, add_neg_cancel]
      exact Real.exp_zero
    filter_upwards [h_pointwise_ae] with x hx
    have hx' : Real.exp (-lam) * ((b_i : Lp ℝ 2 μ_g) : M → ℝ) x = u_smooth x := hx
    change ((b_i : Lp ℝ 2 μ_g) : M → ℝ) x = Real.exp lam * u_smooth x
    rw [← hx', ← mul_assoc, h_exp_inv, one_mul]
  set f_smooth : Regularity.SmoothScalar g := ⟨f, hf_smooth⟩ with hf_smooth_def
  have h_smoothToLp_eq_b_i :
      (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth :
        Lp ℝ 2 μ_g) = b_i := by
    apply Lp.ext
    have h_smoothToLp_ae :
        (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth :
          Lp ℝ 2 μ_g) =ᵐ[μ_g] f :=
      MemLp.coeFn_toLp f_smooth.memLp_two
    exact h_smoothToLp_ae.trans h_bi_ae_f.symm
  have h_smoothToH1Compl_mem :
      Regularity.smoothToH1Compl (I := I) (M := M) g f_smooth ∈
        Operator.laplacianDomain (I := I) (M := M) g :=
    Operator.smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) f_smooth
  set f_lap : Operator.laplacianDomain (I := I) (M := M) g :=
      ⟨Regularity.smoothToH1Compl (I := I) (M := M) g f_smooth, h_smoothToH1Compl_mem⟩
    with hf_lap_def
  set ef_lap : Operator.laplacianDomain (I := I) (M := M) g :=
      Spectral.Scalar.laplacianEigenfunction (I := I) (M := M) g i with hef_lap_def
  have h_H1ComplToLp_f_lap :
      Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (f_lap : Regularity.H1Compl g) = b_i := by
    change Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (Regularity.smoothToH1Compl (I := I) (M := M) g f_smooth) = b_i
    rw [Regularity.LaplacianDomain.H1ComplToLp_smoothToH1Compl]
    exact h_smoothToLp_eq_b_i
  have h_H1ComplToLp_ef_lap :
      Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (ef_lap : Regularity.H1Compl g) = b_i := by
    change Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g
        (Spectral.Scalar.laplacianEigenfunction (I := I) (M := M) g i :
          Regularity.H1Compl (I := I) (M := M) g) = b_i
    rw [Spectral.Scalar.H1ComplToLp_laplacianEigenfunction]
  have h_subtype_eq : (f_lap : Regularity.H1Compl g) = (ef_lap : Regularity.H1Compl g) :=
    Spectral.Scalar.H1ComplToLp_injective_on_laplacianDomain (I := I) (M := M) g
      (h_H1ComplToLp_f_lap.trans h_H1ComplToLp_ef_lap.symm)
  have h_lap_eq : f_lap = ef_lap := Subtype.ext h_subtype_eq
  have h_op_smooth :
      Operator.laplacianOp (I := I) (M := M) g f_lap =
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth -
          Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth.oneSubLapClassical :=
    Operator.laplacianOp_smoothToH1Compl (I := I) (M := M) f_smooth
  have h_op_eigen :
      Operator.laplacianOp (I := I) (M := M) g ef_lap =
        -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) •
          Spectral.Scalar.resolventEigenbasisSigma (I := I) (M := M) g i :=
    Spectral.Scalar.laplacianOp_laplacianEigenfunction (I := I) (M := M) g i
  have h_op_eq :
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth -
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth.oneSubLapClassical =
      -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) • b_i :=
    h_op_smooth.symm.trans
      ((congrArg (Operator.laplacianOp (I := I) (M := M) g) h_lap_eq).trans h_op_eigen)
  set Δf_smooth : Regularity.SmoothScalar g :=
    ⟨ΔG (I := I) g ⟨_, hf_smooth⟩, Δ_g_contMDiff (I := I) g ⟨_, hf_smooth⟩⟩
    with hΔf_smooth_def
  have h_diff_eq : f_smooth - f_smooth.oneSubLapClassical = Δf_smooth := by
    apply Regularity.SmoothScalar.ext
    funext x
    change (f_smooth.toFun - f_smooth.oneSubLapClassical.toFun) x =
      ΔG (I := I) g ⟨_, hf_smooth⟩ x
    rw [Pi.sub_apply, Regularity.SmoothScalar.oneSubLapClassical_toFun, Pi.sub_apply]
    exact sub_sub_cancel _ _
  have h_smoothToLp_diff :
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth -
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g f_smooth.oneSubLapClassical =
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g Δf_smooth :=
    (map_sub (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g) _ _).symm.trans
      (congrArg (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g) h_diff_eq)
  have h_Δlp_eq :
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g Δf_smooth =
        -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) • b_i :=
    h_smoothToLp_diff.symm.trans h_op_eq
  set neg_lam_f_smooth : Regularity.SmoothScalar g :=
      (-(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val)) • f_smooth with hneg_lam_f_def
  have h_smoothToLp_neg_lam_f :
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g neg_lam_f_smooth =
        -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) • b_i := by
    exact ((Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g).map_smul _ _).trans
      (congrArg (fun v : Lp ℝ 2 μ_g => -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) • v)
        h_smoothToLp_eq_b_i)
  have h_Lp_eq :
      Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g Δf_smooth =
        Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g neg_lam_f_smooth :=
    h_Δlp_eq.trans h_smoothToLp_neg_lam_f.symm
  have h_Δf_ae_neg_lam_f :
      (fun x : M => ΔG (I := I) g ⟨_, hf_smooth⟩ x) =ᵐ[μ_g]
      (fun x : M => -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) * f x) := by
    have h_lhs_ae : (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g Δf_smooth :
        Lp ℝ 2 μ_g) =ᵐ[μ_g] Δf_smooth.toFun :=
      MemLp.coeFn_toLp Δf_smooth.memLp_two
    have h_rhs_ae : (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g neg_lam_f_smooth :
        Lp ℝ 2 μ_g) =ᵐ[μ_g] neg_lam_f_smooth.toFun :=
      MemLp.coeFn_toLp neg_lam_f_smooth.memLp_two
    have h_lp_ae : (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g Δf_smooth :
        Lp ℝ 2 μ_g) =ᵐ[μ_g]
        (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g neg_lam_f_smooth :
        Lp ℝ 2 μ_g) :=
      Filter.Eventually.of_forall (fun x =>
        congrArg (fun v : Lp ℝ 2 μ_g => v x) h_Lp_eq)
    exact h_lhs_ae.symm.trans (h_lp_ae.trans h_rhs_ae)
  have h_pos : (riemannianVolumeMeasure (I := I) (M := M) g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure (I := I) (M := M) g
  have h_Δf_cont : Continuous (fun x : M => ΔG (I := I) g ⟨_, hf_smooth⟩ x) :=
    (Δ_g_contMDiff (I := I) g ⟨_, hf_smooth⟩).continuous
  have h_neg_lam_f_cont :
      Continuous (fun x : M => -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) * f x) :=
    continuous_const.mul hf_smooth.continuous
  have h_Δf_eq_neg_lam_f :
      (fun x : M => ΔG (I := I) g ⟨_, hf_smooth⟩ x) =
      (fun x : M => -(Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) * f x) :=
    (Continuous.ae_eq_iff_eq _ h_Δf_cont h_neg_lam_f_cont).mp h_Δf_ae_neg_lam_f
  refine ⟨f_smooth, ?_, ?_⟩
  · exact h_bi_ae_f
  · intro x
    exact congrFun h_Δf_eq_neg_lam_f x

omit [NeZero (Module.finrank ℝ E)] in
private lemma laplacianEigenvalueOf_pos_of_lt_one
    (g : SmoothRiemannianMetric I M)
    (μ : Spectral.Scalar.NonzeroResolventEigenvalue (I := I) (M := M) g)
    (hμ_lt_one : μ.val < 1) :
    0 < Spectral.Scalar.Spectrum.laplacianEigenvalueOf μ.val := by
  unfold Spectral.Scalar.Spectrum.laplacianEigenvalueOf
  have h_pos : 0 < μ.val := Spectral.Scalar.nonzeroResolventEigenvalue_pos μ
  have h_num_pos : 0 < 1 - μ.val := by linarith
  exact div_pos h_num_pos h_pos

theorem lichnerowicz_spectral_eigenvalue_ge_dim_mul_curvature_of_closed
    (g : SmoothRiemannianMetric I M)
    (hn_ge_two : 2 ≤ Module.finrank ℝ E)
    {K : ℝ} (hK : 0 < K)
    (h_ricci : ∀ x : M, ∀ X : TangentSpace I x,
      ((Module.finrank ℝ E : ℝ) - 1) * K * g.inner x X X ≤
        ricciTensor (I := I) g x X X)
    (i : Σ μ : Spectral.Scalar.NonzeroResolventEigenvalue (I := I) (M := M) g,
        Fin (Module.finrank ℝ (Spectral.Scalar.Spectrum.resolventEigenspace (I := I) (M := M) g μ.val)))
    (ellipticity_pos : 0 < Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val) :
    (Module.finrank ℝ E : ℝ) * K ≤ Spectral.Scalar.Spectrum.laplacianEigenvalueOf i.1.val := by
  classical
  set μ_g : Measure M := riemannianVolumeMeasure (I := I) (M := M) g with hμ_g_def
  set b_i : Lp ℝ 2 μ_g := Spectral.Scalar.resolventEigenbasisSigma (I := I) (M := M) g i with hb_i_def
  obtain ⟨s, h_bi_ae_f, h_eigen⟩ :=
    laplacianEigenfunction_smooth_representative
      (I := I) (M := M) g i
  set f : M → ℝ := s.toFun with hf_def
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := s.smooth
  have h_f_sq_pos : 0 < ∫ x, f x * f x ∂μ_g := by
    have h_norm_sq_eq :
        ‖Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g s‖ ^ 2 =
          ∫ x, f x * f x ∂μ_g :=
      s.norm_smoothToLp_sq
    have h_smoothToLp_eq : (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g s :
        Lp ℝ 2 μ_g) = b_i := by
      apply Lp.ext
      have h_lhs_ae : (Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g s :
          Lp ℝ 2 μ_g) =ᵐ[μ_g] s.toFun :=
        MemLp.coeFn_toLp s.memLp_two
      exact h_lhs_ae.trans h_bi_ae_f.symm
    have h_norm_sq_b_i : ‖Regularity.LaplacianDomain.smoothToLp (I := I) (M := M) g s‖ ^ 2 =
        ‖b_i‖ ^ 2 := by
      rw [h_smoothToLp_eq]
    rw [h_norm_sq_eq] at h_norm_sq_b_i
    have h_b_i_norm : ‖b_i‖ = 1 := by
      have h_onorm := Spectral.Scalar.resolventEigenbasisVec_orthonormal
        (I := I) (M := M) g
      have h_vec_eq : b_i = Spectral.Scalar.resolventEigenbasisVec (I := I) (M := M) g i :=
        Spectral.Scalar.resolventEigenbasisSigma_eq_resolventEigenbasisVec
          (I := I) (M := M) g i
      rw [h_vec_eq]
      exact h_onorm.1 i
    have h_b_i_norm_sq_pos : 0 < ‖b_i‖ ^ 2 := by
      rw [h_b_i_norm]; norm_num
    linarith
  exact lichnerowicz_eigenvalue_ge_dim_mul_curvature_of_closed (I := I) (M := M) g hn_ge_two hK
    hf ellipticity_pos h_eigen h_ricci h_f_sq_pos



end DifferentialGeometry.Analysis.Elliptic

end

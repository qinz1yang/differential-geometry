module

public import Mathlib.LinearAlgebra.Basis.SMul
public import DifferentialGeometry.Geometry.Metric.SourceTangent
public import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.Pointwise
public import DifferentialGeometry.Geometry.Metric.BilinearTrace
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Topology Manifold ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem secondFundamentalForm_disk_diagonal_eq_sub_tangent_gen
    (N : TopologicalSpace.Opens ℂ)
    (gN : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (z : N) (v : ℂ) :
    ∃ a : TangentSpace 𝓘(ℝ, ℂ) z,
      secondFundamentalFormAmbientAt gN g (fun q : N => U q) z v v =
        diskMapCovariantPartial g U z v v -
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z a := by
  classical
  let line : ℝ → ℂ := fun t => (z : ℂ) + t • v
  let γ : ℝ → N := fun t => if h : line t ∈ (N : Set ℂ) then ⟨line t, h⟩ else z
  have hline : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ (N : Set ℂ) := by
    apply hline.continuous.continuousAt.preimage_mem_nhds
    apply N.isOpen.mem_nhds
    change (z : ℂ) + (0 : ℝ) • v ∈ (N : Set ℂ)
    rw [zero_smul, add_zero]
    exact z.property
  have hval : (fun t => (γ t : ℂ)) =ᶠ[𝓝 (0 : ℝ)] line := by
    filter_upwards [hmem] with t ht
    simp only [γ, dite_eq_left ht]
  have hγ0 : γ 0 = z := by
    apply Subtype.ext
    simpa only [line, zero_smul, add_zero] using hval.eq_of_nhds
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ 0 := by
    apply (ContMDiffAt.subtypeVal_comp_iff N γ 0).mp
    exact hline.contMDiff.contMDiffAt.congr_of_eventuallyEq hval
  have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 (1 : ℝ) : ℂ) = v := by
    have hsub : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 : ℝ →L[ℝ] ℂ) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (γ t : ℂ)) 0 :=
      (DifferentialGeometry.mfderiv_subtypeVal_comp γ 0).symm
    have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => (γ t : ℂ)) 0 :
        ℝ →L[ℝ] ℂ) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) line 0 := hval.mfderiv_eq
    have hl : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) line 0 : ℝ →L[ℝ] ℂ) (1 : ℝ) = v := by
      have hid : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) line 0 : ℝ →L[ℝ] ℂ) (1 : ℝ) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z : ℂ →L[ℝ] ℂ) v :=
        source_mfderiv_line (r := (id : ℂ → ℂ)) (z := (z : ℂ)) mdifferentiableAt_id v
      have hident : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z : ℂ →L[ℝ] ℂ) =
          ContinuousLinearMap.id ℝ ℂ := mfderiv_id
      exact hid.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hident)
    exact (congrArg (fun L : ℝ →L[ℝ] ℂ => L (1 : ℝ)) (hsub.trans hd)).trans hl
  have hcurve : (fun t => U (γ t)) =ᶠ[𝓝 (0 : ℝ)] (fun t => U (line t)) :=
    hval.fun_comp U
  have hvelocity : ∀ᶠ t in 𝓝 (0 : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => U (γ s)) t (1 : ℝ) : E) =
        diskMapPartial U (line t) v := by
    filter_upwards [hcurve.eventuallyEq_nhds, hmem] with t ht htm
    have hd : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => U (γ s)) t :
        ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => U (line s)) t :=
      ht.mfderiv_eq
    have hvel := congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) hd
    have hUt : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (line t) :=
      (contMDiffAt_subtype_iff.mp (hU.contMDiffAt (x := ⟨line t, htm⟩))).mdifferentiableAt
        (by simp)
    have hl : HasDerivAt line v t := by
      simpa only [line, id_eq, one_smul] using
        ((hasDerivAt_id t).smul_const v).const_add (z : ℂ)
    have hc := tangent_velocity_comp hUt hl.differentiableAt
    have hc' := congrArg (fun p : TangentBundle 𝓘(ℝ, E) M => (p.2 : E)) hc
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => U (line s)) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (line t) (deriv line t) at hc'
    have hlinevel : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => U (line s)) t (1 : ℝ) : E) =
        diskMapPartial U (line t) v :=
      hc'.trans (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (line t) w : E)) hl.deriv)
    exact hvel.trans hlinevel
  have hacc : (covariantAcceleration g (fun t => U (γ t)) 0 : E) =
      diskMapCovariantPartial g U z v v := by
    exact covDerivAlong_congr_curve g
      (fun t => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => U (γ s)) t (1 : ℝ))
      (fun t => diskMapPartial U (line t) v) hcurve hvelocity
  have hII := secondFundamentalFormAmbientAt_diagonal_along_curve_of_contMDiffAt
    gN g (iota := fun q : N => U q) γ 0
    (hU.contMDiffAt.of_le (by simp)) (hγ.of_le (by simp))
  let II : N → ℂ →L[ℝ] ℂ →L[ℝ] E := fun q =>
    secondFundamentalFormAmbientAt gN g (fun p : N => U p) q
  let D : N → ℂ →L[ℝ] E := fun q => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U q
  let a : ℂ := covariantAcceleration gN γ 0
  have hdf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q : N => U q) (γ 0) : ℂ →L[ℝ] E) =
      D (γ 0) := DifferentialGeometry.mfderiv_restrict_open U N (γ 0)
  have hraw : II (γ 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 (1 : ℝ) : ℂ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) γ 0 (1 : ℝ) : ℂ) =
    (covariantAcceleration g (fun t => U (γ t)) 0 : E) -
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun q : N => U q) (γ 0) : ℂ →L[ℝ] E) a := hII
  rw [hv, hacc, hdf, hγ0] at hraw
  exact ⟨a, hraw⟩

private theorem inner_secondFundamentalForm_disk_diagonal_eq_covariantPartial_gen
    (N : TopologicalSpace.Opens ℂ)
    (gN : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (z : N) (W : TangentSpace 𝓘(ℝ, E) (U z))
    (hW : ∀ a : ℂ, g.inner (U z) W (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z a) = 0)
    (v : ℂ) :
    g.inner (U z) W (secondFundamentalFormAmbientAt gN g (fun q : N => U q) z v v) =
      g.inner (U z) W (diskMapCovariantPartial g U z v v) := by
  obtain ⟨a, ha⟩ := secondFundamentalForm_disk_diagonal_eq_sub_tangent_gen N gN g U hU z v
  rw [ha, map_sub, hW a, sub_zero]

private theorem secondFundamentalForm_disk_coordinate_trace_eq_zero_of_tension_eq_zero_gen
    (N : TopologicalSpace.Opens ℂ)
    (gN : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hmetric : ∀ (z : N) (v w : ℂ),
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z w) = gN.inner z v w)
    (z : N) (htension : diskMapTension g U z = 0) :
    secondFundamentalFormAmbientAt gN g (fun q : N => U q) z (1 : ℂ) (1 : ℂ) +
      secondFundamentalFormAmbientAt gN g (fun q : N => U q) z Complex.I Complex.I = 0 := by
  let Q : ℂ →L[ℝ] ℂ →L[ℝ] E :=
    secondFundamentalFormAmbientAt gN g (fun q : N => U q) z
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner (U z)
  let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  let S : E := Q (1 : ℂ) (1 : ℂ) + Q Complex.I Complex.I
  have hmetric' : ∀ (q : N) (v w : TangentSpace 𝓘(ℝ, ℂ) q),
      g.inner (U q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q w) = gN.inner q v w := by
    intro q v w
    have hdf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) q : ℂ →L[ℝ] E) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U q := DifferentialGeometry.mfderiv_restrict_open U N q
    exact (congrArg (fun L : ℂ →L[ℝ] E => g.inner (U q) (L v) (L w)) hdf).trans
      (hmetric q v w)
  have hnormal : ∀ a : ℂ, G S (D a) = 0 := by
    intro a
    have h1raw := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
      hU hmetric' z (1 : ℂ) (1 : ℂ) a
    have hIraw := secondFundamentalFormAmbientAt_inner_mfderiv_eq_zero_of_inner_map
      hU hmetric' z Complex.I Complex.I a
    have hdf : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun p : N => U p) z : ℂ →L[ℝ] E) = D :=
      DifferentialGeometry.mfderiv_restrict_open U N z
    have h1 : G (Q (1 : ℂ) (1 : ℂ)) (D a) = 0 := by
      have h := congrArg (fun L : ℂ →L[ℝ] E => G (Q (1 : ℂ) (1 : ℂ)) (L a)) hdf
      exact h.symm.trans h1raw
    have hI : G (Q Complex.I Complex.I) (D a) = 0 := by
      have h := congrArg (fun L : ℂ →L[ℝ] E => G (Q Complex.I Complex.I) (L a)) hdf
      exact h.symm.trans hIraw
    simp only [S, map_add, _root_.add_apply, h1, hI, add_zero]
  let C1 : E := diskMapCovariantPartial g U z 1 1
  let CI : E := diskMapCovariantPartial g U z Complex.I Complex.I
  have hτ : C1 + CI = 0 := htension
  have hp1 : G S (Q (1 : ℂ) (1 : ℂ)) = G S C1 :=
    inner_secondFundamentalForm_disk_diagonal_eq_covariantPartial_gen N gN g U hU z S hnormal 1
  have hpI : G S (Q Complex.I Complex.I) = G S CI :=
    inner_secondFundamentalForm_disk_diagonal_eq_covariantPartial_gen N gN g U hU z S hnormal Complex.I
  have hpair : G S S = 0 := by
    change G S (Q (1 : ℂ) (1 : ℂ) + Q Complex.I Complex.I) = 0
    rw [map_add, hp1, hpI, ← map_add, hτ, map_zero]
  change S = 0
  by_contra hS
  exact (ne_of_gt (g.pos (U z) S hS)) hpair

theorem sum_secondFundamentalForm_orthonormal_eq_zero_of_harmonic_conformal (N : TopologicalSpace.Opens ℂ)
    (gN : SmoothRiemannianMetric 𝓘(ℝ, ℂ) N)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : ℂ → M)
    (hU : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun q : N => U q))
    (hmetric : ∀ (z : N) (v w : ℂ),
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z w) = gN.inner z v w)
    (z : N) (hconf : DiskMapConformalAt g U z) (htension : diskMapTension g U z = 0)
    (b : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) z))
    (hb : ∀ i j, gN.inner z (b i) (b j) = if i = j then 1 else 0) :
    ∑ i : Fin 2, secondFundamentalFormAmbientAt gN g (fun q : N => U q) z (b i) (b i) = 0 := by
  classical
  let G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := gN.inner z
  let coeff : ℝ := G (1 : ℂ) (1 : ℂ)
  have hcoeff : 0 < coeff := gN.pos z (1 : ℂ) (show (1 : ℂ) ≠ 0 from one_ne_zero)
  have h1I : G (1 : ℂ) Complex.I = 0 := by
    change gN.inner z (1 : ℂ) Complex.I = 0
    rw [← hmetric]
    exact hconf.1
  have hI1 : G Complex.I (1 : ℂ) = 0 := (gN.symm z Complex.I (1 : ℂ)).trans h1I
  have hII : G Complex.I Complex.I = coeff := by
    calc
      _ = g.inner (U z) (diskMapPartial U z Complex.I) (diskMapPartial U z Complex.I) :=
        (hmetric z Complex.I Complex.I).symm
      _ = g.inner (U z) (diskMapPartial U z 1) (diskMapPartial U z 1) := hconf.2.symm
      _ = coeff := hmetric z 1 1
  have hexp (v : ℂ) : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hGeu (v w : ℂ) : G v w = coeff * ⟪v, w⟫ := by
    conv_lhs => rw [hexp v, hexp w]
    simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1I, hI1, hII,
      mul_zero, add_zero, zero_add]
    rw [Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hc : G (1 : ℂ) (1 : ℂ) = coeff := rfl
    simp only [hc]
    ring
  set s : ℝ := Real.sqrt coeff with hs_def
  have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hcoeff)
  have hss : s * s = coeff := Real.mul_self_sqrt hcoeff.le
  let bC : Module.Basis (Fin 2) ℝ ℂ := b
  let b' : Module.Basis (Fin 2) ℝ ℂ := bC.unitsSMul (fun _ => Units.mk0 s hsne)
  have hb' (i : Fin 2) : b' i = s • bC i := by
    rw [Module.Basis.unitsSMul_apply]
    rfl
  have hon : Orthonormal ℝ b' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hb' i, hb' j, real_inner_smul_left, real_inner_smul_right]
    have h' : G (bC i) (bC j) = if i = j then 1 else 0 := hb i j
    rw [hGeu] at h'
    calc s * (s * ⟪bC i, bC j⟫) = coeff * ⟪bC i, bC j⟫ := by rw [← hss]; ring
      _ = _ := h'
  let f : OrthonormalBasis (Fin 2) ℝ ℂ := b'.toOrthonormalBasis hon
  have hf (i : Fin 2) : f i = s • bC i := by
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact hb' i
  let II : ℂ →L[ℝ] ℂ →L[ℝ] E := secondFundamentalFormAmbientAt gN g (fun q : N => U q) z
  let Bm : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] E :=
    (ContinuousLinearMap.coeLM ℝ : (ℂ →L[ℝ] E) →ₗ[ℝ] ℂ →ₗ[ℝ] E) ∘ₗ II.toLinearMap
  have hkey := OrthonormalBasis.sum_bilinear_diag_eq Complex.orthonormalBasisOneI f Bm
  have hzero : II (1 : ℂ) (1 : ℂ) + II Complex.I Complex.I = 0 :=
    secondFundamentalForm_disk_coordinate_trace_eq_zero_of_tension_eq_zero_gen
      N gN g U hU hmetric z htension
  have hL : (∑ i : Fin 2,
      Bm (Complex.orthonormalBasisOneI i) (Complex.orthonormalBasisOneI i)) = 0 := by
    simp only [Fin.sum_univ_two, Complex.coe_orthonormalBasisOneI]
    exact hzero
  rw [hL] at hkey
  have hR : (∑ j : Fin 2, Bm (f j) (f j)) = coeff • ∑ i : Fin 2, II (bC i) (bC i) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hf j]
    change II (s • bC j) (s • bC j) = coeff • II (bC j) (bC j)
    have h1 : II (s • bC j) = s • II (bC j) := map_smul II s (bC j)
    rw [h1, _root_.smul_apply, map_smul, smul_smul, hss]
  rw [hR] at hkey
  have hsum : coeff • (∑ i : Fin 2, II (bC i) (bC i)) = 0 := hkey.symm
  change (∑ i : Fin 2, II (bC i) (bC i)) = 0
  exact (smul_eq_zero.mp hsum).resolve_left (ne_of_gt hcoeff)



end DifferentialGeometry.Geometry

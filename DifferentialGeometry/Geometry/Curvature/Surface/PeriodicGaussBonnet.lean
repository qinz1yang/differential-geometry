module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import DifferentialGeometry.Geometry.Curvature.Riemann.FiniteMetric
public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic

public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature.Surface

section Square

theorem sub_eq_zero_on_square_of_periodic_divergence {p q A B : ℝ × ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B)
    (hp : ∀ s t, HasDerivAt (fun t => p (s, t)) (A (s, t)) t)
    (hq : ∀ s t, HasDerivAt (fun s => q (s, t)) (B (s, t)) s)
    (hp1 : ∀ s, p (s, 1) = p (s, 0)) (hq1 : ∀ t, q (1, t) = q (0, t))
    (hnn : ∀ z, 0 ≤ A z - B z) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, A z - B z = 0 := by
  set ι : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hι
  have hint : ∀ F : ℝ × ℝ → ℝ, Continuous F → Integrable F (ι.prod ι) := by
    intro F hF
    rw [hι, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hAs : ∀ s, Continuous fun t => A (s, t) := fun s =>
    hA.comp (continuous_const.prodMk continuous_id)
  have hBs : ∀ s, Continuous fun t => B (s, t) := fun s =>
    hB.comp (continuous_const.prodMk continuous_id)
  have hBt : ∀ t, Continuous fun s => B (s, t) := fun t =>
    hB.comp (continuous_id.prodMk continuous_const)
  have hcA : ∀ s, ∫ t, A (s, t) ∂ι = 0 := by
    intro s
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hp s t)
      ((hAs s).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, hp1 s, sub_self] at h
    exact h
  have hcB : ∀ t, ∫ s, B (s, t) ∂ι = 0 := by
    intro t
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hq s t)
      ((hBt t).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le zero_le_one, hq1 t, sub_self] at h
    exact h
  have hsplit : ∀ s, ∫ t, (A (s, t) - B (s, t)) ∂ι = -∫ t, B (s, t) ∂ι := by
    intro s
    rw [integral_sub ((hAs s).integrableOn_Ioc) ((hBs s).integrableOn_Ioc), hcA s, zero_sub]
  have htot : ∫ z, (A z - B z) ∂(ι.prod ι) = 0 := by
    rw [integral_prod _ (hint (fun z => A z - B z) (hA.sub hB))]
    simp only [hsplit]
    rw [integral_neg, integral_integral_swap (f := fun s t => B (s, t)) (hint B hB)]
    simp only [hcB, integral_zero, neg_zero]
  have hae : (fun z => A z - B z) =ᵐ[ι.prod ι] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn (hint (fun z => A z - B z) (hA.sub hB))).mp htot
  rw [hι, Measure.prod_restrict, ← Measure.volume_eq_prod] at hae
  have hae' : (fun z => A z - B z) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self) hae
  have heq : EqOn (fun z => A z - B z) 0 (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq hae' (isOpen_Ioo.prod isOpen_Ioo) (hA.sub hB).continuousOn
      continuousOn_const
  have hcl := heq.closure (hA.sub hB) continuous_const
  rw [closure_prod_eq, closure_Ioo zero_ne_one] at hcl
  intro z hz
  exact hcl hz

theorem eq_zero_of_periodic_of_eq_zero_on_square {φ : ℝ × ℝ → ℝ}
    (h1 : ∀ s t, φ (s + 1, t) = φ (s, t)) (h2 : ∀ s t, φ (s, t + 1) = φ (s, t))
    (h0 : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, φ z = 0) (z : ℝ × ℝ) : φ z = 0 := by
  obtain ⟨s, t⟩ := z
  have hs : φ (s, t) = φ (Int.fract s, t) := by
    have hper : Function.Periodic (fun s => φ (s, t)) 1 := fun s => h1 s t
    have h := (hper.int_mul ⌊s⌋) (Int.fract s)
    simp only [mul_one, Int.fract_add_floor] at h
    exact h
  have ht : φ (Int.fract s, t) = φ (Int.fract s, Int.fract t) := by
    have hper : Function.Periodic (fun t => φ (Int.fract s, t)) 1 := fun t => h2 _ t
    have h := (hper.int_mul ⌊t⌋) (Int.fract t)
    simp only [mul_one, Int.fract_add_floor] at h
    exact h
  rw [hs, ht]
  exact h0 _ ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩

end Square

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasDerivAt_affine_line (y w : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => y + t • w) w t := by
  simpa using ((hasDerivAt_id t).smul_const w).const_add y

private theorem gram_eq_zero_of_not_linearIndependent {B : E →L[ℝ] E →L[ℝ] ℝ}
    {u v : E} (h : ¬LinearIndependent ℝ ![u, v]) : B u u * B v v - (B u v) ^ 2 = 0 := by
  by_cases hu : u = 0
  · subst hu
    simp
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, a • u = v := by
      simpa only [LinearIndependent.pair_iff' hu, not_forall, not_not] using h
    subst ha
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    ring

variable [FiniteDimensional ℝ E]

theorem coefficientSectional_eq_zero_of_periodic_of_nonneg (hE : Module.finrank ℝ E = 2)
    {b : E → E →L[ℝ] E →L[ℝ] ℝ} (hb : ContDiff ℝ 2 b) (hsymm : ∀ y u v, b y u v = b y v u)
    (hpos : ∀ y v, v ≠ 0 → 0 < b y v v) {v₁ v₂ : E} (hli : LinearIndependent ℝ ![v₁, v₂])
    (hper₁ : ∀ y, b (y + v₁) = b y) (hper₂ : ∀ y, b (y + v₂) = b y)
    (hK : ∀ y, 0 ≤ Coordinates.MetricJet.coefficientSectional b y v₁ v₂) :
    ∀ y u v, Coordinates.MetricJet.coefficientSectional b y u v = 0 := by
  have hPc := contDiff_surfaceConnectionP hb hsymm hpos hli
  have hQc := contDiff_surfaceConnectionQ hb hsymm hpos hli
  set P := surfaceConnectionP b v₁ v₂ with hPdef
  set Q := surfaceConnectionQ b v₁ v₂ with hQdef
  let L : ℝ × ℝ → E := fun z => z.1 • v₁ + z.2 • v₂
  have hL : Continuous L := (continuous_fst.smul continuous_const).add
    (continuous_snd.smul continuous_const)
  let A : ℝ × ℝ → ℝ := fun z => fderiv ℝ P (L z) v₂
  let B : ℝ × ℝ → ℝ := fun z => fderiv ℝ Q (L z) v₁
  have hA : Continuous A := ((hPc.continuous_fderiv (by norm_num)).comp hL).clm_apply continuous_const
  have hB : Continuous B := ((hQc.continuous_fderiv (by norm_num)).comp hL).clm_apply continuous_const
  have hp : ∀ s t, HasDerivAt (fun t => P (L (s, t))) (A (s, t)) t := by
    intro s t
    have hd : HasFDerivAt P (fderiv ℝ P (s • v₁ + t • v₂)) (s • v₁ + t • v₂) :=
      (hPc.differentiable (by norm_num) _).hasFDerivAt
    exact hd.comp_hasDerivAt t (hasDerivAt_affine_line (s • v₁) v₂ t)
  have hq : ∀ s t, HasDerivAt (fun s => Q (L (s, t))) (B (s, t)) s := by
    intro s t
    have hd : HasFDerivAt Q (fderiv ℝ Q (s • v₁ + t • v₂)) (t • v₂ + s • v₁) := by
      rw [add_comm (t • v₂)]
      exact (hQc.differentiable (by norm_num) _).hasFDerivAt
    have h := hd.comp_hasDerivAt s (hasDerivAt_affine_line (t • v₂) v₁ s)
    convert h using 1
    funext s
    simp only [Function.comp, L]
    rw [add_comm]
  have hp1 : ∀ s, P (L (s, 1)) = P (L (s, 0)) := by
    intro s
    simp only [L, one_smul, zero_smul, add_zero]
    exact surfaceConnectionP_add_period hper₂ v₁ v₂ (s • v₁)
  have hq1 : ∀ t, Q (L (1, t)) = Q (L (0, t)) := by
    intro t
    simp only [L, one_smul, zero_smul, zero_add]
    rw [add_comm]
    exact surfaceConnectionQ_add_period hper₁ v₁ v₂ (t • v₂)
  have hid : ∀ y, Coordinates.MetricJet.coefficientSectional b y v₁ v₂ * Real.sqrt (surfaceGramDet b v₁ v₂ y) =
      fderiv ℝ P y v₂ - fderiv ℝ Q y v₁ :=
    coefficientSectional_mul_sqrt_eq_fderiv_sub hE hb hsymm hpos hli
  have hnn : ∀ z, 0 ≤ A z - B z := fun z => by
    rw [← hid]
    exact mul_nonneg (hK _) (Real.sqrt_nonneg _)
  have hsq := sub_eq_zero_on_square_of_periodic_divergence (p := fun z => P (L z))
    (q := fun z => Q (L z)) hA hB hp hq hp1 hq1 hnn
  have hPp₁ := fderiv_eq_of_add_period P (surfaceConnectionP_add_period hper₁ v₁ v₂)
  have hPp₂ := fderiv_eq_of_add_period P (surfaceConnectionP_add_period hper₂ v₁ v₂)
  have hQp₁ := fderiv_eq_of_add_period Q (surfaceConnectionQ_add_period hper₁ v₁ v₂)
  have hQp₂ := fderiv_eq_of_add_period Q (surfaceConnectionQ_add_period hper₂ v₁ v₂)
  have hL1 : ∀ s t, L (s + 1, t) = L (s, t) + v₁ := fun s t => by
    simp only [L, add_smul, one_smul]
    abel
  have hL2 : ∀ s t, L (s, t + 1) = L (s, t) + v₂ := fun s t => by
    simp only [L, add_smul, one_smul]
    abel
  have hzero : ∀ z, A z - B z = 0 := eq_zero_of_periodic_of_eq_zero_on_square
    (φ := fun z => A z - B z)
    (fun s t => by simp only [A, B, hL1, hPp₁, hQp₁])
    (fun s t => by simp only [A, B, hL2, hPp₂, hQp₂]) hsq
  have h0 : ∀ y, Coordinates.MetricJet.coefficientSectional b y v₁ v₂ = 0 := by
    intro y
    obtain ⟨s, t, rfl⟩ := exists_smul_add_smul_eq_of_finrank_eq_two hE hli y
    have hW := Real.sqrt_pos.mpr (surfaceGramDet_pos hsymm hpos hli (s • v₁ + t • v₂))
    have h := hid (s • v₁ + t • v₂)
    have hz := hzero (s, t)
    simp only [A, B, L] at hz
    rw [hz] at h
    exact (mul_eq_zero.mp h).resolve_right hW.ne'
  intro y u v
  by_cases huv : LinearIndependent ℝ ![u, v]
  · have htop : ∀ {x₁ x₂ : E}, LinearIndependent ℝ ![x₁, x₂] →
        Submodule.span ℝ ({x₁, x₂} : Set E) = ⊤ := fun h => by
      rw [← Matrix.range_cons_cons_empty]
      exact h.span_eq_top_of_card_eq_finrank' (by simp [hE])
    rw [Coordinates.MetricJet.coefficientSectional_eq_of_span_eq hb.contDiffAt (Eventually.of_forall hsymm)
      ((b y).isCoercive_of_posDef (hpos y)) huv ((htop huv).trans (htop hli).symm)]
    exact h0 y
  · rw [Coordinates.MetricJet.coefficientSectional_def, gram_eq_zero_of_not_linearIndependent huv, div_zero]

end Kernel

end DifferentialGeometry.Geometry.Curvature.Surface

namespace Bundle.ContMDiffRiemannianMetric

open Bundle Set Filter Function
open scoped Manifold

section Cover

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 3 M] {n : ℕ∞ω}

theorem sectionalCurvature_comp_eq_coefficientSectional
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    {m : ℕ∞ω} (hm : (3 : ℕ∞ω) ≤ m) {f : E → M} {y : E}
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) I m f y) (v w : E) :
    k.sectionalCurvature (f y) (mfderiv 𝓘(ℝ, E) I f y v) (mfderiv 𝓘(ℝ, E) I f y w) =
      DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional
        (fun z => (by exact k.inner (f z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
          (E' := E) (F' := E) (E'' := E) (F'' := E)
          (by exact mfderiv 𝓘(ℝ, E) I f z : E →L[ℝ] E)
          (by exact mfderiv 𝓘(ℝ, E) I f z : E →L[ℝ] E)) y v w := by
  have hm0 : m ≠ 0 := fun h => by
    rw [h] at hm
    exact absurd hm (by decide)
  let Ψ := hf.localInverse
  let e : PartialDiffeomorph I 𝓘(ℝ, E) M E 3 := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ofLE Ψ hm
  have hes : ∀ z, e.symm z = Ψ.symm z := fun _ => rfl
  have hp : f y ∈ e.source := hf.localInverse_mem_source
  have hey : e (f y) = y := hf.localInverse_left_inv hf.localInverse_mem_target
  have hsymm_eq : ∀ z ∈ Ψ.target, e.symm z = f z := by
    intro z hz
    have hz' : Ψ.symm z ∈ Ψ.source := Ψ.map_target hz
    have h1 : Ψ (Ψ.symm z) = z := Ψ.right_inv hz
    have h2 := hf.localInverse_right_inv hz'
    rw [h1] at h2
    rw [hes]
    exact h2.symm
  have hnhds : Ψ.target ∈ 𝓝 y := Ψ.open_target.mem_nhds hf.localInverse_mem_target
  have hcoef : (fun z => (by exact k.inner (e.symm z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (E' := E) (F' := E) (E'' := E) (F'' := E)
        (by exact mfderiv 𝓘(ℝ, E) I e.symm z : E →L[ℝ] E)
        (by exact mfderiv 𝓘(ℝ, E) I e.symm z : E →L[ℝ] E)) =ᶠ[𝓝 y]
      (fun z => (by exact k.inner (f z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
        (E' := E) (F' := E) (E'' := E) (F'' := E)
        (by exact mfderiv 𝓘(ℝ, E) I f z : E →L[ℝ] E)
        (by exact mfderiv 𝓘(ℝ, E) I f z : E →L[ℝ] E)) := by
    filter_upwards [hnhds] with z hz
    have hev : (fun z => e.symm z) =ᶠ[𝓝 z] f :=
      Filter.eventuallyEq_of_mem (Ψ.open_target.mem_nhds hz) fun z' hz' => hsymm_eq z' hz'
    have hd : mfderiv 𝓘(ℝ, E) I e.symm z = mfderiv 𝓘(ℝ, E) I f z := hev.mfderiv_eq
    rw [hd, hsymm_eq z hz]
  have hinv : ∀ u : E, mfderiv I 𝓘(ℝ, E) e (f y) (mfderiv 𝓘(ℝ, E) I f y u) = u := by
    intro u
    have hcomp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Ψ ∘ f) y =
        (mfderiv I 𝓘(ℝ, E) Ψ (f y)).comp (mfderiv 𝓘(ℝ, E) I f y) :=
      mfderiv_comp y (hf.mdifferentiableAt_localInverse hm0) (hf.mdifferentiableAt hm0)
    have hid : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Ψ ∘ f) y = ContinuousLinearMap.id ℝ E := by
      rw [hf.localInverse_eventuallyEq_left.mfderiv_eq]
      exact mfderiv_id
    have h := congrArg (fun L : E →L[ℝ] E => L u) (hcomp.symm.trans hid)
    exact h
  rw [sectionalCurvature_eq_coefficientSectional k hn e hp, hinv v, hinv w]
  rw [show e (f y) = y from hey]
  exact DifferentialGeometry.Geometry.Curvature.Surface.coefficientSectional_congr_of_eventuallyEq' hcoef v w

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I 3 M] in
private theorem mfderiv_add_period {f : E → M} (hf : ContMDiff 𝓘(ℝ, E) I 1 f) {w : E}
    (hper : ∀ y, f (y + w) = f y) (y : E) :
    mfderiv 𝓘(ℝ, E) I f (y + w) = mfderiv 𝓘(ℝ, E) I f y := by
  have htr : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z : E => z + w) y = ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id y).add_const w).fderiv
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := I)
    (f := fun z : E => z + w) (g := f) y (hf.mdifferentiable (by norm_num) (y + w))
    ((contDiff_id.add contDiff_const : ContDiff ℝ 1 (fun z : E => z + w)).contMDiff.mdifferentiable
      (by norm_num) y)
  have hfun : (f ∘ fun z : E => z + w) = f := funext hper
  rw [hfun, htr] at hcomp
  exact hcomp.symm

theorem sectionalCurvature_eq_zero_of_periodic_cover (hE : Module.finrank ℝ E = 2)
    (k : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _)) (hn : (2 : ℕ∞ω) ≤ n)
    {cov : E → M} (hcov : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ cov) (hsurj : Surjective cov)
    {v₁ v₂ : E} (hli : LinearIndependent ℝ ![v₁, v₂]) (hper₁ : ∀ y, cov (y + v₁) = cov y)
    (hper₂ : ∀ y, cov (y + v₂) = cov y) (hK : ∀ x v w, 0 ≤ k.sectionalCurvature x v w) :
    ∀ x v w, k.sectionalCurvature x v w = 0 := by
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := fun z =>
    (by exact k.inner (cov z) : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp
    (E' := E) (F' := E) (E'' := E) (F'' := E)
    (by exact mfderiv 𝓘(ℝ, E) I cov z : E →L[ℝ] E) (by exact mfderiv 𝓘(ℝ, E) I cov z : E →L[ℝ] E)
  have hF : ∀ y v w, k.sectionalCurvature (cov y) (mfderiv 𝓘(ℝ, E) I cov y v)
      (mfderiv 𝓘(ℝ, E) I cov y w) = DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional B y v w :=
    fun y v w => sectionalCurvature_comp_eq_coefficientSectional k hn (by decide) (hcov y) v w
  have hsmooth : ContMDiff 𝓘(ℝ, E) I ∞ cov := hcov.contMDiff
  have hB : ContDiff ℝ 2 B := contDiffOn_univ.mp
    (contDiffOn_pullback_inner k hn (by decide : (2 : ℕ∞ω) + 1 ≤ ∞) isOpen_univ
      hsmooth.contMDiffOn)
  have hinj : ∀ y, Injective (mfderiv 𝓘(ℝ, E) I cov y) := fun y =>
    ((hcov y).mfderivToContinuousLinearEquiv (by decide)).injective
  have hsymm : ∀ y u v, B y u v = B y v u := fun y u v => k.symm (cov y) _ _
  have hpos : ∀ y v, v ≠ 0 → 0 < B y v v := fun y v hv =>
    k.pos (cov y) _ (fun h => hv (hinj y (h.trans (map_zero _).symm)))
  let G : M → (E →L[ℝ] E) → (E →L[ℝ] E →L[ℝ] ℝ) := fun p D =>
    (by exact k.inner p : E →L[ℝ] E →L[ℝ] ℝ).bilinearComp (E' := E) (F' := E) (E'' := E) (F'' := E)
      D D
  have hper : ∀ {w : E}, (∀ y, cov (y + w) = cov y) → ∀ y, B (y + w) = B y := by
    intro w hw y
    have h2 : (mfderiv 𝓘(ℝ, E) I cov (y + w) : E →L[ℝ] E) =
        (mfderiv 𝓘(ℝ, E) I cov y : E →L[ℝ] E) :=
      mfderiv_add_period (hsmooth.of_le (by decide)) hw y
    change G (cov (y + w)) (mfderiv 𝓘(ℝ, E) I cov (y + w)) = G (cov y) (mfderiv 𝓘(ℝ, E) I cov y)
    exact congrArg₂ G (hw y) h2
  have hK' : ∀ y, 0 ≤ DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.coefficientSectional B y v₁ v₂ := fun y => by
    have h := hK (cov y) (mfderiv 𝓘(ℝ, E) I cov y v₁) (mfderiv 𝓘(ℝ, E) I cov y v₂)
    exact le_of_le_of_eq h (hF y v₁ v₂)
  have h0 := DifferentialGeometry.Geometry.Curvature.Surface.coefficientSectional_eq_zero_of_periodic_of_nonneg hE hB
    hsymm hpos hli (hper hper₁) (hper hper₂) hK'
  intro x v w
  obtain ⟨y, rfl⟩ := hsurj x
  let L := (hcov y).mfderivToContinuousLinearEquiv (by decide)
  have hv : mfderiv 𝓘(ℝ, E) I cov y (L.symm v) = v := L.apply_symm_apply v
  have hw : mfderiv 𝓘(ℝ, E) I cov y (L.symm w) = w := L.apply_symm_apply w
  have h := hF y (L.symm v) (L.symm w)
  rw [hv, hw] at h
  rw [h]
  exact h0 y _ _

end Cover

end Bundle.ContMDiffRiemannianMetric

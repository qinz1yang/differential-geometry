module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import DifferentialGeometry.Analysis.Calculus.Compactness.Lipschitz
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.PeriodicJet
public import DifferentialGeometry.Analysis.Parabolic.Euclidean.Uniqueness
public import DifferentialGeometry.Geometry.Geodesic.Chart.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ChristoffelContraction
public import DifferentialGeometry.Geometry.Submanifold.SecondFundamentalForm.RetractionResidual

@[expose] public section
section

open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.Euclidean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem deriv_comp_sub_second_deriv_eq
    {u : ℝ → ℝ → E} {Φ : E → F} {x t a : ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t) :
    deriv (fun s => Φ (u x s)) t - a • deriv (deriv (fun y => Φ (u y t))) x =
      fderiv ℝ Φ (u x t)
        (deriv (fun s => u x s) t - a • deriv (deriv (fun y => u y t)) x) -
      a • fderiv ℝ (fderiv ℝ Φ) (u x t)
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) := by
  have hc := iteratedDeriv_vcomp_two (f := fun y => u y t) (x := x) hΦ hx
  simp only [iteratedDeriv_eq_iterate, Function.iterate_succ_apply,
    Function.iterate_zero_apply, iteratedFDeriv_two_apply] at hc
  have hd := ((hΦ.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    ht.hasDerivAt).deriv
  change deriv (Φ ∘ fun s => u x s) t = _ at hd
  change deriv (Φ ∘ fun s => u x s) t - a • deriv (deriv (Φ ∘ fun y => u y t)) x = _
  rw [hd, hc, map_sub, map_smul, smul_add]
  abel

end DifferentialGeometry.Analysis.Parabolic.Euclidean
end

section

open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

end DifferentialGeometry.Analysis.Parabolic

open scoped ContDiff
namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normal_defect_parabolic_residual
    {u : ℝ → ℝ → E} {P : E → E} {a : ℝ} {x t : ℝ}
    (hP : ContDiffAt ℝ 2 P (u x t))
    (hx : ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : DifferentiableAt ℝ (fun s => u x s) t)
    :
    deriv (fun s => (u x s - P (u x s))) t -
        a • deriv (deriv (fun y => u y t - P (u y t))) x =
      (deriv (fun s => u x s) t -
        a • deriv (deriv (fun y => u y t)) x) -
      (fderiv ℝ P (u x t))
        (deriv (fun s => u x s) t -
          a • deriv (deriv (fun y => u y t)) x) +
      a • (fderiv ℝ (fderiv ℝ P) (u x t))
        (deriv (fun y => u y t) x) (deriv (fun y => u y t) x) := by
  have h := _root_.DifferentialGeometry.Analysis.Parabolic.Euclidean.deriv_comp_sub_second_deriv_eq
    (u := u) (Φ := fun y => y - P y) (x := x) (t := t) (a := a)
    (contDiffAt_id.sub hP) hx ht
  have hP1 : DifferentiableAt ℝ (fderiv ℝ P) (u x t) :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfirst : ∀ z, fderiv ℝ (fun y => y - P y) (u x t) z =
      z - fderiv ℝ P (u x t) z := by
    intro z
    change fderiv ℝ (id - P) (u x t) z = _
    rw [fderiv_sub differentiableAt_id (hP.differentiableAt (by norm_num)),
      fderiv_id]
    rfl
  have hev : fderiv ℝ (fun y => y - P y) =ᶠ[nhds (u x t)]
      fun y => ContinuousLinearMap.id ℝ E - fderiv ℝ P y := by
    filter_upwards [hP.eventually (by norm_num)] with y hy
    change fderiv ℝ (id - P) y = _
    rw [fderiv_sub differentiableAt_id (hy.differentiableAt (by norm_num)),
      fderiv_id]
  have hsecond : fderiv ℝ (fderiv ℝ (fun y => y - P y)) (u x t) =
      - fderiv ℝ (fderiv ℝ P) (u x t) := by
    rw [hev.fderiv_eq]
    change fderiv ℝ ((fun _ : E => ContinuousLinearMap.id ℝ E) - fderiv ℝ P) (u x t) = _
    rw [fderiv_sub (differentiableAt_const _) hP1,
      show (fun x : E => ContinuousLinearMap.id ℝ E) =
        Function.const E (ContinuousLinearMap.id ℝ E) from rfl,
      fderiv_const]
    simp
  rw [h, hfirst, hsecond]
  simp only [neg_apply]
  module

end DifferentialGeometry.Analysis.Parabolic
end

section

open Set
open scoped ContDiff NNReal

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def retractionParabolicResidual
    (P : E → E) (A : ℝ × E × E → E) (a : ℝ × E × E → ℝ)
    (q : ℝ × E × E) : E :=
  A q - fderiv ℝ P q.2.1 (A q) +
    a q • fderiv ℝ (fderiv ℝ P) q.2.1 q.2.2 q.2.2

theorem contDiffOn_retractionParabolicResidual
    {P : E → E} {A : ℝ × E × E → E} {a : ℝ × E × E → ℝ}
    {U : Set (ℝ × E × E)} {V : Set E}
    (hV : IsOpen V) (hP : ContDiffOn ℝ 3 P V)
    (hA : ContDiffOn ℝ 1 A U) (ha : ContDiffOn ℝ 1 a U)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V) :
    ContDiffOn ℝ 1 (retractionParabolicResidual P A a) U := by
  have hz : ContDiffOn ℝ 1 (fun q : ℝ × E × E => q.2.1) U :=
    contDiff_fst.comp contDiff_snd |>.contDiffOn
  have hw : ContDiffOn ℝ 1 (fun q : ℝ × E × E => q.2.2) U :=
    contDiff_snd.comp contDiff_snd |>.contDiffOn
  have hDP := hP.fderiv_of_isOpen hV (m := 2) (by norm_num)
  have hDDP := hDP.fderiv_of_isOpen hV (m := 1) (by norm_num)
  exact hA.sub (((hDP.of_le (by norm_num)).comp hz hUV).clm_apply hA) |>.add
    (ha.smul (((hDDP.comp hz hUV).clm_apply hw).clm_apply hw))

theorem exists_retractionParabolicResidual_bound
    {P : E → E} {A : ℝ × E × E → E} {a : ℝ × E × E → ℝ}
    {U K : Set (ℝ × E × E)} {V : Set E}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ 3 P V) (hA : ContDiffOn ℝ 1 A U) (ha : ContDiffOn ℝ 1 a U)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V)
    (hPU : ∀ q ∈ K, (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) ∈ U)
    (hzero : ∀ q ∈ K,
      retractionParabolicResidual P A a (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) = 0) :
    ∃ L : ℝ≥0, ∀ q ∈ K, ‖retractionParabolicResidual P A a q‖ ≤
      L * (‖q.2.1 - P q.2.1‖ + ‖q.2.2 - fderiv ℝ P q.2.1 q.2.2‖) := by
  obtain ⟨L, hL⟩ := ContDiffOn.exists_norm_le_mul_sum_of_fderiv_comp_eq_zero
    (contDiffOn_retractionParabolicResidual hV hP hA ha hUV) hU hV hK hKU
      (fun q hq => hUV q (hKU hq)) (hP.of_le (by norm_num)) hPU
  exact ⟨L, fun q hq => hL q hq (hzero q hq)⟩

end DifferentialGeometry.Analysis.Parabolic
end

section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem periodic_comp_eq_of_parabolic_residual_bound
    {u : ℝ → ℝ → E} {P : E → E} {a : ℝ → ℝ → ℝ} {δ L s v : ℝ}
    (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hPcont : ContinuousOn P ((Function.uncurry u) '' (Icc 0 1 ×ˢ Icc s v)))
    (hinit : ∀ x, P (u x s) = u x s)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hP : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 P (u x t))
    (ha : ∀ x t, t ∈ Ioo s v → δ ≤ a x t)
    (hres : ∀ x t, t ∈ Ioo s v →
      ‖(deriv (fun τ => u x τ) t - a x t • deriv (deriv (fun y => u y t)) x) -
        fderiv ℝ P (u x t)
          (deriv (fun τ => u x τ) t - a x t • deriv (deriv (fun y => u y t)) x) +
        a x t • fderiv ℝ (fderiv ℝ P) (u x t)
          (deriv (fun y => u y t) x) (deriv (fun y => u y t) x)‖ ≤
        L * (‖u x t - P (u x t)‖ +
          ‖deriv (fun y => u y t) x - fderiv ℝ P (u x t) (deriv (fun y => u y t) x)‖)) :
    ∀ x t, t ∈ Icc s v → P (u x t) = u x t := by
  have hz := periodic_eq_zero_of_parabolic_residual_bound
    (u := fun x t => u x t - P (u x t)) (a := a) (L := L) hsv hδ
    (fun x t => by rw [hper]) (hcont.sub (hPcont.comp hcont (mapsTo_image _ _)))
    (fun x => sub_eq_zero.mpr (hinit x).symm)
    (fun x t ht' => (hx x t ht').sub ((hP x t ht').comp x (hx x t ht')))
    (fun x t ht' => (ht x t ht').sub
      ((hP x t ht').differentiableAt (by norm_num) |>.comp t (ht x t ht')))
    ha ?_
  · intro x t ht'
    exact (sub_eq_zero.mp (hz x t ht')).symm
  · intro x t ht'
    rw [normal_defect_parabolic_residual (hP x t ht') (hx x t ht') (ht x t ht')]
    have hdx := (hx x t ht').differentiableAt (by norm_num)
    have hcomp := ((hP x t ht').differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x
      hdx.hasDerivAt
    have hdiff : DifferentiableAt ℝ (fun y => P (u y t)) x := hcomp.differentiableAt
    rw [deriv_fun_sub hdx hdiff]
    change HasDerivAt (fun y => P (u y t)) _ x at hcomp
    rw [hcomp.deriv]
    exact hres x t ht'

theorem periodic_comp_eq_of_retractionParabolicResidual_eq_zero
    {u : ℝ → ℝ → E} {P : E → E}
    {A : ℝ × E × E → E} {a : ℝ × E × E → ℝ}
    {U K : Set (ℝ × E × E)} {V : Set E} {δ s v : ℝ}
    (hsv : s < v) (hδ : 0 < δ)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ 3 P V) (hA : ContDiffOn ℝ 1 A U) (ha : ContDiffOn ℝ 1 a U)
    (hUV : ∀ q ∈ U, q.2.1 ∈ V)
    (hPU : ∀ q ∈ K, (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) ∈ U)
    (hzero : ∀ q ∈ K,
      retractionParabolicResidual P A a (q.1, P q.2.1, fderiv ℝ P q.2.1 q.2.2) = 0)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (himage : ∀ x t, t ∈ Icc s v → u x t ∈ V)
    (hinit : ∀ x, P (u x s) = u x s)
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hjet : ∀ x t, t ∈ Ioo s v → (t, u x t, deriv (fun y => u y t) x) ∈ K)
    (hell : ∀ q ∈ K, δ ≤ a q)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        A (t, u x t, deriv (fun y => u y t) x)) :
    ∀ x t, t ∈ Icc s v → P (u x t) = u x t := by
  obtain ⟨L, hL⟩ := exists_retractionParabolicResidual_bound
    hU hV hK hKU hP hA ha hUV hPU hzero
  apply periodic_comp_eq_of_parabolic_residual_bound (L := L) hsv hδ hper hcont
  · apply hP.continuousOn.mono
    rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
    exact himage x t hxt.2
  · exact hinit
  · exact hx
  · exact ht
  · intro x t ht'
    exact (hP.contDiffAt (hV.mem_nhds (himage x t ⟨ht'.1.le, ht'.2.le⟩))).of_le
      (by norm_num)
  · intro x t ht'
    exact hell _ (hjet x t ht')
  · intro x t ht'
    rw [heq x t ht']
    exact hL _ (hjet x t ht')

end DifferentialGeometry.Analysis.Parabolic
end


noncomputable section
open Set
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Geodesic.Equation

section

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem retractionParabolicResidual_christoffel_eq_zero
    (g : SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O) (t : ℝ)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    (hgeo : hasVanishingSecondFundamentalFormAlongCurves g (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x) {z : F}
    (hr : MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffAt ℝ 2 (fun y => (e (r y) : F)) (e (r z) : F)) (v : F)
    (a : ℝ × F × F → ℝ) :
    retractionParabolicResidual (fun y => (e (r y) : F))
      (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a
      (t, (e (r z) : F), fderiv ℝ (fun y => (e (r y) : F)) z v) = 0 := by
  have h := retraction_christoffel_residual_fderiv_eq_zero_open g (G t) he hgeo
    hleft hr hP v
  dsimp only at h
  rw [Geodesic.Chart.chartChristoffelContraction_opens_basepoint_eq O (G t) (e (r z)) α] at h
  unfold retractionParabolicResidual
  simp only [map_smul]
  rw [← smul_sub, ← smul_add, h, smul_zero]

theorem exists_retractionParabolicResidual_christoffel_bound_on_open_set
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U K : Set (ℝ × F × F)}
    (hU : IsOpen U) (hV : IsOpen V)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    (hr : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V)
    (hΓ : ContDiffOn ℝ 1
      (fun q : ℝ × F × F => chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) U)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  have hzero : ∀ q ∈ K,
      retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a
        (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) = 0 := by
    intro q hq
    exact retractionParabolicResidual_christoffel_eq_zero (g q.1) G α q.1 he
      (hgeo q.1 (hUJV (hKU hq)).1) hleft (hr _ (hUJV (hKU hq)).2.1)
      ((hP.contDiffAt (hV.mem_nhds (hUJV (hPU q hq)).2.1)).of_le (by norm_num)) q.2.2 a
  exact exists_retractionParabolicResidual_bound hU hV hK hKU hP (ha.smul hΓ) ha
    (fun q hq => (hUJV hq).2.1) hPU hzero

theorem exists_retractionParabolicResidual_christoffel_bound
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {K : Set (ℝ × F × F)}
    (hJ : IsOpen J) (hV : IsOpen V)
    (hK : IsCompact K) (hKU : K ⊆ J ×ˢ V ×ˢ univ)
    (hr : ∀ z ∈ V, MDifferentiableAt 𝓘(ℝ, F) I r z)
    (hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V)
    (hΓ : ContDiffOn ℝ 1
      (fun q : ℝ × F × F => chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1)
      (J ×ˢ V ×ˢ univ))
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  exact exists_retractionParabolicResidual_christoffel_bound_on_open_set g G α he hgeo hleft
    (hJ.prod (hV.prod isOpen_univ)) hV hK hKU Subset.rfl hr hP hΓ ha
    (fun q hq => ⟨(hKU hq).1, heV (mem_range_self _), mem_univ _⟩)

theorem exists_retractionParabolicResidual_christoffel_bound_on_open_set_of_metricFamilySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U K : Set (ℝ × F × F)}
    (hU : IsOpen U) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  have hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V :=
    (((contMDiff_subtype_val.comp he).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hr).contDiffOn
  exact exists_retractionParabolicResidual_christoffel_bound_on_open_set g G α he hgeo hleft
    hU hV hK hKU hUJV
    (fun z hz => (hr.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)) hP
    (((hG.chartChristoffelContraction_opens_joint_contDiffOn α hJD hVO).of_le (by simp)).mono hUJV)
    ha hPU

theorem exists_retractionParabolicResidual_christoffel_bound_of_metricFamilySmoothOn
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {K : Set (ℝ × F × F)}
    (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V) :
    ∃ L : ℝ≥0, ∀ q ∈ K,
      ‖retractionParabolicResidual (fun y => (e (r y) : F))
        (fun q => a q • chartChristoffelContraction (G q.1) α q.2.2 q.2.2 q.2.1) a q‖ ≤
        L * (‖q.2.1 - (e (r q.2.1) : F)‖ +
          ‖q.2.2 - fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2‖) := by
  exact exists_retractionParabolicResidual_christoffel_bound_on_open_set_of_metricFamilySmoothOn
    g G α hG he hgeo hleft (hJ.prod (hV.prod isOpen_univ)) hJD hV hVO hK hKU Subset.rfl
    hr ha (fun q hq => ⟨(hKU hq).1, heV (mem_range_self _), mem_univ _⟩)

end

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem periodic_mem_range_of_christoffel_parabolic_equation_on_open_set
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U K : Set (ℝ × F × F)}
    (hU : IsOpen U) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U)
    (hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hjet : ∀ x t, t ∈ Icc s v → (t, u x t, deriv (fun y => u y t) x) ∈ K)
    (hell : ∀ q ∈ K, δ ≤ a q)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  obtain ⟨L, hL⟩ := exists_retractionParabolicResidual_christoffel_bound_on_open_set_of_metricFamilySmoothOn
    g G α hG he hgeo hleft hU hJD hV hVO hK hKU hUJV hr ha hPU
  have hP : ContDiffOn ℝ 3 (fun y => (e (r y) : F)) V :=
    (((contMDiff_subtype_val.comp he).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hr).contDiffOn
  have hfix := periodic_comp_eq_of_parabolic_residual_bound
    (P := fun y => (e (r y) : F))
    (a := fun x t => a (t, u x t, deriv (fun y => u y t) x))
    (L := L) hsv hδ hper hcont
    (hP.continuousOn.mono (by
      rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      exact (hUJV (hKU (hjet x t hxt.2))).2.1))
    (fun x => by obtain ⟨y, hy⟩ := hinit x; rw [← hy, hleft]) hx ht
    (fun x t ht' => (hP.contDiffAt
      (hV.mem_nhds (hUJV (hKU (hjet x t ⟨ht'.1.le, ht'.2.le⟩))).2.1)).of_le (by norm_num))
    (fun x t ht' => hell _ (hjet x t ⟨ht'.1.le, ht'.2.le⟩)) (by
      intro x t ht'
      rw [heq x t ht']
      exact hL _ (hjet x t ⟨ht'.1.le, ht'.2.le⟩))
  intro x t ht'
  exact ⟨r (u x t), hfix x t ht'⟩

theorem periodic_mem_range_of_christoffel_parabolic_equation
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {K : Set (ℝ × F × F)}
    (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hK : IsCompact K) (hKU : K ⊆ J ×ˢ V ×ˢ univ)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hjet : ∀ x t, t ∈ Icc s v → (t, u x t, deriv (fun y => u y t) x) ∈ K)
    (hell : ∀ q ∈ K, δ ≤ a q)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  exact periodic_mem_range_of_christoffel_parabolic_equation_on_open_set g G α hG he hgeo hleft
    (hJ.prod (hV.prod isOpen_univ)) hJD hV hVO hK hKU Subset.rfl hr ha
    (fun q hq => ⟨(hKU hq).1, heV (mem_range_self _), mem_univ _⟩)
    hsv hδ hper hcont hinit hx ht hjet hell heq

theorem periodic_mem_range_of_christoffel_parabolic_equation_on_open_set_of_continuous_deriv
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} {U : Set (ℝ × F × F)}
    (hU : IsOpen U) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a U) (hUJV : U ⊆ J ×ˢ V ×ˢ univ)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v))
    (hjetU : ∀ x t, t ∈ Icc s v → (t, u x t, deriv (fun y => u y t) x) ∈ U)
    (hprojectedJetU : ∀ x t, t ∈ Icc s v →
      (t, (e (r (u x t)) : F),
        fderiv ℝ (fun y => (e (r y) : F)) (u x t) (deriv (fun y => u y t) x)) ∈ U)
    (hell : ∀ x t, t ∈ Icc s v → δ ≤ a (t, u x t, deriv (fun y => u y t) x))
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  let K : Set (ℝ × F × F) :=
    (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ U := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hjetU x t hxt.2
  have hPU : ∀ q ∈ K,
      (q.1, (e (r q.2.1) : F), fderiv ℝ (fun y => (e (r y) : F)) q.2.1 q.2.2) ∈ U := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hprojectedJetU x t hxt.2
  apply periodic_mem_range_of_christoffel_parabolic_equation_on_open_set g G α hG he hgeo hleft
    hU hJD hV hVO hK hKU hUJV hr ha hPU hsv hδ hper hcont hinit hx ht
  · intro x t ht'
    exact ⟨(x,t), ⟨mem_univ x, ht'⟩, rfl⟩
  · rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hell x t hxt.2
  · exact heq

theorem periodic_mem_range_of_christoffel_parabolic_equation_of_continuous_deriv
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F}
    (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V)
    {a : ℝ × F × F → ℝ} (ha : ContDiffOn ℝ 1 a (J ×ˢ V ×ˢ univ))
    (heV : range (fun x => (e x : F)) ⊆ V)
    {u : ℝ → ℝ → F} {s v δ : ℝ} (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v))
    (hwindow : Icc s v ⊆ J) (himage : ∀ x t, t ∈ Icc s v → u x t ∈ V)
    (hell : ∀ x t, t ∈ Icc s v → δ ≤ a (t, u x t, deriv (fun y => u y t) x))
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t -
          a (t, u x t, deriv (fun y => u y t) x) • deriv (deriv (fun y => u y t)) x =
        a (t, u x t, deriv (fun y => u y t) x) •
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t)) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  let K : Set (ℝ × F × F) :=
    (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ J ×ˢ V ×ˢ univ := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact ⟨hwindow hxt.2, himage x t hxt.2, mem_univ _⟩
  apply periodic_mem_range_of_christoffel_parabolic_equation g G α hG he hgeo hleft
    hJ hJD hV hVO hK hKU hr ha heV hsv hδ hper hcont hinit hx ht
  · intro x t ht'
    exact ⟨(x,t), ⟨mem_univ x, ht'⟩, rfl⟩
  · rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact hell x t hxt.2
  · exact heq

end DifferentialGeometry.Analysis.Parabolic

noncomputable section
open Set
open scoped ContDiff Manifold NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Geodesic.Equation

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem periodic_mem_range_of_scaled_christoffel_equation
    (g : ℝ → SmoothRiemannianMetric I M) {O : TopologicalSpace.Opens F}
    (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) O) (α : O)
    {D : TimeInterval.RealTimeInterval} (hG : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn D G)
    {e : M → O} (he : ContMDiff I 𝓘(ℝ, F) ∞ e)
    {J : Set ℝ} (hgeo : ∀ t ∈ J, hasVanishingSecondFundamentalFormAlongCurves (g t) (G t) e)
    {r : F → M} (hleft : ∀ x, r (e x) = x)
    {V : Set F} (hJ : IsOpen J) (hJD : J ⊆ D.regular) (hV : IsOpen V) (hVO : V ⊆ O)
    (hr : ContMDiffOn 𝓘(ℝ, F) I 3 r V) (heV : range (fun x => (e x : F)) ⊆ V)
    {u : ℝ → ℝ → F} {a : ℝ → ℝ → ℝ} {s v δ : ℝ} (A : ℝ≥0)
    (hsv : s < v) (hδ : 0 < δ)
    (hper : ∀ x t, u (x + 1) t = u x t)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, u x s ∈ range (fun y => (e y : F)))
    (hx : ∀ x t, t ∈ Ioo s v → ContDiffAt ℝ 2 (fun y => u y t) x)
    (ht : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => u x τ) t)
    (hDu : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => u y p.2) p.1)
      (Icc 0 1 ×ˢ Icc s v))
    (hwindow : Icc s v ⊆ J) (himage : ∀ x t, t ∈ Icc s v → u x t ∈ V)
    (hell : ∀ x t, t ∈ Ioo s v → δ ≤ a x t)
    (hbound : ∀ x t, t ∈ Ioo s v → a x t ≤ A)
    (heq : ∀ x t, t ∈ Ioo s v →
      deriv (fun τ => u x τ) t = a x t •
        (deriv (deriv (fun y => u y t)) x +
          chartChristoffelContraction (G t) α (deriv (fun y => u y t) x)
            (deriv (fun y => u y t) x) (u x t))) :
    ∀ x t, t ∈ Icc s v → u x t ∈ range (fun y => (e y : F)) := by
  let P := fun y => (e (r y) : F)
  let K : Set (ℝ × F × F) :=
    (fun p : ℝ × ℝ => (p.2, u p.1 p.2, deriv (fun y => u y p.2) p.1)) ''
      (univ ×ˢ Icc s v)
  have hK : IsCompact K := isCompact_image_firstJet_of_periodic hper hcont hDu
  have hKU : K ⊆ J ×ˢ V ×ˢ univ := by
    rintro q ⟨⟨x, t⟩, hxt, rfl⟩
    exact ⟨hwindow hxt.2, himage x t hxt.2, mem_univ _⟩
  obtain ⟨L, hL⟩ := exists_retractionParabolicResidual_christoffel_bound_of_metricFamilySmoothOn
    g G α hG he hgeo hleft hJ hJD hV hVO hK hKU hr
    (a := fun _ => (1 : ℝ)) contDiffOn_const heV
  have hP : ContDiffOn ℝ 3 P V :=
    (((contMDiff_subtype_val.comp he).of_le (by decide : (3 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hr).contDiffOn
  have hfix := periodic_comp_eq_of_parabolic_residual_bound
    (P := P) (a := a) (L := (A : ℝ) * L) hsv hδ hper hcont
    (hP.continuousOn.mono (by
      rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      exact himage x t hxt.2))
    (fun x => by obtain ⟨y, hy⟩ := hinit x; change (e (r (u x s)) : F) = _; rw [← hy, hleft])
    hx ht (fun x t ht' => (hP.contDiffAt
      (hV.mem_nhds (himage x t ⟨ht'.1.le, ht'.2.le⟩))).of_le (by norm_num)) hell (by
      intro x t ht'
      let p := deriv (fun y => u y t) x
      let Γ := chartChristoffelContraction (G t) α p p (u x t)
      have hres := hL (t, u x t, p) ⟨(x, t), ⟨mem_univ _, ht'.1.le, ht'.2.le⟩, rfl⟩
      simp only [retractionParabolicResidual, one_smul] at hres
      change ‖Γ - fderiv ℝ P (u x t) Γ +
        fderiv ℝ (fderiv ℝ P) (u x t) p p‖ ≤
          (L : ℝ) * (‖u x t - P (u x t)‖ + ‖p - fderiv ℝ P (u x t) p‖) at hres
      rw [heq x t ht', smul_add, add_sub_cancel_left, map_smul]
      rw [← smul_sub, ← smul_add, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hδ.le.trans (hell x t ht'))]
      calc
        _ ≤ (A : ℝ) * ‖Γ - fderiv ℝ P (u x t) Γ +
            fderiv ℝ (fderiv ℝ P) (u x t) p p‖ :=
          mul_le_mul_of_nonneg_right (hbound x t ht') (norm_nonneg _)
        _ ≤ (A : ℝ) * ((L : ℝ) *
            (‖u x t - P (u x t)‖ + ‖p - fderiv ℝ P (u x t) p‖)) :=
          mul_le_mul_of_nonneg_left hres A.coe_nonneg
        _ = _ := by rw [mul_assoc])
  intro x t ht'
  exact ⟨r (u x t), hfix x t ht'⟩

end DifferentialGeometry.Analysis.Parabolic

module

public import Mathlib.Data.Nat.Choose.Sum
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.AlongCurve
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.CovariantDerivativeRegularity

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology BigOperators Bundle

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

def iteratedArcDeriv (σ : ℝ → ℝ) (m : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  ((fun f x => (σ x)⁻¹ * deriv f x)^[m]) f

def iteratedCovDerivAlong (g : SmoothRiemannianMetric I M) (c : ℝ → M)
    (σ : ℝ → ℝ) (m : ℕ) (V : ∀ x, TangentSpace I (c x)) :
    ∀ x, TangentSpace I (c x) :=
  ((fun V x => (σ x)⁻¹ • covDerivAlong g c V x)^[m]) V

theorem contDiff_iteratedArcDeriv {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hσ0 : ∀ x, σ x ≠ 0) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (iteratedArcDeriv σ m f) := by
  induction m with
  | zero => simpa [iteratedArcDeriv] using hf
  | succ m ih =>
      simp only [iteratedArcDeriv, Function.iterate_succ_apply']
      exact (hσ.inv hσ0).mul ih.deriv'

theorem contMDiff_iteratedCovDerivAlong (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ x, σ x ≠ 0)
    {V : ∀ x, TangentSpace I (c x)}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c x, V x⟩ : TangentBundle I M))) (m : ℕ) :
    ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun x => (⟨c x, iteratedCovDerivAlong g c σ m V x⟩ : TangentBundle I M)) := by
  induction m with
  | zero => simpa [iteratedCovDerivAlong] using hV
  | succ m ih =>
      simp only [iteratedCovDerivAlong, Function.iterate_succ_apply']
      exact (hσ.inv hσ0).contMDiff.smul_bundle
        (contMDiff_covDerivAlong g ih (m := (⊤ : ℕ∞)) (by simp))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem contDiffAt_inner_along (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} {V W : ∀ x, TangentSpace I (c x)} {x : ℝ}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, V y⟩ : TangentBundle I M)) x)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, W y⟩ : TangentBundle I M)) x) :
    ContDiffAt ℝ ∞ (fun y => g.inner (c y) (V y) (W y)) x := by
  have hc := (contMDiff_proj (TangentSpace I)).contMDiffAt.comp x hV
  have hg := (g.contMDiff.contMDiffAt).comp x hc
  have htotal := ContMDiffAt.clm_bundle_apply₂
    (F₁ := E) (F₂ := E) (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hg hV hW
  rw [contMDiffAt_totalSpace] at htotal
  exact htotal.2.contDiffAt

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem deriv_inner_eq (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} {V W : ∀ x, TangentSpace I (c x)} {x : ℝ}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, V y⟩ : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, W y⟩ : TangentBundle I M))) :
    deriv (fun y => g.inner (c y) (V y) (W y)) x =
      g.inner (c x) (covDerivAlong g c V x) (W x) +
        g.inner (c x) (V x) (covDerivAlong g c W x) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hmetric : @_root_.CovariantDerivative.IsMetricCompatible E _ _ H _ I M
      inferInstance inferInstance E inferInstance inferInstance (TangentSpace I)
      inferInstance inferInstance inferInstance inferInstance (Connection.leviCivitaConnection g)
      inferInstance inferInstance inferInstance inferInstance := by
    apply (_root_.CovariantDerivative.isMetricCompatible_iff _).mpr
    intro y X V W hX hVs hWs
    exact (Connection.LeviCivita_isMetricCompatible g).apply hVs hWs (X y)
  have hVmd : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun y => (⟨c y, V y⟩ : TangentBundle I M)) x :=
    hV.contMDiffAt.mdifferentiableAt (by simp)
  have hWmd : MDifferentiableAt 𝓘(ℝ, ℝ) I.tangent
      (fun y => (⟨c y, W y⟩ : TangentBundle I M)) x :=
    hW.contMDiffAt.mdifferentiableAt (by simp)
  have hcMD : MDifferentiableAt 𝓘(ℝ, ℝ) I c x :=
    ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp x hV.contMDiffAt).mdifferentiableAt
      (by simp)
  have h := hmetric.derivAlongWithin_inner (J := Set.univ)
    hVmd.mdifferentiableWithinAt hWmd.mdifferentiableWithinAt
  simp only [← Connection.LeviCivita_eq_leviCivitaConnection] at h
  rw [derivWithin_univ,
    Connection.derivAlongWithin_leviCivita_eq_covDerivAlong g c V Filter.univ_mem hcMD
      BoundarylessManifold.isInteriorPoint,
    Connection.derivAlongWithin_leviCivita_eq_covDerivAlong g c W Filter.univ_mem hcMD
      BoundarylessManifold.isInteriorPoint] at h
  exact h

theorem iteratedArcDeriv_inner_one (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} {V W : ∀ x, TangentSpace I (c x)} {σ : ℝ → ℝ} {x : ℝ}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, V y⟩ : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, W y⟩ : TangentBundle I M))) :
    iteratedArcDeriv σ 1 (fun y => g.inner (c y) (V y) (W y)) x =
      g.inner (c x) (iteratedCovDerivAlong g c σ 1 V x) (W x) +
        g.inner (c x) (V x) (iteratedCovDerivAlong g c σ 1 W x) := by
  rw [iteratedArcDeriv, Function.iterate_one, iteratedCovDerivAlong, Function.iterate_one,
    deriv_inner_eq g hV hW]
  simp only [iteratedCovDerivAlong, Function.iterate_one, ContinuousLinearMap.map_smul,
    smul_apply, smul_eq_mul]
  ring

theorem iterated_covDerivAlong_inner (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} {V W : ∀ x, TangentSpace I (c x)} {σ : ℝ → ℝ}
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, V y⟩ : TangentBundle I M)))
    (hW : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, W y⟩ : TangentBundle I M)))
    (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ x, σ x ≠ 0) (m : ℕ) (x : ℝ) :
    iteratedArcDeriv σ m (fun y => g.inner (c y) (V y) (W y)) x =
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        g.inner (c x) (iteratedCovDerivAlong g c σ i V x)
          (iteratedCovDerivAlong g c σ (m - i) W x) := by
  let Vj := fun i => iteratedCovDerivAlong g c σ i V
  let Wj := fun i => iteratedCovDerivAlong g c σ i W
  let f := fun i j y => g.inner (c y) (Vj i y) (Wj j y)
  have hVs (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, Vj i y⟩ : TangentBundle I M)) :=
    contMDiff_iteratedCovDerivAlong g hσ hσ0 hV i
  have hWs (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, Wj i y⟩ : TangentBundle I M)) :=
    contMDiff_iteratedCovDerivAlong g hσ hσ0 hW i
  have hd (i j : ℕ) (y : ℝ) : DifferentiableAt ℝ (fun z => f i j z) y :=
    (contDiffAt_inner_along g (hVs i y) (hWs j y)).differentiableAt (by simp)
  have hsuccV (i : ℕ) : iteratedCovDerivAlong g c σ 1 (Vj i) = Vj (i + 1) := by
    simp only [Vj, iteratedCovDerivAlong, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
  have hsuccW (i : ℕ) : iteratedCovDerivAlong g c σ 1 (Wj i) = Wj (i + 1) := by
    simp only [Wj, iteratedCovDerivAlong, Function.iterate_succ_apply',
      Function.iterate_zero_apply]
  have hds (i j : ℕ) (y : ℝ) :
      iteratedArcDeriv σ 1 (f i j) y = f (i + 1) j y + f i (j + 1) y := by
    have hh := iteratedArcDeriv_inner_one (g := g) (c := c) (V := Vj i) (W := Wj j)
      (σ := σ) (x := y) (hVs i) (hWs j)
    rw [hsuccV i, hsuccW j] at hh
    simpa only [f] using hh
  change iteratedArcDeriv σ m (f 0 0) x =
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * f i (m - i) x
  induction m generalizing x with
  | zero => simp [iteratedArcDeriv, f, Vj, Wj]
  | succ m ih =>
    simp only [iteratedArcDeriv, Function.iterate_succ_apply']
    change (σ x)⁻¹ * deriv (fun y => iteratedArcDeriv σ m (f 0 0) y) x = _
    rw [funext ih,
      deriv_fun_sum (fun i _ => (hd i (m - i) x).const_mul (m.choose i : ℝ)),
      Finset.mul_sum]
    calc
      _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          iteratedArcDeriv σ 1 (f i (m - i)) x := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [deriv_const_mul_field, iteratedArcDeriv, Function.iterate_one]
        ring
      _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (f (i + 1) (m - i) x + f i (m - i + 1) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hds]
      _ = _ := by
        rw [Finset.sum_choose_succ_mul (fun i j => f i j x) m, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show m + 1 - i = m - i + 1 by omega]
        ring

theorem iterated_covDerivAlong_smul (g : SmoothRiemannianMetric I M)
    {c : ℝ → M} {a : ℝ → ℝ} {V : ∀ x, TangentSpace I (c x)} {σ : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ a)
    (hV : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, V y⟩ : TangentBundle I M)))
    (hσ : ContDiff ℝ ∞ σ) (hσ0 : ∀ x, σ x ≠ 0) (m : ℕ) (x : ℝ) :
    iteratedCovDerivAlong g c σ m (fun y => a y • V y) x =
      ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * iteratedArcDeriv σ i a x) •
        iteratedCovDerivAlong g c σ (m - i) V x := by
  let aj := fun i => iteratedArcDeriv σ i a
  let Vj := fun i => iteratedCovDerivAlong g c σ i V
  have has (i : ℕ) : ContDiff ℝ ∞ (aj i) :=
    contDiff_iteratedArcDeriv hσ hσ0 ha i
  have hVs (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun y => (⟨c y, Vj i y⟩ : TangentBundle I M)) :=
    contMDiff_iteratedCovDerivAlong g hσ hσ0 hV i
  change iteratedCovDerivAlong g c σ m (fun y => a y • V y) x =
    ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℝ) * aj i x) •
      Vj (m - i) x
  induction m generalizing x with
  | zero => simp [aj, Vj, iteratedCovDerivAlong, iteratedArcDeriv]
  | succ m ih =>
    have hcoeff (i : ℕ) : DifferentiableAt ℝ
        (fun y => (m.choose i : ℝ) * aj i y) x :=
      ((has i).differentiable (by simp) x).const_mul _
    have hprod (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
        (fun y => (⟨c y, ((m.choose i : ℝ) * aj i y) • Vj (m - i) y⟩ :
          TangentBundle I M)) :=
      ((contDiff_const.mul (has i)).contMDiff).smul_bundle (hVs (m - i))
    have hsum := covDerivAlong_sum (g) c (Finset.range (m + 1))
      (fun i y => ((m.choose i : ℝ) * aj i y) • Vj (m - i) y) x
      (fun i _ => chartRep_diff (I := I) c _ (hprod i) x)
    rw [show iteratedCovDerivAlong g c σ (m + 1) (fun y => a y • V y) =
      (fun x => (σ x)⁻¹ • covDerivAlong g c
        (iteratedCovDerivAlong g c σ m (fun y => a y • V y)) x) by
        simp only [iteratedCovDerivAlong, Function.iterate_succ_apply']]
    change (σ x)⁻¹ • covDerivAlong g c
      (fun y => iteratedCovDerivAlong g c σ m (fun z => a z • V z) y) x = _
    rw [funext ih, hsum, Finset.smul_sum]
    calc
      _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) •
          (aj (i + 1) x • Vj (m - i) x + aj i x • Vj (m - i + 1) x) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [covDerivAlong_smulFun (g) c
          (fun y => (m.choose i : ℝ) * aj i y) (fun y => Vj (m - i) y) x
          (hcoeff i) (chartRep_diff (I := I) c _ (hVs (m - i)) x),
          deriv_const_mul_field]
        have hasucc : aj (i + 1) = iteratedArcDeriv σ 1 (aj i) := by
          simp only [aj, iteratedArcDeriv, Function.iterate_succ_apply',
            Function.iterate_zero_apply]
        have hVsucc : Vj (m - i + 1) =
            iteratedCovDerivAlong g c σ 1 (Vj (m - i)) := by
          simp only [Vj, iteratedCovDerivAlong, Function.iterate_succ_apply',
            Function.iterate_zero_apply]
        rw [hasucc, hVsucc]
        simp only [iteratedArcDeriv, iteratedCovDerivAlong, Function.iterate_one]
        module
      _ = _ := by
        have hrec := Finset.sum_choose_succ_nsmul (fun i j => aj i x • Vj j x) m
        simp only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul] at hrec
        rw [hrec, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hle : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [show m + 1 - i = m - i + 1 by omega]
        module

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

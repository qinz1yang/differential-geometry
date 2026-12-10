module

public import DifferentialGeometry.Geometry.Measure.Area.ManifoldRademacher
public import DifferentialGeometry.Geometry.Operator.Gradient
public import DifferentialGeometry.Geometry.Operator.Hessian
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollarFlow
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

section CollarField

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter Metric
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]

def collarProfile (lo hi ε : ℝ) (hlohi : lo ≤ hi) (hε : 0 < ε) :
    ContDiffBump ((lo + hi) / 2 : ℝ) :=
  ⟨(hi - lo) / 2 + ε, (hi - lo) / 2 + 2 * ε, by linarith, by linarith⟩

theorem collarProfile_eq_one {lo hi ε : ℝ} (hlohi : lo ≤ hi) (hε : 0 < ε) {s : ℝ}
    (h1 : lo - ε ≤ s) (h2 : s ≤ hi + ε) : collarProfile lo hi ε hlohi hε s = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, abs_le]
  change -((hi - lo) / 2 + ε) ≤ s - (lo + hi) / 2 ∧ s - (lo + hi) / 2 ≤ (hi - lo) / 2 + ε
  constructor <;> linarith

theorem collarProfile_tsupport {lo hi ε : ℝ} (hlohi : lo ≤ hi) (hε : 0 < ε) {s : ℝ}
    (hs : s ∈ tsupport (collarProfile lo hi ε hlohi hε)) : lo - 2 * ε ≤ s ∧ s ≤ hi + 2 * ε := by
  rw [ContDiffBump.tsupport_eq, mem_closedBall, Real.dist_eq, abs_le] at hs
  change -((hi - lo) / 2 + 2 * ε) ≤ s - (lo + hi) / 2 ∧ s - (lo + hi) / 2 ≤ (hi - lo) / 2 + 2 * ε
    at hs
  constructor <;> linarith [hs.1, hs.2]

theorem exists_regular_band (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {lo hi η : ℝ} (hlohi : lo ≤ hi)
    (hη : 0 < η) (hcpt : IsCompact {x | ρ x ≤ hi + η})
    (hreg : ∀ x, lo ≤ ρ x → ρ x ≤ hi → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ η ∧ ∀ x, lo - 2 * ε ≤ ρ x → ρ x ≤ hi + 2 * ε →
      0 < normGradSqFun G ρ x := by
  exact exists_pos_normGradSq_on_band (I := 𝓘(ℝ, E)) G hρ hlohi hη hcpt hreg

theorem contMDiff_collarCoeff (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x => -β (ρ x) / normGradSqFun G ρ x) := by
  intro x
  by_cases hx : ρ x ∈ tsupport β
  · exact ((hβ.contMDiff.comp hρ).neg.contMDiffAt).div₀
      (normGradSqFun_contMDiff G hρ).contMDiffAt (hsupp x hx).ne'
  · have hopen : IsOpen {y | ρ y ∉ tsupport β} :=
      (isClosed_tsupport β).isOpen_compl.preimage hρ.continuous
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy]
    simp

def collarField (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯ :=
  ⟨fun x => (-β (ρ x) / normGradSqFun G ρ x) • gradFun G ρ x,
    (contMDiff_collarCoeff G hρ hβ hsupp).smul_section
      (Operator.gradFun_contMDiff_total G hρ)⟩

section Field

variable (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x)

theorem collarField_apply (x : N) :
    collarField G hρ hβ hsupp x = (-β (ρ x) / normGradSqFun G ρ x) • gradFun G ρ x := rfl

theorem beta_eq_zero_of_normGradSq_eq_zero {G : SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {ρ : N → ℝ} {β : ℝ → ℝ} (hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x)
    {x : N} (hx : normGradSqFun G ρ x = 0) : β (ρ x) = 0 := by
  by_contra hne
  have h := hsupp x (subset_tsupport β hne)
  rw [hx] at h
  exact lt_irrefl _ h

theorem mfderiv_collarField (x : N) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x (collarField G hρ hβ hsupp x) = -β (ρ x) := by
  rw [collarField_apply, map_smul, ← inner_gradFun G ρ x (gradFun G ρ x)]
  change (-β (ρ x) / normGradSqFun G ρ x) * normGradSqFun G ρ x = -β (ρ x)
  by_cases hn : normGradSqFun G ρ x = 0
  · rw [hn, beta_eq_zero_of_normGradSq_eq_zero hsupp hn]
    simp
  · field_simp

theorem inner_collarField (x : N) (w : TangentSpace 𝓘(ℝ, E) x) :
    G.inner x (collarField G hρ hβ hsupp x) w =
      (-β (ρ x) / normGradSqFun G ρ x) * G.inner x (gradFun G ρ x) w := by
  rw [collarField_apply, map_smul]
  rfl

theorem inner_collarField_eq_zero (x : N) (w : TangentSpace 𝓘(ℝ, E) x)
    (hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0) :
    G.inner x (collarField G hρ hβ hsupp x) w = 0 := by
  rw [inner_collarField, inner_gradFun, hw]
  exact mul_zero (-β (ρ x) / normGradSqFun G ρ x)

theorem tsupport_collarField_subset :
    tsupport (collarField G hρ hβ hsupp : (x : N) → TangentSpace 𝓘(ℝ, E) x) ⊆
      ρ ⁻¹' tsupport β := by
  apply closure_minimal _ ((isClosed_tsupport β).preimage hρ.continuous)
  intro x hx
  by_contra hxs
  apply hx
  change (-β (ρ x) / normGradSqFun G ρ x) • gradFun G ρ x = 0
  rw [image_eq_zero_of_notMem_tsupport hxs]
  simp

theorem lieDerivMetric_collarField [T2Space N] (x : N) (w : TangentSpace 𝓘(ℝ, E) x)
    (hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0) :
    DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric G (collarField G hρ hβ hsupp) x w w =
      2 * ((-β (ρ x) / normGradSqFun G ρ x) * hessFun G ρ x w w) := by
  rw [show collarField G hρ hβ hsupp =
      smulGradSection G ρ (fun y => -β (ρ y) / normGradSqFun G ρ y)
        hρ (contMDiff_collarCoeff G hρ hβ hsupp) from rfl]
  exact lieDerivMetric_gradField_eq_two_hess (I := 𝓘(ℝ, E)) G hρ
    (fun y => -β (ρ y) / normGradSqFun G ρ y)
    (contMDiff_collarCoeff G hρ hβ hsupp) x w hw

end Field

end DifferentialGeometry.Geometry
end
end CollarField

section CollarJacobian

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

section Jacobian

variable (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
  (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))
  (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
  {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ}
  (hdρ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y (X y) = -β (ρ y))
  (hβ0 : ∀ r, 0 ≤ β r) (hβ1 : ∀ r, β r ≤ 1) {a b : ℝ}
  (hβeq : ∀ r, a ≤ r → r ≤ b → β r = 1)

include hρ hdρ hβ0 hβ1 hβeq in
theorem rho_collarFlow_eventuallyEq {c : ℝ} (hac : a < c) {y : N} (hyb : ρ y < b)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ ρ y - c) :
    (fun z => ρ (collarFlow X hXc s z)) =ᶠ[𝓝 y] fun z => ρ z - s := by
  have hopen : IsOpen {z : N | a < ρ z - (ρ y - c) ∧ ρ z < b} :=
    (isOpen_lt continuous_const (hρ.continuous.sub continuous_const)).inter
      (isOpen_lt hρ.continuous continuous_const)
  have hy : y ∈ {z : N | a < ρ z - (ρ y - c) ∧ ρ z < b} := ⟨by linarith, hyb⟩
  filter_upwards [hopen.mem_nhds hy] with z hz
  exact rho_collarFlow X hXc hρ hdρ hβ0 hβ1 hβeq hz.2.le hs0 (by linarith [hz.1])

include hρ hdρ hβ0 hβ1 hβeq in
theorem mfderiv_rho_collarFlow {c : ℝ} (hac : a < c) {y : N} (hyb : ρ y < b)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ ρ y - c) (w : TangentSpace 𝓘(ℝ, E) y) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (collarFlow X hXc s y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (collarFlow X hXc s) y w) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y w := by
  have hρD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ (collarFlow X hXc s y) :=
    (hρ _).mdifferentiableAt (by simp)
  have hD : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (collarFlow X hXc s) y :=
    (collarFlow X hXc s).contMDiff.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp y hρD hD
  have heq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => ρ (collarFlow X hXc s z)) y =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => ρ z - s) y :=
    (rho_collarFlow_eventuallyEq X hXc hρ hdρ hβ0 hβ1 hβeq hac hyb hs0 hs).mfderiv_eq
  have hsub : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z => ρ z - s) y = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y := by
    have hc : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun _ : N => s) y 0 := hasMFDerivAt_const s y
    have h := ((hρ y).mdifferentiableAt (by simp)).hasMFDerivAt.sub hc
    exact h.mfderiv.trans (sub_zero _)
  have h := congrArg (fun L => L w) (hcomp.symm.trans (heq.trans hsub))
  exact h

include hρ hdρ hβ0 hβ1 hβeq in
theorem collarProjection_mfderiv_le
    (hperp : ∀ y (w : TangentSpace 𝓘(ℝ, E) y), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y w = 0 →
      G.inner y (X y) w = 0)
    {c : ℝ} (hac : a < c) {y : N} (hcy : c ≤ ρ y) (hyb : ρ y < b)
    (hlie : ∀ x, c ≤ ρ x → ρ x ≤ ρ y → ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0 → DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric G X x w w ≤ 0)
    (ξ : TangentSpace 𝓘(ℝ, E) y) :
    G.inner (collarFlow X hXc (ρ y - c) y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => collarFlow X hXc (ρ z - c) z) y ξ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => collarFlow X hXc (ρ z - c) z) y ξ) ≤
      G.inner y ξ ξ := by
  set d : ℝ := mvfderiv 𝓘(ℝ, E) ρ y ξ with hd
  set ξT : TangentSpace 𝓘(ℝ, E) y := ξ + d • X y with hξT
  have hβy : β (ρ y) = 1 := hβeq _ (by linarith) hyb.le
  have hTker : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y ξT = 0 := by
    rw [hξT, map_add, map_smul, hdρ, hβy]
    change d + d * (-1 : ℝ) = 0
    ring
  have hdR : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun z => collarFlow X hXc (ρ z - c) z) y ξ =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (collarFlow X hXc (ρ y - c)) y ξT := by
    rw [mfderiv_collarFlow_joint X hXc hρ c y ξ, hξT, map_add, map_smul,
      mfderiv_collarFlow_field, add_comm]
  have hτ : 0 ≤ ρ y - c := by linarith
  have hcon := collarFlow_pairing_le X hXc G y ξT hτ (fun s hs => by
    have hρs : ρ (collarFlow X hXc s y) = ρ y - s :=
      rho_collarFlow X hXc hρ hdρ hβ0 hβ1 hβeq hyb.le hs.1 (by linarith [hs.2])
    apply hlie _ (by rw [hρs]; linarith [hs.2]) (by rw [hρs]; linarith [hs.1])
    rw [mfderiv_rho_collarFlow X hXc hρ hdρ hβ0 hβ1 hβeq hac hyb hs.1 hs.2 ξT]
    exact hTker)
  have horth : G.inner y ξT ξT ≤ G.inner y ξ ξ := by
    have h1 : G.inner y (X y) ξT = 0 := hperp y ξT hTker
    rw [hξT, map_add, map_smul] at h1
    have hXX := metric_inner_self_nonneg G y (X y)
    have hsymm := G.symm y ξ (X y)
    rw [hξT, map_add, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul] at h1 ⊢
    rw [hsymm]
    have hX : G.inner y (X y) ξ = -(d * G.inner y (X y) (X y)) := by linarith
    rw [hX]
    nlinarith [mul_nonneg (sq_nonneg d) hXX]
  rw [hdR]
  exact hcon.trans horth

end Jacobian

end DifferentialGeometry.Geometry
end
end CollarJacobian

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

theorem exists_collar_levelField (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {lo hi η : ℝ} (hlohi : lo ≤ hi)
    (hη : 0 < η) (hcpt : IsCompact {x | ρ x ≤ hi + η})
    (hcoll : ∀ x, lo ≤ ρ x → ρ x ≤ hi → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x ≠ 0 ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) x, v ≠ 0 → 0 < hessFun G ρ x v v) :
    ∃ (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
      (_ : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))
      (β : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      (∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y (X y) = -β (ρ y)) ∧ (∀ r, 0 ≤ β r) ∧
      (∀ r, β r ≤ 1) ∧ (∀ r, lo - ε ≤ r → r ≤ hi + ε → β r = 1) ∧
      (∀ y (w : TangentSpace 𝓘(ℝ, E) y), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y w = 0 →
        G.inner y (X y) w = 0) ∧
      ∀ x, lo ≤ ρ x → ρ x ≤ hi → ∀ w : TangentSpace 𝓘(ℝ, E) x,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0 → DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric G X x w w ≤ 0 := by
  obtain ⟨ε, hε, hεη, hband⟩ := exists_regular_band G hρ hlohi hη hcpt
    (fun x h1 h2 => (hcoll x h1 h2).1)
  let β := collarProfile lo hi ε hlohi hε
  have hsupp : ∀ x, ρ x ∈ tsupport β → 0 < normGradSqFun G ρ x := fun x hx =>
    hband x (collarProfile_tsupport hlohi hε hx).1 (collarProfile_tsupport hlohi hε hx).2
  let X := collarField G hρ β.contDiff hsupp
  have hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)) := by
    apply hcpt.of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    have h := collarProfile_tsupport hlohi hε (tsupport_collarField_subset G hρ
      β.contDiff hsupp hx)
    change ρ x ≤ hi + η
    linarith [h.2]
  refine ⟨X, hXc, β, ε, hε, mfderiv_collarField G hρ β.contDiff hsupp,
    fun r => β.nonneg' r, fun r => β.le_one, fun r h1 h2 => collarProfile_eq_one hlohi hε h1 h2,
    inner_collarField_eq_zero G hρ β.contDiff hsupp, ?_⟩
  intro x h1 h2 w hw
  rw [lieDerivMetric_collarField G hρ β.contDiff hsupp x w hw]
  have hn : 0 < normGradSqFun G ρ x := hband x (by linarith) (by linarith)
  have hβx : 0 ≤ β (ρ x) := β.nonneg' _
  have hH : 0 ≤ hessFun G ρ x w w := by
    by_cases hw0 : w = 0
    · subst hw0
      simp
    · exact ((hcoll x h1 h2).2 w hw0).le
  have hφ : -β (ρ x) / normGradSqFun G ρ x ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hn.le
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hφ hH]

def collarProj (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
    (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x))) (ρ : N → ℝ) (c : ℝ)
    (y : N) : N :=
  collarFlow X hXc (max (ρ y - c) 0) y

section Projection

variable (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : N → Type _)⟯)
  (hXc : IsCompact (tsupport (X : (x : N) → TangentSpace 𝓘(ℝ, E) x)))

theorem continuous_collarProj {ρ : N → ℝ} (hρc : Continuous ρ) (c : ℝ) :
    Continuous (collarProj X hXc ρ c) :=
  (continuous_collarFlow_joint X hXc).comp
    (((hρc.sub continuous_const).max continuous_const).prodMk continuous_id)

theorem collarProj_of_le {ρ : N → ℝ} {c : ℝ} {y : N} (h : ρ y ≤ c) :
    collarProj X hXc ρ c y = y := by
  unfold collarProj
  rw [max_eq_right (by linarith)]
  exact collarFlow_zero X hXc y

theorem collarProj_of_ge {ρ : N → ℝ} {c : ℝ} {y : N} (h : c ≤ ρ y) :
    collarProj X hXc ρ c y = collarFlow X hXc (ρ y - c) y := by
  unfold collarProj
  rw [max_eq_left (by linarith)]

theorem collarProj_eventuallyEq_self {ρ : N → ℝ} (hρc : Continuous ρ) {c : ℝ} {y : N}
    (h : ρ y < c) : collarProj X hXc ρ c =ᶠ[𝓝 y] id := by
  filter_upwards [(isOpen_lt hρc continuous_const).mem_nhds h] with z hz
  exact collarProj_of_le X hXc (le_of_lt hz)

theorem collarProj_eventuallyEq_flow {ρ : N → ℝ} (hρc : Continuous ρ) {c : ℝ} {y : N}
    (h : c < ρ y) :
    collarProj X hXc ρ c =ᶠ[𝓝 y] fun z => collarFlow X hXc (ρ z - c) z := by
  filter_upwards [(isOpen_lt continuous_const hρc).mem_nhds h] with z hz
  exact collarProj_of_ge X hXc (le_of_lt hz)

variable (G : SmoothRiemannianMetric 𝓘(ℝ, E) N)
  {ρ : N → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ρ) {β : ℝ → ℝ}
  (hdρ : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y (X y) = -β (ρ y))
  (hβ0 : ∀ r, 0 ≤ β r) (hβ1 : ∀ r, β r ≤ 1) {a b : ℝ}
  (hβeq : ∀ r, a ≤ r → r ≤ b → β r = 1)

include hρ hdρ hβ0 hβ1 hβeq in
theorem rho_collarProj {c : ℝ} (hac : a ≤ c) {y : N} (hcy : c ≤ ρ y) (hyb : ρ y ≤ b) :
    ρ (collarProj X hXc ρ c y) = c := by
  rw [collarProj_of_ge X hXc hcy,
    rho_collarFlow X hXc hρ hdρ hβ0 hβ1 hβeq hyb (by linarith) (by linarith)]
  ring

include hρ hdρ hβ0 hβ1 hβeq in
theorem rho_collarProj_le {c : ℝ} (hac : a ≤ c) {y : N} (hyb : ρ y ≤ b) :
    ρ (collarProj X hXc ρ c y) ≤ c := by
  rcases le_total (ρ y) c with h | h
  · rw [collarProj_of_le X hXc h]
    exact h
  · exact (rho_collarProj X hXc hρ hdρ hβ0 hβ1 hβeq hac h hyb).le

include hρ hdρ hβ0 hβ1 hβeq in
theorem riemannianDiskArea_collarProj_le [T3Space N]
    (hperp : ∀ y (w : TangentSpace 𝓘(ℝ, E) y), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ y w = 0 →
      G.inner y (X y) w = 0)
    {lo hi c : ℝ} (hac : a < c) (hlo : lo ≤ c) (hhi : hi < b)
    (hlie : ∀ x, lo ≤ ρ x → ρ x ≤ hi → ∀ w : TangentSpace 𝓘(ℝ, E) x,
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ρ x w = 0 → DifferentialGeometry.Geometry.Metric.LieDerivative.lieDerivMetric G X x w w ≤ 0)
    {V : closedDisk → N} {L : ℝ≥0}
    (hV : ∀ z w, riemannianEDistOf G (V z) (V w) ≤ (L : ℝ≥0∞) * edist z w)
    (hVhi : ∀ z, ρ (V z) ≤ hi)
    (hnull : volume ({z : ℂ | ρ (diskExtension V z) = c} ∩ Metric.closedBall 0 1) = 0) :
    riemannianDiskArea G (collarProj X hXc ρ c ∘ V) ≤ riemannianDiskArea G V := by
  set U : ℂ → N := diskExtension V with hU
  have hUL := diskExtension_riemannian_lipschitz G hV
  have hUc : Continuous U := continuous_of_riemannian_lipschitz G hUL
  have hint : IntegrableOn (riemannianAreaDensity G U) (Metric.closedBall 0 1) :=
    integrable_riemannianDiskAreaDensity G hV
  have hRU : diskExtension (collarProj X hXc ρ c ∘ V) = collarProj X hXc ρ c ∘ U := rfl
  unfold riemannianDiskArea riemannianArea
  rw [hRU]
  by_cases hint' : IntegrableOn (riemannianAreaDensity G (collarProj X hXc ρ c ∘ U))
    (Metric.closedBall 0 1)
  swap
  · rw [integral_undef hint']
    exact integral_nonneg fun z => riemannianAreaDensity_nonneg G U z
  apply setIntegral_mono_ae_restrict hint' hint
  have hdiff : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 1)),
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z :=
    ae_restrict_of_ae (ae_mdifferentiableAt_of_riemannian_lipschitz G hUL)
  have hne : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : ℂ) 1)), ρ (U z) ≠ c := by
    rw [ae_iff, Measure.restrict_apply']
    · simpa only [ne_eq, not_not] using hnull
    · exact measurableSet_closedBall
  filter_upwards [hdiff, hne] with z hzd hzc
  have hUz : ρ (U z) ≤ hi := hVhi _
  rcases lt_or_gt_of_ne hzc with hlt | hgt
  · apply le_of_eq
    apply riemannianAreaDensity_congr
    have h := (collarProj_eventuallyEq_self X hXc hρ.continuous hlt).comp_tendsto
      hUc.continuousAt
    exact h
  · have hev := (collarProj_eventuallyEq_flow X hXc hρ.continuous hgt).comp_tendsto
      hUc.continuousAt
    rw [riemannianAreaDensity_congr G hev]
    set R : N → N := fun y => collarFlow X hXc (ρ y - c) y with hR
    have hRd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) R (U z) := by
      have hshift : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun y : N => (ρ y - c, y)) :=
        (hρ.sub contMDiff_const).prodMk contMDiff_id
      exact (((contMDiff_collarFlow_joint X hXc).comp hshift) (U z)).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp z hRd hzd
    unfold riemannianAreaDensity
    change tangentTwoJacobian G (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (R ∘ U) z (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (R ∘ U) z Complex.I) ≤ _
    rw [hcomp]
    have hle := tangentTwoJacobian_le_of_combinations G G
      (v := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (1 : ℂ))
      (w := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z Complex.I)
      (v' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) R (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z (1 : ℂ)))
      (w' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) R (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z Complex.I))
      (L := 1) zero_le_one (fun α γ => by
        rw [one_mul, ← map_smul, ← map_smul, ← map_add]
        apply Real.sqrt_le_sqrt
        exact collarProjection_mfderiv_le X hXc G hρ hdρ hβ0 hβ1 hβeq hperp hac hgt.le
          (by linarith) (fun x h1 h2 w hw => hlie x (by linarith) (by linarith) w hw) _)
    simp only [one_pow, one_mul] at hle
    exact hle

end Projection

omit [T2Space N] in
theorem countable_not_null_level {ρ : N → ℝ} (hρc : Continuous ρ) {V : closedDisk → N}
    (hV : Continuous V) :
    {c : ℝ | volume ({z : ℂ | ρ (diskExtension V z) = c} ∩ Metric.closedBall 0 1) ≠ 0}.Countable :=
    by
  have hg : Measurable fun z : ℂ => ρ (diskExtension V z) :=
    (hρc.comp (hV.comp diskRetraction_lipschitz.continuous)).measurable
  have h := Measure.countable_meas_level_set_pos
    (μ := volume.restrict (Metric.closedBall (0 : ℂ) 1)) hg
  refine h.mono fun c hc => ?_
  change 0 < (volume.restrict (Metric.closedBall (0 : ℂ) 1)) {z | ρ (diskExtension V z) = c}
  rw [Measure.restrict_apply' measurableSet_closedBall]
  exact pos_iff_ne_zero.mpr hc

omit [T2Space N] in
theorem exists_null_level {ρ : N → ℝ} (hρc : Continuous ρ) {V : closedDisk → N}
    (hV : Continuous V) {c₁ c₂ : ℝ} (h : c₁ < c₂) :
    ∃ c ∈ Ioo c₁ c₂,
      volume ({z : ℂ | ρ (diskExtension V z) = c} ∩ Metric.closedBall 0 1) = 0 := by
  by_contra hcon
  have hsub : Ioo c₁ c₂ ⊆
      {c : ℝ | volume ({z : ℂ | ρ (diskExtension V z) = c} ∩ Metric.closedBall 0 1) ≠ 0} :=
    fun c hc h0 => hcon ⟨c, hc, h0⟩
  have h0 := measure_mono_null hsub ((countable_not_null_level hρc hV).measure_zero volume)
  rw [Real.volume_Ioo] at h0
  exact absurd h0 (by simp [h])

end DifferentialGeometry.Geometry

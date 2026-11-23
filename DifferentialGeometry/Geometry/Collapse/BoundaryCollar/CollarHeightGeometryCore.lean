module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollar.CollarLevelTorus
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CuspHeightDifferential
public import DifferentialGeometry.Geometry.Connection.Hessian.ChartEstimate
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.RelativeEuclidean
public import DifferentialGeometry.Topology.Compactness.EventualLocality
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Extension
public import DifferentialGeometry.Analysis.Calculus.Approximation.SmoothC2
public import DifferentialGeometry.Geometry.Collapse.CuspEmbeddingOpenImage
public import DifferentialGeometry.Analysis.Normed.LinearMap.Bounds
public import DifferentialGeometry.Geometry.Connection.Hessian

@[expose] public section

set_option autoImplicit false

noncomputable section

section MoveCollarHeightApproximation

open Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.contMDiffAt_height_of_pos (e : CuspEmbedding W g K δ X)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0) :
    ContMDiffAt W.model 𝓘(ℝ, ℝ) (K + 1) (fun y => (invFunOn e.toFun cuspDomain y).2.val 0)
      (e.toFun p) := by
  obtain ⟨Φ, hpΦ, hΦU, heq, -, -⟩ := e.exists_finiteInteriorPatch hp hz
  have htarget : e.toFun p ∈ Φ.target := by
    rw [heq hpΦ]
    exact Φ.map_source' hpΦ
  have hinv : ∀ y ∈ Φ.target, invFunOn e.toFun cuspDomain y = Φ.invFun y := by
    intro y hy
    have hs : Φ.invFun y ∈ Φ.source := Φ.map_target' hy
    have hey : e.toFun (Φ.invFun y) = y := (heq hs).trans (Φ.right_inv' hy)
    calc invFunOn e.toFun cuspDomain y
        = invFunOn e.toFun cuspDomain (e.toFun (Φ.invFun y)) := by rw [hey]
      _ = Φ.invFun y := e.injOn_cuspDomain.leftInvOn_invFunOn (hΦU hs)
  have hsymm : ContMDiffAt W.model halfCollarModel (K + 1) Φ.invFun (e.toFun p) :=
    Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htarget)
  have hheight : ContMDiff halfCollarModel 𝓘(ℝ, ℝ) (K + 1)
      (fun q : CuspHalfSpace => q.2.val 0) :=
    (contMDiff_halfSpaceOneCoordinate.comp contMDiff_snd).of_le (by exact_mod_cast le_top)
  refine ((hheight _).comp _ hsymm).congr_of_eventuallyEq ?_
  filter_upwards [Φ.open_target.mem_nhds htarget] with y hy
  change (invFunOn e.toFun cuspDomain y).2.val 0 = (Φ.invFun y).2.val 0
  rw [hinv y hy]

theorem CuspEmbedding.exists_smooth_height_C2 (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : W.Carrier → ℝ, ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η ∧
      ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ η
        (e.toFun '' {p : CuspHalfSpace | 1 < p.2.val 0 ∧ p.2.val 0 < 99}) ∧
      ∀ p ∈ cuspDomain, 2 ≤ p.2.val 0 → p.2.val 0 ≤ 98 →
        |η (e.toFun p) - p.2.val 0| < ε ∧
        (∀ v : TangentSpace halfCollarModel p,
          |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
              (show ℝ from v.2 0)| ≤
            ε * Real.sqrt (e.cusp.metric.inner p v v)) ∧
        ∀ v w : TangentSpace halfCollarModel p,
          |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
              (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
              (mfderiv halfCollarModel W.model e.toFun p v)
              (mfderiv halfCollarModel W.model e.toFun p w)| ≤
            ε * Real.sqrt (e.cusp.metric.inner p v v) *
              Real.sqrt (e.cusp.metric.inner p w w) := by
  set ζ : W.Carrier → ℝ := fun y => (invFunOn e.toFun cuspDomain y).2.val 0 with hζ
  set S : Set CuspHalfSpace := {p | 1 < p.2.val 0 ∧ p.2.val 0 < 99} with hS
  have hSd : S ⊆ cuspDomain := fun p hp => by
    change p.2.val 0 < cuspDepth
    exact hp.2.trans (by norm_num [cuspDepth])
  have hSo : IsOpen S := by
    change IsOpen ((fun p : CuspHalfSpace => p.2.val 0) ⁻¹' Ioo 1 99)
    exact isOpen_Ioo.preimage (by fun_prop)
  have hUo : IsOpen (e.toFun '' S) :=
    e.isOpen_image_of_pos hSo hSd fun p hp => one_pos.trans hp.1
  have hUi : e.toFun '' S ⊆ W.model.interior W.Carrier := by
    rintro _ ⟨p, hp, rfl⟩
    refine (W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mpr fun hb => ?_
    have h0 := (e.boundary_preimage (hSd hp)).mp hb
    linarith [hp.1]
  have hζ2 : ContMDiffOn W.model 𝓘(ℝ, ℝ) 2 ζ (e.toFun '' S) := by
    rintro _ ⟨p, hp, rfl⟩
    have h := e.contMDiffAt_height_of_pos (hSd hp) (one_pos.trans hp.1)
    exact (h.of_le (by exact_mod_cast Nat.succ_le_succ hK)).contMDiffWithinAt
  set B : Set W.Carrier := e.toFun '' {p : CuspHalfSpace | 2 ≤ p.2.val 0 ∧ p.2.val 0 ≤ 98}
    with hB
  have hBc : IsCompact B := e.isCompact_image_band (by norm_num [cuspDepth])
  have hBU : B ⊆ e.toFun '' S :=
    image_mono fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set c : ℝ := Real.sqrt (1 + |δ|) with hc
  have hc1 : 1 ≤ c := by
    rw [hc, Real.one_le_sqrt]
    linarith [abs_nonneg δ]
  have hcc : c * c = 1 + |δ| := Real.mul_self_sqrt (by positivity)
  set ε' : ℝ := ε / (1 + |δ|) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by positivity)
  have hεcc : ε' * c * c = ε := by
    rw [mul_assoc, hcc, hε']
    exact div_mul_cancel₀ ε (by positivity)
  have hεc : ε' * c ≤ ε := by
    calc ε' * c = ε' * c * 1 := (mul_one _).symm
      _ ≤ ε' * c * c := mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = ε := hεcc
  obtain ⟨η, hη, hηB⟩ := DifferentialGeometry.Analysis.exists_smooth_approx_C2_on_compact g hUo hUi hζ2 hBc hBU hε'0
  refine ⟨η, hη, hη.contMDiffOn, fun p hp hz2 hz98 => ?_⟩
  obtain ⟨h0, h1, h2⟩ := hηB _ ⟨p, ⟨hz2, hz98⟩, rfl⟩
  have hζp : ζ (e.toFun p) = p.2.val 0 := by
    simp only [hζ]
    rw [e.injOn_cuspDomain.leftInvOn_invFunOn hp]
  have hgH : ∀ v : TangentSpace halfCollarModel p,
      Real.sqrt (g.inner (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p v)) ≤
        c * Real.sqrt (e.cusp.metric.inner p v v) := by
    intro v
    rw [hc, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((e.inner_mfderiv_self_le p hp v).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self δ])
      (metric_inner_self_nonneg _ _ _)
  refine ⟨?_, fun v => ?_, fun v w => ?_⟩
  · rw [← hζp]
    exact h0.trans_le (div_le_self hε.le (by linarith [abs_nonneg δ]))
  · have hed : MDifferentiableAt halfCollarModel W.model e.toFun p :=
      (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt (by simp)
    have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) η (e.toFun p) :=
      (hη _).mdifferentiableAt (by simp)
    have hζd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) ζ (e.toFun p) :=
      (e.contMDiffOn_height.contMDiffAt
        (e.isOpen_image_openness.mem_nhds (mem_image_of_mem _ hp))).mdifferentiableAt
          one_ne_zero
    have hchain : mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v =
        mfderiv W.model 𝓘(ℝ, ℝ) η (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v) := by
      rw [mfderiv_comp p hηd hed]
      rfl
    have hz := e.mfderiv_height_invFunOn_mfderiv hp v
    have key : (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
        (show ℝ from v.2 0) =
        mvfderiv W.model (fun y => η y - ζ y) (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v) := by
      rw [mvfderiv_fun_sub hηd hζd, sub_apply]
      change _ = (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) η (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v)) -
        (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) ζ (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v))
      rw [hz, ← hchain]
    rw [key]
    calc _ ≤ ε' * Real.sqrt (g.inner (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
          (mfderiv halfCollarModel W.model e.toFun p v)) := h1 _
      _ ≤ ε' * (c * Real.sqrt (e.cusp.metric.inner p v v)) :=
          mul_le_mul_of_nonneg_left (hgH v) hε'0.le
      _ = (ε' * c) * Real.sqrt (e.cusp.metric.inner p v v) := by ring
      _ ≤ ε * Real.sqrt (e.cusp.metric.inner p v v) :=
          mul_le_mul_of_nonneg_right hεc (Real.sqrt_nonneg _)
  · calc _ ≤ ε' * Real.sqrt (g.inner (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v)
          (mfderiv halfCollarModel W.model e.toFun p v)) *
          Real.sqrt (g.inner (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p w)
            (mfderiv halfCollarModel W.model e.toFun p w)) := h2 _ _
      _ ≤ ε' * (c * Real.sqrt (e.cusp.metric.inner p v v)) *
          (c * Real.sqrt (e.cusp.metric.inner p w w)) := by
          gcongr
          · exact hgH v
          · exact hgH w
      _ = (ε' * c * c) * Real.sqrt (e.cusp.metric.inner p v v) *
          Real.sqrt (e.cusp.metric.inner p w w) := by ring
      _ = ε * Real.sqrt (e.cusp.metric.inner p v v) *
          Real.sqrt (e.cusp.metric.inner p w w) := by rw [hεcc]

end DifferentialGeometry.Geometry.Collapse

end MoveCollarHeightApproximation

section MoveCollarHeightGeometry

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Collapse

universe u

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
  {X : Set W.Carrier}

theorem CuspEmbedding.sqrt_cusp_inner_le (e : CuspEmbedding W g K δ X) (hδ : δ < 1)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (v : TangentSpace halfCollarModel p) :
    Real.sqrt (e.cusp.metric.inner p v v) ≤
      (Real.sqrt (1 - δ))⁻¹ * Real.sqrt (g.inner (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p v)
        (mfderiv halfCollarModel W.model e.toFun p v)) := by
  have h1 := e.one_sub_mul_le_pullback_inner hp v
  have hs : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  rw [le_inv_mul_iff₀ hs, ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt h1

theorem CuspEmbedding.exists_mfderiv_eq (e : CuspEmbedding W g K δ X) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) (u : TangentSpace W.model (e.toFun p)) :
    ∃ v : TangentSpace halfCollarModel p, mfderiv halfCollarModel W.model e.toFun p v = u := by
  obtain ⟨M, hM⟩ := e.isInvertible_mfderiv hp
  refine ⟨M.symm u, ?_⟩
  rw [← hM]
  exact M.apply_symm_apply u

theorem CuspEmbedding.abs_le_of_abs_mfderiv_le (e : CuspEmbedding W g K δ X) (hδ : δ < 1)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (L : TangentSpace W.model (e.toFun p) →L[ℝ] ℝ)
    {c : ℝ} (hc : 0 ≤ c)
    (hL : ∀ v : TangentSpace halfCollarModel p,
      |L (mfderiv halfCollarModel W.model e.toFun p v)| ≤
        c * Real.sqrt (e.cusp.metric.inner p v v))
    (u : TangentSpace W.model (e.toFun p)) :
    |L u| ≤ c * (Real.sqrt (1 - δ))⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) := by
  let T : TangentSpace halfCollarModel p →L[ℝ] TangentSpace W.model (e.toFun p) :=
    mfderiv halfCollarModel W.model e.toFun p
  have hT : Function.Surjective T := fun u => e.exists_mfderiv_eq hp u
  have hC : ∀ v, Real.sqrt (e.cusp.metric.inner p v v) ≤
      (Real.sqrt (1 - δ))⁻¹ * Real.sqrt (g.inner (e.toFun p) (T v) (T v)) :=
    fun v => e.sqrt_cusp_inner_le hδ hp v
  exact DifferentialGeometry.Analysis.abs_apply_le_of_surjective_comparison_of_weight
    T hT (C := (Real.sqrt (1 - δ))⁻¹) (c := c)
    (n := fun v => Real.sqrt (e.cusp.metric.inner p v v))
    (m := fun u => Real.sqrt (g.inner (e.toFun p) u u)) hC hc L hL u

theorem CuspEmbedding.abs_hessian_le_of_abs_mfderiv_le (e : CuspEmbedding W g K δ X)
    (hδ : δ < 1) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (f : W.Carrier → ℝ) {c : ℝ}
    (hc : 0 ≤ c)
    (hf : ∀ v w : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) f (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v)
          (mfderiv halfCollarModel W.model e.toFun p w)| ≤
        c * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p w w))
    (u w : TangentSpace W.model (e.toFun p)) :
    |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) f (e.toFun p)
        u w| ≤
      c * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) *
        Real.sqrt (g.inner (e.toFun p) w w) := by
  let T : TangentSpace halfCollarModel p →L[ℝ] TangentSpace W.model (e.toFun p) :=
    mfderiv halfCollarModel W.model e.toFun p
  have hT : Function.Surjective T := fun u => e.exists_mfderiv_eq hp u
  have hC : ∀ v, Real.sqrt (e.cusp.metric.inner p v v) ≤
      (Real.sqrt (1 - δ))⁻¹ * Real.sqrt (g.inner (e.toFun p) (T v) (T v)) :=
    fun v => e.sqrt_cusp_inner_le hδ hp v
  have hmain :=
    DifferentialGeometry.Analysis.abs_bilinear_le_of_surjective_comparison_of_weight
      T hT (C := (Real.sqrt (1 - δ))⁻¹) (c := c)
      (n := fun v => Real.sqrt (e.cusp.metric.inner p v v))
      (m := fun u => Real.sqrt (g.inner (e.toFun p) u u)) hC
      (fun _ => Real.sqrt_nonneg _) hc
      ((CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) f
        (e.toFun p)) hf u w
  have hs : Real.sqrt (1 - δ) * Real.sqrt (1 - δ) = 1 - δ :=
    Real.mul_self_sqrt (by linarith)
  have hinv : (Real.sqrt (1 - δ))⁻¹ * (Real.sqrt (1 - δ))⁻¹ = (1 - δ)⁻¹ := by
    rw [← mul_inv, hs]
  simpa [pow_two, hinv] using hmain

theorem CuspEmbedding.mfderiv_comp_sub_height (e : CuspEmbedding W g K δ X) {η : W.Carrier → ℝ}
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) η (e.toFun p))
    (v : TangentSpace halfCollarModel p) :
    (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) - (show ℝ from v.2 0) =
      mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
        (mfderiv halfCollarModel W.model e.toFun p v) := by
  set ζ : W.Carrier → ℝ := fun y => (invFunOn e.toFun cuspDomain y).2.val 0 with hζ
  have hed : MDifferentiableAt halfCollarModel W.model e.toFun p :=
    (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt (by simp)
  have hζd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) ζ (e.toFun p) :=
    (e.contMDiffOn_height.contMDiffAt
      (e.isOpen_image_openness.mem_nhds (mem_image_of_mem _ hp))).mdifferentiableAt
        one_ne_zero
  have hchain : mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v =
      mfderiv W.model 𝓘(ℝ, ℝ) η (e.toFun p) (mfderiv halfCollarModel W.model e.toFun p v) := by
    rw [mfderiv_comp p hηd hed]
    rfl
  have hz := e.mfderiv_height_invFunOn_mfderiv hp v
  rw [mvfderiv_fun_sub hηd hζd, sub_apply]
  change _ = (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) η (e.toFun p)
      (mfderiv halfCollarModel W.model e.toFun p v)) -
    (show ℝ from mfderiv W.model 𝓘(ℝ, ℝ) ζ (e.toFun p)
      (mfderiv halfCollarModel W.model e.toFun p v))
  rw [hz, ← hchain]

theorem CuspEmbedding.sub_height_derivative_bounds_of_contract (e : CuspEmbedding W g K δ X) (hδ0 : 0 ≤ δ)
    (hδ : δ < 1) {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε : ℝ} (hε : 0 ≤ ε)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (hC1 : ∀ v : TangentSpace halfCollarModel p,
      |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
          (show ℝ from v.2 0)| ≤ ε * Real.sqrt (e.cusp.metric.inner p v v))
    (hC2 : ∀ v w : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v)
          (mfderiv halfCollarModel W.model e.toFun p w)| ≤
        ε * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p w w)) :
    (∀ u : TangentSpace W.model (e.toFun p),
      |mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u| ≤
        ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u)) ∧
    ∀ u w : TangentSpace W.model (e.toFun p),
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u w| ≤
        ε * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) *
          Real.sqrt (g.inner (e.toFun p) w w) := by
  have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) η (e.toFun p) := (hη _).mdifferentiableAt (by simp)
  refine ⟨fun u => ?_, e.abs_hessian_le_of_abs_mfderiv_le hδ hp _ hε hC2⟩
  have h := e.abs_le_of_abs_mfderiv_le hδ hp
    (mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)) hε
    (fun v => by rw [← e.mfderiv_comp_sub_height hp hηd v]; exact hC1 v) u
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hε)
    (Real.sqrt_nonneg _))
  have hs0 : 0 < Real.sqrt (1 - δ) := Real.sqrt_pos.mpr (by linarith)
  have hs1 : Real.sqrt (1 - δ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hs : Real.sqrt (1 - δ) * Real.sqrt (1 - δ) = 1 - δ := Real.mul_self_sqrt (by linarith)
  have hinv : (1 - δ)⁻¹ = (Real.sqrt (1 - δ))⁻¹ * (Real.sqrt (1 - δ))⁻¹ := by
    rw [← mul_inv, hs]
  rw [hinv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr hs0.le) (one_le_inv₀ hs0 |>.mpr hs1)

theorem CuspEmbedding.abs_mvfderiv_sub_height_le (e : CuspEmbedding W g K δ X) (hδ : δ < 1)
    {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε : ℝ} (hε : 0 ≤ ε)
    {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (hC1 : ∀ v : TangentSpace halfCollarModel p,
      |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
          (show ℝ from v.2 0)| ≤ ε * Real.sqrt (e.cusp.metric.inner p v v))
    (u : TangentSpace W.model (e.toFun p)) :
    |mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u| ≤
      ε * (Real.sqrt (1 - δ))⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) := by
  have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) η (e.toFun p) := (hη _).mdifferentiableAt (by simp)
  exact e.abs_le_of_abs_mfderiv_le hδ hp
    (mvfderiv W.model (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)) hε
    (fun v => by rw [← e.mfderiv_comp_sub_height hp hηd v]; exact hC1 v) u

theorem cusp_inner_unitVertical (H : HyperbolicCusp) (p : CuspHalfSpace) :
    H.metric.inner p (((0, 0), EuclideanSpace.single 0 1) : TangentSpace halfCollarModel p)
      (((0, 0), EuclideanSpace.single 0 1) : TangentSpace halfCollarModel p) = 1 := by
  have h := cusp_inner_vertical H p
    (((0, 0), EuclideanSpace.single 0 1) : TangentSpace halfCollarModel p) rfl
  rw [h]
  simp

private theorem bcp01b_differential_coefficient_bound {δ ε : ℝ}
    (hδ : δ ≤ 1 / 1000) (hε : ε ≤ 1 / 1000) :
    ε * (Real.sqrt (1 - δ))⁻¹ + (Real.sqrt (1 - δ))⁻¹ ≤ 1 + 1 / 200 := by
  have hs : (0.9994 : ℝ) ≤ Real.sqrt (1 - δ) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [hδ])
  have hs0 : 0 < Real.sqrt (1 - δ) := lt_of_lt_of_le (by norm_num) hs
  have hsinv : (Real.sqrt (1 - δ))⁻¹ ≤ 1 / 0.9994 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hs
  have hi0 : 0 ≤ (Real.sqrt (1 - δ))⁻¹ := inv_nonneg.mpr hs0.le
  calc
    _ = (ε + 1) * (Real.sqrt (1 - δ))⁻¹ := (add_one_mul _ _).symm
    _ ≤ (1 / 1000 + 1) * (1 / 0.9994) :=
      mul_le_mul (add_le_add hε (le_refl (1 : ℝ))) hsinv hi0 (by norm_num)
    _ ≤ _ := by norm_num

private theorem bcp01b_differential_vertical_bounds {ε d : ℝ}
    (hε : ε ≤ 1 / 1000) (hd : |d - 1| ≤ ε) :
    1 - ε ≤ d ∧ 99 / 100 < d ∧ d < 101 / 100 := by
  rcases abs_le.mp hd with ⟨hlo, hhi⟩
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hε, hlo, hhi]

private theorem bcp01b_differential_add_bound {a b ε s q : ℝ}
    (h₁ : |a| ≤ ε * s * q) (h₂ : |b| ≤ s * q)
    (hc : ε * s + s ≤ 1 + 1 / 200) (hq : 0 ≤ q) :
    |a + b| ≤ (1 + 1 / 200) * q := by
  calc
    _ ≤ |a| + |b| := abs_add_le _ _
    _ ≤ ε * s * q + s * q := add_le_add h₁ h₂
    _ = (ε * s + s) * q := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hq

private theorem bcp01b_differential_witness_bound {δ ε d q : ℝ}
    (hδ : δ ≤ 1 / 1000) (hε : ε ≤ 1 / 1000) (hd : 1 - ε ≤ d)
    (hq : q ≤ 1 + δ) : 0 < d ∧ 199 / 200 * Real.sqrt q ≤ d := by
  have hsq : Real.sqrt q ≤ 1.0005 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith only [hq, hδ]
  constructor <;> linarith only [hsq, hd, hε]

theorem CuspEmbedding.smooth_height_differential_bounds_of_contract (e : CuspEmbedding W g K δ X)
    (hδ : δ ≤ 1 / 1000) {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) {p : CuspHalfSpace} (hp : p ∈ cuspDomain)
    (hC1 : ∀ v : TangentSpace halfCollarModel p,
      |(show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p v) -
          (show ℝ from v.2 0)| ≤ ε * Real.sqrt (e.cusp.metric.inner p v v)) :
    (∀ u : TangentSpace W.model (e.toFun p),
      |mvfderiv W.model η (e.toFun p) u| ≤ (1 + 1 / 200) * Real.sqrt (g.inner (e.toFun p) u u)) ∧
    (∃ u : TangentSpace W.model (e.toFun p), 0 < mvfderiv W.model η (e.toFun p) u ∧
      199 / 200 * Real.sqrt (g.inner (e.toFun p) u u) ≤ mvfderiv W.model η (e.toFun p) u) ∧
    99 / 100 < (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
        ((0, 0), EuclideanSpace.single 0 1)) ∧
      (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p
        ((0, 0), EuclideanSpace.single 0 1)) < 101 / 100 := by
  set ζ : W.Carrier → ℝ := fun y => (invFunOn e.toFun cuspDomain y).2.val 0 with hζ
  have hδ1 : δ < 1 := by linarith only [hδ]
  have hηd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) η (e.toFun p) := (hη _).mdifferentiableAt (by simp)
  have hζd : MDifferentiableAt W.model 𝓘(ℝ, ℝ) ζ (e.toFun p) :=
    (e.contMDiffOn_height.contMDiffAt
      (e.isOpen_image_openness.mem_nhds (mem_image_of_mem _ hp))).mdifferentiableAt
        one_ne_zero
  have hsplit : ∀ u : TangentSpace W.model (e.toFun p), mvfderiv W.model η (e.toFun p) u =
      mvfderiv W.model (fun y => η y - ζ y) (e.toFun p) u + mvfderiv W.model ζ (e.toFun p) u := by
    intro u
    rw [mvfderiv_fun_sub hηd hζd, sub_apply]
    exact (sub_add_cancel _ _).symm
  set dz : TangentSpace halfCollarModel p := ((0, 0), EuclideanSpace.single 0 1) with hdz
  have hH1 : e.cusp.metric.inner p dz dz = 1 := cusp_inner_unitVertical e.cusp p
  have hdz2 : dz.2 0 = 1 := by simp [hdz]
  have hvert := hC1 dz
  rw [hH1, Real.sqrt_one, mul_one, hdz2] at hvert
  dsimp only at hvert
  have hvertical := bcp01b_differential_vertical_bounds hε hvert
  have hcoef := bcp01b_differential_coefficient_bound hδ hε
  refine ⟨fun u => ?_, ?_, hvertical.2⟩
  · have h1 := e.abs_mvfderiv_sub_height_le hδ1 hη hε0 hp hC1 u
    have h2 := e.abs_mfderiv_height_invFunOn_le hδ1 hp u
    change |mvfderiv W.model ζ (e.toFun p) u| ≤ _ at h2
    rw [hsplit]
    exact bcp01b_differential_add_bound h1 h2 hcoef (Real.sqrt_nonneg _)
  · set u₀ := mfderiv halfCollarModel W.model e.toFun p dz with hu₀
    have hed : MDifferentiableAt halfCollarModel W.model e.toFun p :=
      (e.contMDiffOn.contMDiffAt (isOpen_cuspDomain.mem_nhds hp)).mdifferentiableAt (by simp)
    have hchain : (show ℝ from mfderiv halfCollarModel 𝓘(ℝ, ℝ) (η ∘ e.toFun) p dz) =
        mvfderiv W.model η (e.toFun p) u₀ := by
      rw [mfderiv_comp p hηd hed]
      rfl
    have hηu : mvfderiv W.model η (e.toFun p) u₀ ≥ 1 - ε := by
      rw [← hchain]
      exact hvertical.1
    have hgu : g.inner (e.toFun p) u₀ u₀ ≤ 1 + δ := by
      have h := e.pullback_inner_vertical_le hp dz rfl
      rwa [hdz2, one_pow, mul_one] at h
    exact ⟨u₀, bcp01b_differential_witness_bound hδ hε hηu hgu⟩

theorem CuspEmbedding.hessian_eq_add_height (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0) (u w : TangentSpace W.model (e.toFun p)) :
    (CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η (e.toFun p) u w =
      (CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u w +
        (CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p) u w := by
  have hζ : ContMDiffAt W.model 𝓘(ℝ, ℝ) 2 (fun y => (invFunOn e.toFun cuspDomain y).2.val 0)
      (e.toFun p) :=
    (e.contMDiffAt_height_of_pos hp hz).of_le (by exact_mod_cast Nat.succ_le_succ hK)
  have hη2 : ContMDiffAt W.model 𝓘(ℝ, ℝ) 2 η (e.toFun p) :=
    (hη _).of_le (by simp)
  have h := DifferentialGeometry.Geometry.Connection.hessian_add_apply_of_contMDiffAt
    (g := g) (hη2.sub hζ) hζ u w
  have hfun : (fun y => (η y - (invFunOn e.toFun cuspDomain y).2.val 0) +
      (invFunOn e.toFun cuspDomain y).2.val 0) = η := funext fun y => by ring
  rw [hfun] at h
  exact h

theorem CuspEmbedding.abs_hessian_smooth_height_le_of_contract (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    (hδ : δ < 1) {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε c : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c) {p : CuspHalfSpace} (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0)
    (hC2 : ∀ v w : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v)
          (mfderiv halfCollarModel W.model e.toFun p w)| ≤
        ε * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p w w))
    (hζ : ∀ a b : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p a)
          (mfderiv halfCollarModel W.model e.toFun p b)| ≤
        c * Real.sqrt (e.cusp.metric.inner p a a) * Real.sqrt (e.cusp.metric.inner p b b))
    (u w : TangentSpace W.model (e.toFun p)) :
    |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η (e.toFun p) u w| ≤
      (ε + c) * (1 - δ)⁻¹ * Real.sqrt (g.inner (e.toFun p) u u) *
        Real.sqrt (g.inner (e.toFun p) w w) := by
  refine e.abs_hessian_le_of_abs_mfderiv_le hδ hp η (add_nonneg hε hc) (fun v v' => ?_) u w
  rw [e.hessian_eq_add_height hK hη hp hz]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ ε * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p v' v') +
        c * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p v' v') :=
        add_le_add (hC2 v v') (hζ v v')
    _ = _ := by ring

theorem CuspEmbedding.abs_hessian_smooth_height_le_three_halves_of_contract (e : CuspEmbedding W g K δ X) (hK : 1 ≤ K)
    (hδ : δ ≤ 1 / 1000) {η : W.Carrier → ℝ} (hη : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ η) {ε c : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) (hc0 : 0 ≤ c) (hc : c ≤ 1) {p : CuspHalfSpace}
    (hp : p ∈ cuspDomain) (hz : 0 < p.2.val 0)
    (hC2 : ∀ v w : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => η y - (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p v)
          (mfderiv halfCollarModel W.model e.toFun p w)| ≤
        ε * Real.sqrt (e.cusp.metric.inner p v v) * Real.sqrt (e.cusp.metric.inner p w w))
    (hζ : ∀ a b : TangentSpace halfCollarModel p,
      |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g)
          (fun y => (invFunOn e.toFun cuspDomain y).2.val 0) (e.toFun p)
          (mfderiv halfCollarModel W.model e.toFun p a)
          (mfderiv halfCollarModel W.model e.toFun p b)| ≤
        c * Real.sqrt (e.cusp.metric.inner p a a) * Real.sqrt (e.cusp.metric.inner p b b))
    (u w : TangentSpace W.model (e.toFun p)) :
    |(CovariantDerivative.trivial W.model W.Carrier ℝ).hessian (leviCivitaConnection g) η (e.toFun p) u w| ≤
      3 / 2 * Real.sqrt (g.inner (e.toFun p) u u) * Real.sqrt (g.inner (e.toFun p) w w) := by
  refine (e.abs_hessian_smooth_height_le_of_contract hK (by linarith only [hδ]) hη hε0 hc0 hp hz hC2 hζ u w).trans ?_
  have hu := Real.sqrt_nonneg (g.inner (e.toFun p) u u)
  have hw := Real.sqrt_nonneg (g.inner (e.toFun p) w w)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hu) hw
  have h1 : (1 - δ)⁻¹ ≤ 1000 / 999 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [hδ]) (by norm_num)]
    linarith only [hδ]
  have h2 : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.mpr (by linarith only [hδ])
  calc
    _ ≤ (1 / 1000 + 1) * (1000 / 999) :=
      mul_le_mul (add_le_add hε hc) h1 h2 (by norm_num)
    _ ≤ _ := by norm_num

end DifferentialGeometry.Geometry.Collapse

end MoveCollarHeightGeometry

end

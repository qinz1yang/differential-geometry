module

public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimFibreGraphApplications
public import DifferentialGeometry.Geometry.Metric.Splitting.LineVelocity
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimSurfaceFactor
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Analysis.LinearAlgebra.Splitting
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelEmbedding
public import DifferentialGeometry.Geometry.Metric.Approximation.SplittingFactorCompactness
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimProductModel
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.BufferComparison
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Finite.LConsMergeNoncompact
public import DifferentialGeometry.Geometry.Collapse.SimultaneousAnnularProduction
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Geometry.Metric.Splitting.CompactCylinder
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume

public section

set_option autoImplicit false

noncomputable section

section MoveSlimFibreProjection

open Bundle Set Filter Function Metric WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

attribute [local instance] SlimSurfaceFactor.instMetricS SlimSurfaceFactor.instChartedS
  SlimSurfaceFactor.instManifoldS SlimSurfaceFactor.instBundleS SlimSurfaceFactor.instRiemannianS

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P2" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
  {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
  {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
  {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
  {c : SlimChart g hEnorm Δ σ α} {K : ℕ}

theorem SlimChart.mdifferentiableAt_coord_of_mem_ball (c : SlimChart g hEnorm Δ σ α) {m : M}
    (hm : m ∈ ball p (10 ^ 6 * Δ)) : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord m :=
  (c.contMDiffOn_coord.contMDiffAt (c.isOpen_domain.mem_nhds
    (c.closedBall_subset_domain (ball_subset_closedBall hm)))).mdifferentiableAt (by simp)

namespace SlimProductModel

variable (P : SlimProductModel c K)

theorem fst_apply_symm_toLp (s : ℝ) (w : P.W) : (P.e (P.e.symm (toLp 2 (s, w)))).fst = s := by
  rw [P.e.apply_symm_apply]; rfl

theorem snd_apply_symm_toLp (s : ℝ) (w : P.W) : (P.e (P.e.symm (toLp 2 (s, w)))).snd = w := by
  rw [P.e.apply_symm_apply]; rfl

theorem exists_cylinder_of_coord_eq_zero (hΔ : 0 < Δ) {m : M} (hm : m ∈ ball p (10 ^ 6 * Δ))
    (h0 : c.coord m = 0) :
    ∃ x : P.N, |(P.e x).fst| < 93 / 100 * (10 ^ 6 * Δ) ∧ x ∈ P.j.source ∧ P.j x = m ∧
      m ∈ P.j.target ∧ P.j.symm m = x := by
  obtain ⟨x, hx, rfl⟩ := P.fibres m hm (by rw [h0, abs_zero]; positivity)
  have hxs : x ∈ P.j.source := P.cylinder_subset (show |(P.e x).fst| ≤ _ by linarith)
  exact ⟨x, hx, hxs, rfl, P.j.map_source hxs, P.j.left_inv hxs⟩

theorem mdifferentiableAt_coord_comp (hK : 1 ≤ K) {x : P.N}
    (hx : |(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ)) :
    MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => c.coord (P.j y)) x :=
  (c.mdifferentiableAt_coord_of_mem_ball (P.cylinder x hx).1).comp x
    (P.j.mdifferentiableAt (by exact_mod_cast (show K ≠ 0 by omega)) (P.cylinder_subset hx))

theorem strictMonoOn_coord_line (hK : 4 ≤ K) (hΔ : 0 < Δ) (w : P.W) :
    StrictMonoOn (fun s => c.coord (P.j (P.e.symm (toLp 2 (s, w)))))
      (Icc (-(95 / 100 * (10 ^ 6 * Δ))) (95 / 100 * (10 ^ 6 * Δ))) := by
  have hr : (2 : ℕ∞) ≤ ((K - 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ K - 2 by omega)
  have hℓ : (0 : ℝ) < 2 * (10 ^ 6 * Δ) := by positivity
  refine DifferentialGeometry.Geometry.strictMonoOn_comp_splitting_line P.G hr P.enorm P.e hℓ P.V P.vertical
    (f := fun y => c.coord (P.j y)) w (fun s hs => P.mdifferentiableAt_coord_comp (by omega) ?_)
    (fun s hs => ?_)
  · rw [fst_apply_symm_toLp]; exact abs_le.mpr hs
  · have hx : |(P.e (P.e.symm (toLp 2 (s, w)))).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) := by
      rw [fst_apply_symm_toLp]; exact abs_le.mpr hs
    exact lt_trans (show (0 : ℝ) < 3 / 4 by norm_num) (P.cylinder _ hx).2.2.1

theorem mfderiv_fst_vertical (x : P.N) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x => (P.e x).fst) x (P.V x) = (1 : ℝ) := by
  rw [← mvfderiv_eq_mfderiv]
  exact P.dt_vertical x

theorem mfderiv_coord_vertical_ne_zero (hK : 1 ≤ K) {x : P.N}
    (hx : |(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ)) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord (P.j x)
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j x (P.V x)) ≠ (0 : ℝ) := by
  have hpos : (3 : ℝ) / 4 < mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => c.coord (P.j z)) x (P.V x) := by
    rw [← mvfderiv_eq_mfderiv]
    exact (P.cylinder x hx).2.2.1
  have h := mfderiv_comp x (c.mdifferentiableAt_coord_of_mem_ball (P.cylinder x hx).1)
    (P.j.mdifferentiableAt (by exact_mod_cast (show K ≠ 0 by omega)) (P.cylinder_subset hx))
  have h3 : (fun z => c.coord (P.j z)) = c.coord ∘ P.j := rfl
  rw [h3, h] at hpos
  exact (lt_trans (show (0 : ℝ) < 3 / 4 by norm_num) hpos).ne'

theorem mfderiv_comp_symm_apply (hK : 1 ≤ K) {m : M} (hm : m ∈ P.j.target)
    (a : TangentSpace 𝓘(ℝ, E3) m) :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j (P.j.symm m) (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j.symm m a) = a := by
  have hK0 : (K : ℕ∞ω) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have h := mfderiv_comp m (P.j.mdifferentiableAt hK0 (P.j.map_target hm))
    (P.j.symm.mdifferentiableAt hK0 hm)
  have hev : (P.j ∘ P.j.symm) =ᶠ[𝓝 m] id :=
    Filter.eventually_of_mem (P.j.open_target.mem_nhds hm) fun z hz => P.j.right_inv hz
  have h2 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) (P.j ∘ P.j.symm) m = mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) id m :=
    hev.mfderiv_eq
  have h3 := h.symm.trans (h2.trans mfderiv_id)
  exact congrArg (fun L => L a) h3

end SlimProductModel

namespace SlimSurfaceFactor

private theorem exists_zero_of_abs_sub_lt {b ε : ℝ} {h : ℝ → ℝ}
    (hb : 0 ≤ b) (hε : ε < b) (hcont : ContinuousOn h (Icc (-b) b))
    (hval : ∀ t ∈ Icc (-b) b, |h t - t| < ε) :
    ∃ t ∈ Icc (-b) b, h t = 0 := by
  have hbb : -b ≤ b := (neg_nonpos.mpr hb).trans hb
  have hlo : h (-b) < 0 := by
    have h1 := (abs_lt.mp (hval (-b) ⟨le_rfl, hbb⟩)).2
    linarith only [h1, hε]
  have hhi : 0 < h b := by
    have h1 := (abs_lt.mp (hval b ⟨hbb, le_rfl⟩)).1
    linarith only [h1, hε]
  exact intermediate_value_Icc hbb hcont ⟨hlo.le, hhi.le⟩

private theorem exists_coord_line_eq_zero (P : SlimProductModel c K) (hK : 1 ≤ K)
    (hΔ : 0 < Δ) (w : P.W) :
    ∃ t ∈ Icc (-(95 / 100 * (10 ^ 6 * Δ))) (95 / 100 * (10 ^ 6 * Δ)),
      c.coord (P.j (P.e.symm (toLp 2 (t, w)))) = 0 := by
  set b : ℝ := 95 / 100 * (10 ^ 6 * Δ) with hb
  have hb0 : 0 < b := by positivity
  have hεb : 2 * (Δ / 100) < b := by
    dsimp [b]
    linarith only [hΔ]
  let h : ℝ → ℝ := fun t => c.coord (P.j (P.e.symm (toLp 2 (t, w))))
  have hcyl' : ∀ t ∈ Icc (-b) b, |(P.e (P.e.symm (toLp 2 (t, w)))).fst| ≤ b := by
    intro t ht; rw [SlimProductModel.fst_apply_symm_toLp]; exact abs_le.mpr ht
  have hline : Continuous fun t : ℝ => P.e.symm (toLp 2 (t, w)) :=
    P.e.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ P.W).comp
      (continuous_id.prodMk continuous_const))
  have hcont : ContinuousOn h (Icc (-b) b) := by
    intro t ht
    have hcoord : ContinuousAt (fun x : P.N => c.coord (P.j x))
        (P.e.symm (toLp 2 (t, w))) :=
      (P.mdifferentiableAt_coord_comp hK (hcyl' t ht)).continuousAt
    exact (ContinuousAt.comp (f := fun t : ℝ => P.e.symm (toLp 2 (t, w)))
      hcoord hline.continuousAt).continuousWithinAt
  have hval : ∀ t ∈ Icc (-b) b, |h t - t| < 2 * (Δ / 100) := by
    intro t ht
    have h1 := (P.cylinder _ (hcyl' t ht)).2.1
    rw [SlimProductModel.fst_apply_symm_toLp] at h1
    exact h1
  exact exists_zero_of_abs_sub_lt hb0.le hεb hcont hval

variable {P : SlimProductModel c K} (Q : SlimSurfaceFactor P)

theorem contMDiff_proj : ContMDiff 𝓘(ℝ, E3) (𝓡 2) K (fun x : P.N => Q.ψ.symm (P.e x).snd) :=
  contMDiff_snd.comp Q.product_symm_contMDiff

theorem eq_of_proj_eq (hK : 4 ≤ K) (hΔ : 0 < Δ) {m₁ m₂ : M} (hm₁ : m₁ ∈ ball p (10 ^ 6 * Δ))
    (h₁ : c.coord m₁ = 0) (hm₂ : m₂ ∈ ball p (10 ^ 6 * Δ)) (h₂ : c.coord m₂ = 0)
    (h : Q.ψ.symm (P.e (P.j.symm m₁)).snd = Q.ψ.symm (P.e (P.j.symm m₂)).snd) : m₁ = m₂ := by
  obtain ⟨x₁, hx₁, -, rfl, -, hs₁⟩ := P.exists_cylinder_of_coord_eq_zero hΔ hm₁ h₁
  obtain ⟨x₂, hx₂, -, rfl, -, hs₂⟩ := P.exists_cylinder_of_coord_eq_zero hΔ hm₂ h₂
  rw [hs₁, hs₂] at h
  have hsnd : (P.e x₁).snd = (P.e x₂).snd := Q.ψ.symm.injective h
  have hx₁' : P.e.symm (toLp 2 ((P.e x₁).fst, (P.e x₁).snd)) = x₁ := P.e.symm_apply_apply x₁
  have hx₂' : P.e.symm (toLp 2 ((P.e x₂).fst, (P.e x₁).snd)) = x₂ := by
    rw [hsnd]; exact P.e.symm_apply_apply x₂
  have hm1 : (P.e x₁).fst ∈ Icc (-(95 / 100 * (10 ^ 6 * Δ))) (95 / 100 * (10 ^ 6 * Δ)) :=
    abs_le.mp (by linarith)
  have hm2 : (P.e x₂).fst ∈ Icc (-(95 / 100 * (10 ^ 6 * Δ))) (95 / 100 * (10 ^ 6 * Δ)) :=
    abs_le.mp (by linarith)
  have hfst : (P.e x₁).fst = (P.e x₂).fst := by
    refine (P.strictMonoOn_coord_line hK hΔ (P.e x₁).snd).injOn hm1 hm2 ?_
    rw [hx₁', hx₂', h₁, h₂]
  rw [← hx₁', ← hx₂', hfst]

theorem exists_proj_eq (hK : 1 ≤ K) (hΔ : 0 < Δ) (s : Q.S) :
    ∃ m ∈ ball p (10 ^ 6 * Δ), c.coord m = 0 ∧ Q.ψ.symm (P.e (P.j.symm m)).snd = s := by
  let w := Q.ψ s
  obtain ⟨t₀, ht₀, hzero⟩ := exists_coord_line_eq_zero P hK hΔ w
  have hcyl : |(P.e (P.e.symm (toLp 2 (t₀, w)))).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) := by
    rw [SlimProductModel.fst_apply_symm_toLp]
    exact abs_le.mpr ht₀
  refine ⟨P.j (P.e.symm (toLp 2 (t₀, w))), (P.cylinder _ hcyl).1, hzero, ?_⟩
  have hl : P.j.symm (P.j (P.e.symm (toLp 2 (t₀, w)))) = P.e.symm (toLp 2 (t₀, w)) :=
    P.j.left_inv (P.cylinder_subset hcyl)
  rw [hl, SlimProductModel.snd_apply_symm_toLp]
  exact Q.ψ.symm_apply_apply s

theorem eq_zero_of_mfderiv_fst_snd (hK : 1 ≤ K) (x : P.N) (b : TangentSpace 𝓘(ℝ, E3) x)
    (hb1 : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x => (P.e x).fst) x b = 0)
    (hb2 : mfderiv 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd) x b = 0) : b = 0 := by
  have hK0 : (K : ℕ∞ω) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  let Pq : P.N → ℝ × Q.S := fun x => ((P.e x).fst, Q.ψ.symm (P.e x).snd)
  let Ψ' : ℝ × Q.S → P.N := fun q => P.e.symm (toLp 2 (q.1, Q.ψ q.2))
  have hid : Ψ' ∘ Pq = id := by
    funext x
    change P.e.symm (toLp 2 ((P.e x).fst, Q.ψ (Q.ψ.symm (P.e x).snd))) = x
    rw [Q.ψ.apply_symm_apply]
    exact P.e.symm_apply_apply x
  have hPqd : MDifferentiableAt 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod (𝓡 2)) Pq x :=
    (Q.product_symm_contMDiff x).mdifferentiableAt hK0
  have htd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x => (P.e x).fst) x :=
    (contMDiff_fst.comp Q.product_symm_contMDiff x).mdifferentiableAt hK0
  have hprd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd) x :=
    (Q.contMDiff_proj x).mdifferentiableAt hK0
  have hΨd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Ψ' (Pq x) :=
    (Q.product_contMDiff _).mdifferentiableAt hK0
  have hc := mfderiv_comp x hΨd hPqd
  rw [hid, mfderiv_id] at hc
  have hPqb : mfderiv 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod (𝓡 2)) Pq x b = 0 := by
    have h := mfderiv_prodMk htd hprd
    change mfderiv 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun x => ((P.e x).fst, Q.ψ.symm (P.e x).snd)) x b = 0
    rw [h]
    exact Prod.ext hb1 hb2
  have h := congrArg (fun L => L b) hc
  change b = mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Ψ' (Pq x)
    (mfderiv 𝓘(ℝ, E3) (𝓘(ℝ, ℝ).prod (𝓡 2)) Pq x b) at h
  rw [hPqb, map_zero] at h
  exact h

theorem mfderiv_proj_vertical (hK : 4 ≤ K) (hΔ : 0 < Δ) (x : P.N) :
    mfderiv 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd) x (P.V x) = 0 := by
  have hr : (2 : ℕ∞) ≤ ((K - 2 : ℕ) : ℕ∞) := by exact_mod_cast (show 2 ≤ K - 2 by omega)
  have hℓ : (0 : ℝ) < 2 * (10 ^ 6 * Δ) := by positivity
  exact mfderiv_vertical_eq_zero_of_const_on_lines P.G hr P.enorm P.e hℓ P.V P.vertical
    ((Q.contMDiff_proj x).mdifferentiableAt (by exact_mod_cast (show K ≠ 0 by omega)))
    fun s => congrArg Q.ψ.symm (SlimProductModel.snd_apply_symm_toLp P s (P.e x).snd)

theorem eq_zero_of_mfderiv_coord_proj (hK : 4 ≤ K) (hΔ : 0 < Δ) {m : M}
    (hm : m ∈ ball p (10 ^ 6 * Δ)) (h0 : c.coord m = 0) (a : TangentSpace 𝓘(ℝ, E3) m)
    (ha : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord m a = 0)
    (hb : mfderiv 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd) (P.j.symm m)
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j.symm m a) = 0) : a = 0 := by
  obtain ⟨x, hx, -, hjx, hmt, hjs⟩ := P.exists_cylinder_of_coord_eq_zero hΔ hm h0
  have hxb : |(P.e (P.j.symm m)).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) := by rw [hjs]; linarith
  have hηv0 := P.mfderiv_coord_vertical_ne_zero (by omega) hxb
  have hkey : ∀ m' : M, m' = m → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord m'
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j (P.j.symm m) (P.V (P.j.symm m))) ≠ (0 : ℝ) →
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord m
      (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j (P.j.symm m) (P.V (P.j.symm m))) ≠ (0 : ℝ) := by
    intro m' hm' h
    rw [hm'] at h
    exact h
  have hηv := hkey _ (P.j.right_inv hmt) hηv0
  exact DifferentialGeometry.Analysis.eq_zero_of_mfderiv_eq_zero_on_vertical LinearMap.id
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord m).toLinearMap
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j.symm m).toLinearMap
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j (P.j.symm m)).toLinearMap
    (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun x => (P.e x).fst) (P.j.symm m)).toLinearMap
    (mfderiv 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd) (P.j.symm m)).toLinearMap
    (P.V (P.j.symm m)) injective_id a ha (P.mfderiv_comp_symm_apply (by omega) hmt)
    (Q.eq_zero_of_mfderiv_fst_snd (by omega) _) (Q.mfderiv_proj_vertical hK hΔ _)
    (P.mfderiv_fst_vertical _) hηv hb

end SlimSurfaceFactor

end DifferentialGeometry.Geometry.Collapse

end MoveSlimFibreProjection

section MoveSlimModelComparisonThreshold

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] SlimProductModel.instMetricN SlimProductModel.instChartedN
  SlimProductModel.instManifoldN SlimProductModel.instProperN SlimProductModel.instConnectedN
  SlimProductModel.instBundleN SlimProductModel.instRiemannianN SlimProductModel.instMetricW
  SlimProductModel.instCompactW

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u w

private theorem exists_pos_threshold_of_no_counterexample_sequence (Q : ℝ → Prop)
    (h : ∀ (β : ℕ → ℝ), (∀ n, 0 < β n) →
      (∀ n, β n < 1 / ((n : ℝ) + 1)) → (∀ n, ¬ Q (β n)) → False) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ → Q β := by
  by_contra hcon
  push Not at hcon
  choose β hβ0 hβlt hQ using
    fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) (by positivity)
  exact h β hβ0 hβlt hQ

theorem slimChart_model_comparison_threshold_aux {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ∀ o : ManifoldOrientation (𝓡 3) M 3, ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) →
        ∀ (Y : Type w) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        ∀ c : SlimChart g hEnorm Δ σ α, Nonempty {P : SlimProductModel c K //
          (∃ oN : ManifoldOrientation (𝓡 3) P.N 3, ∀ (x : P.N) (hx : x ∈ P.j.source),
            Orientation.map (Fin 3)
              ((P.j.isLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (K : ℕ∞ω) hx).mfderivToContinuousLinearEquiv
                (by exact_mod_cast (show K ≠ 0 by omega))).toLinearEquiv (oN.orientation x) =
              o.orientation (P.j x)) ∧
          closedBall P.q R ⊆ P.j.source ∧
          (∀ x y : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ R) →
            (|(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist y P.q ≤ R) →
            |dist (P.j x) (P.j y) - dist x y| < ε) ∧
          ∃ (S : Finset P.N) (L : P.N → Set E3),
            (∀ x ∈ S, IsCompact (L x) ∧ L x ⊆ (extChartAt 𝓘(ℝ, E3) x).target ∧
              (extChartAt 𝓘(ℝ, E3) x).symm '' L x ⊆ P.j.source ∧
              ∀ k ≤ K - 1, ∀ y ∈ L x, Analysis.Calculus.MapConvergence.mapDerivNorm k
                (pullbackMetricCoefficients g ((P.j : P.N → M) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
                (chartCoeff P.G x) y ≤ ε) ∧
            ∀ x : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ R) →
              ∃ x' ∈ S, x ∈ (extChartAt 𝓘(ℝ, E3) x').source ∧
                extChartAt 𝓘(ℝ, E3) x' x ∈ interior (L x')} := by
  classical
  have hK4 : 4 ≤ K := by omega
  apply exists_pos_threshold_of_no_counterexample_sequence
  intro β hβ0 hβlt hcounterexample
  push Not at hcounterexample
  choose M iMet iCh iMan iSig iT2 iCo iCon iRB iRM iCRB g hEnorm o p hvol hcurv hsec
    Y iY y₀ α hD c hneg using hcounterexample
  have hβ : Tendsto β atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => (hβ0 n).le)
      (Eventually.of_forall fun n => (hβlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b) :=
    fun n => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (g n) (hEnorm n)
  have hball : ∀ n R, riemannianBallOf (g n) (p n) R = ball (p n) R :=
    fun n R => DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm (g n) (hEnorm n) (p n) R
  have hL : Tendsto (fun n => (β n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hβ, Eventually.of_forall hβ0⟩).inv_tendsto_nhdsGT_zero
  have hη : Tendsto (fun n => β n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hβ.pow 2
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, oN, hprop, hconn, hRiem, -, hbase, hexh, hconv, hdist,
      hcov, -, hor, hsecG, W, mW, w, _hWp, -, e, he, hU⟩ :=
    Compactness.CheegerGromov.Finite.exists_lcons_merge_noncompact_oriented K hK4 hr hv A g hmetric p o
      (Eventually.of_forall fun n => by rw [hball]; exact hvol n)
      (fun R hR => by
        filter_upwards [hL.eventually (eventually_gt_atTop R)] with n hn k hk y hy
        rw [hball] at hy
        exact hcurv n R hR hn k hk y hy)
      hη hL (Eventually.of_forall fun n y hy => by rw [hball] at hy; exact hsec n y hy) α hβ
  let _ := mN
  let _ := cN
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ := mW
  have _ : Nonempty W := ⟨w⟩
  have hpt : ∀ i, j i q = p (φ i) := fun i => (hbase i).2
  have hU' : ∀ C : Set N, IsCompact C →
      TendstoUniformlyOn (fun i x => ((α (φ i)).toFun (j i x)).fst) (fun x => (e x).fst) atTop C :=
    fun C hC => hU C hC.isBounded
  have hβφ : Tendsto (fun i => β (φ i)) atTop (𝓝 0) := hβ.comp hφ.tendsto_atTop
  have hcompW : CompactSpace W := DifferentialGeometry.Geometry.Metric.Approximation.compactSpace_splitting_factor_of_limit q
    (fun i => (j i : N → M (φ i))) (fun i => p (φ i)) hpt hdist (fun i => α (φ i)) hβφ
    (fun i => hD (φ i)) e hU'
  have hDW : ∀ a b : W, dist a b ≤ 10 ^ 3 * Δ := DifferentialGeometry.Geometry.Metric.Approximation.splitting_factor_dist_le_of_limit q
    (fun i => (j i : N → M (φ i))) (fun i => p (φ i)) hpt hdist (fun i => α (φ i)) hβφ
    (fun i => hD (φ i)) e hU'
  have hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M (φ i)) '' ball q b := by
    intro a b ha hab
    filter_upwards [hcov a b ha hab] with i hi
    rw [hpt i]
    exact hi
  have he0 : (e q).fst = 0 := by rw [he]; rfl
  obtain ⟨V, hVdir, hdt, hev⟩ := eventually_slimChart_model_embedding (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK4)
    (finiteMetricReindex K hK4 G) (finiteMetricReindex_enorm K hK4 G) (fun i => g (φ i))
    (fun i => hEnorm (φ i)) (fun i => hmetric (φ i)) (by omega : 2 ≤ K) q j hexh
    (fun x L hL hLt => (hconv x L hL hLt).mono_order (by omega)) hdist hcover e hΔ hσ hσ1 hDW
    (fun i => α (φ i)) (fun i => c (φ i)) hpt hU'
  let B : Set N := {x | |(e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x q ≤ R}
  have hB : IsCompact B :=
    (isCompact_splitting_cylinder e (95 / 100 * (10 ^ 6 * Δ))).union (isCompact_closedBall q R)
  obtain ⟨S, Lp, hLp, hLcov, hcmp⟩ := Compactness.CheegerGromov.Finite.eventually_buffer_chart_comparison (fun i => g (φ i)) G j
    hexh hconv hB hε
  have hdB := Compactness.CheegerGromov.Finite.eventually_abs_dist_sub_lt_of_isBounded (fun i => (j i : N → M (φ i))) q hdist
    hB.isBounded hε
  obtain ⟨i, ⟨⟨⟨⟨hcl, hfib⟩, hsrc⟩, hcmpi⟩, hdBi⟩, hori⟩ :=
    ((((hev.and (hexh _ (isCompact_splitting_cylinder e (95 / 100 * (10 ^ 6 * Δ))))).and
      hcmp).and hdB).and hor).exists
  let P : SlimProductModel (c (φ i)) K :=
    { N := N
      instMetricN := mN
      instChartedN := cN
      instManifoldN := hMN
      instProperN := hprop
      instConnectedN := hconn
      instBundleN := ⟨G.toRiemannianMetric⟩
      instRiemannianN := hRiem
      G := finiteMetricReindex K hK4 G
      enorm := finiteMetricReindex_enorm K hK4 G
      sectional_nonneg := fun x v w => hsecG x v w
      W := W
      instMetricW := mW
      instCompactW := hcompW
      factor_dist := hDW
      e := e
      V := V
      vertical := hVdir
      dt_vertical := hdt
      j := j i
      q := q
      q_mem := (hbase i).1
      j_q := (hbase i).2
      t_q := he0
      cylinder_subset := hsrc
      cylinder := hcl
      fibres := hfib }
  exact (hneg (φ i)).false ⟨P, ⟨oN, hori⟩, fun x hx => hcmpi.1 (Or.inr hx),
    fun x y hx hy => hdBi x hx y hy, S, Lp,
    fun x hx => ⟨(hLp x hx).1, (hLp x hx).2, (hcmpi.2 x hx).1, (hcmpi.2 x hx).2⟩, hLcov⟩

theorem slimChart_model_comparison_threshold {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ∀ o : ManifoldOrientation (𝓡 3) M 3, ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) →
        ∀ (Y : Type w) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        ∀ c : SlimChart g hEnorm Δ σ α, ∃ P : SlimProductModel c K,
          (∃ oN : ManifoldOrientation (𝓡 3) P.N 3, ∀ (x : P.N) (hx : x ∈ P.j.source),
            Orientation.map (Fin 3)
              ((P.j.isLocalDiffeomorphAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (K : ℕ∞ω) hx).mfderivToContinuousLinearEquiv
                (by exact_mod_cast (show K ≠ 0 by omega))).toLinearEquiv (oN.orientation x) =
              o.orientation (P.j x)) ∧
          closedBall P.q R ⊆ P.j.source ∧
          (∀ x y : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ R) →
            (|(P.e y).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist y P.q ≤ R) →
            |dist (P.j x) (P.j y) - dist x y| < ε) ∧
          ∃ (S : Finset P.N) (L : P.N → Set E3),
            (∀ x ∈ S, IsCompact (L x) ∧ L x ⊆ (extChartAt 𝓘(ℝ, E3) x).target ∧
              (extChartAt 𝓘(ℝ, E3) x).symm '' L x ⊆ P.j.source ∧
              ∀ k ≤ K - 1, ∀ y ∈ L x, Analysis.Calculus.MapConvergence.mapDerivNorm k
                (pullbackMetricCoefficients g ((P.j : P.N → M) ∘ (extChartAt 𝓘(ℝ, E3) x).symm))
                (chartCoeff P.G x) y ≤ ε) ∧
            ∀ x : P.N, (|(P.e x).fst| ≤ 95 / 100 * (10 ^ 6 * Δ) ∨ dist x P.q ≤ R) →
              ∃ x' ∈ S, x ∈ (extChartAt 𝓘(ℝ, E3) x').source ∧
                extChartAt 𝓘(ℝ, E3) x' x ∈ interior (L x') := by
  obtain ⟨β₀, hβ₀, h⟩ :=
    slimChart_model_comparison_threshold_aux.{u, w} hΔ hσ hσ1 K hK hr hv A hε R
  refine ⟨β₀, hβ₀, fun β hβ hββ₀ M _ _ _ _ _ _ _ _ _ _ g hEnorm o p hvol hcurv hsec Y _ y₀ α hD c => ?_⟩
  obtain ⟨⟨P, hP⟩⟩ := h β hβ hββ₀ M g hEnorm o p hvol hcurv hsec Y y₀ α hD c
  exact ⟨P, hP⟩

end DifferentialGeometry.Geometry.Collapse

end MoveSlimModelComparisonThreshold

section MoveSlimModelEmbeddingThreshold

open Bundle Set Filter Metric WithLp Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u w

theorem slimChart_model_embedding_threshold {Δ σ : ℝ} (hΔ : 1 ≤ Δ) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1 / 100) (K : ℕ) (hK : 5 ≤ K) {r v : ℝ} (hr : 0 < r) (hv : 0 < v)
    (A : ℝ → ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, 0 < β → β < β₀ →
      ∀ (M : Type u) [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
        [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E3) M)] [CompleteSpace M]
        [ConnectedSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        [IsRiemannianManifold 𝓘(ℝ, E3) M]
        [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
        (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g),
        ManifoldOrientation (𝓡 3) M 3 → ∀ p : M,
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) →
        (∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) →
        (∀ y ∈ ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) →
        ∀ (Y : Type w) [MetricSpace Y] (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) →
        ∀ c : SlimChart g hEnorm Δ σ α, Nonempty (SlimProductModel c K) := by
  by_contra hcon
  have hK4 : 4 ≤ K := by omega
  have hcounter (n : ℕ) :
      ∃ β : ℝ, 0 < β ∧ β < 1 / ((n : ℝ) + 1) ∧
        ∃ (M : Type u), Exists fun [MetricSpace M] =>
        Exists fun [ChartedSpace E3 M] => Exists fun [IsManifold 𝓘(ℝ, E3) ∞ M] =>
        Exists fun [SigmaCompactSpace M] =>
        Exists fun [T2Space (TangentBundle 𝓘(ℝ, E3) M)] =>
        Exists fun [CompleteSpace M] => Exists fun [ConnectedSpace M] =>
        Exists fun [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)] =>
        Exists fun [IsRiemannianManifold 𝓘(ℝ, E3) M] =>
        Exists fun [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)] =>
        ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, E3) M) (hEnorm : IsMetricNorm g)
          (o : ManifoldOrientation (𝓡 3) M 3) (p : M),
        ENNReal.ofReal v ≤ riemannianVolumeMeasure 𝓘(ℝ, E3) M g (ball p r) ∧
        (∀ R, 0 < R → R < β⁻¹ → ∀ k ≤ K, ∀ y ∈ ball p R, curvDerivNorm k g y ≤ A R) ∧
        (∀ y ∈ ball p β⁻¹, Comparison.SectionalBoundedBelowAt g y (-β ^ 2)) ∧
        ∃ (Y : Type w), Exists fun [MetricSpace Y] => ∃ (y₀ : Y)
          (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β),
        (∀ y z : Y, dist y z ≤ 10 ^ 3 * Δ) ∧
        ∃ c : SlimChart g hEnorm Δ σ α, ¬ Nonempty (SlimProductModel c K) := by
    by_contra hbad
    apply hcon
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
    intro β hβ0 hβlt M iMet iCh iMan iSig iT2 iCo iCon iRB iRM iCRB g hEnorm o p hvol hcurv
      hsec Y iY y₀ α hD c
    by_contra hmodel
    exact hbad ⟨β, hβ0, hβlt, M, iMet, iCh, iMan, iSig, iT2, iCo, iCon, iRB, iRM, iCRB,
      g, hEnorm, o, p, hvol, hcurv, hsec, Y, iY, y₀, α, hD, c, hmodel⟩
  choose β hβ0 hβlt M iMet iCh iMan iSig iT2 iCo iCon iRB iRM iCRB g hEnorm o p hvol hcurv hsec
    Y iY y₀ α hD c hneg using hcounter
  have hβ : Tendsto β atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun n => (hβ0 n).le)
      (Eventually.of_forall fun n => (hβlt n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hmetric : ∀ n a b, riemannianEDistOf (g n) a b = ENNReal.ofReal (dist a b) :=
    fun n => DifferentialGeometry.Geometry.Collapse.simultaneousMetricAlignment (g n) (hEnorm n)
  have hball : ∀ n R, riemannianBallOf (g n) (p n) R = ball (p n) R :=
    fun n R => DifferentialGeometry.Geometry.Metric.riemannianBallOf_eq_ball_of_isMetricNorm (g n) (hEnorm n) (p n) R
  have hL : Tendsto (fun n => (β n)⁻¹) atTop atTop :=
    (tendsto_nhdsWithin_iff.mpr ⟨hβ, Eventually.of_forall hβ0⟩).inv_tendsto_nhdsGT_zero
  have hη : Tendsto (fun n => β n ^ 2) atTop (𝓝 0) := by
    simpa using hβ.pow 2
  obtain ⟨φ, hφ, N, mN, cN, hMN, G, q, j, oN, hprop, hconn, hRiem, -, hbase, hexh, hconv, hdist,
      hcov, -, -, hsecG, W, mW, w, _hWp, -, e, he, hU⟩ :=
    Compactness.CheegerGromov.Finite.exists_lcons_merge_noncompact_oriented K hK4 hr hv A g hmetric p o
      (Eventually.of_forall fun n => by rw [hball]; exact hvol n)
      (fun R hR => by
        filter_upwards [hL.eventually (eventually_gt_atTop R)] with n hn k hk y hy
        rw [hball] at hy
        exact hcurv n R hR hn k hk y hy)
      hη hL (Eventually.of_forall fun n y hy => by rw [hball] at hy; exact hsec n y hy) α hβ
  let _ := mN
  let _ := cN
  let _ : RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x) := ⟨G.toRiemannianMetric⟩
  let _ := mW
  have _ : Nonempty W := ⟨w⟩
  have hpt : ∀ i, j i q = p (φ i) := fun i => (hbase i).2
  have hU' : ∀ C : Set N, IsCompact C →
      TendstoUniformlyOn (fun i x => ((α (φ i)).toFun (j i x)).fst) (fun x => (e x).fst) atTop C :=
    fun C hC => hU C hC.isBounded
  have hβφ : Tendsto (fun i => β (φ i)) atTop (𝓝 0) := hβ.comp hφ.tendsto_atTop
  have hcompW : CompactSpace W := DifferentialGeometry.Geometry.Metric.Approximation.compactSpace_splitting_factor_of_limit q
    (fun i => (j i : N → M (φ i))) (fun i => p (φ i)) hpt hdist (fun i => α (φ i)) hβφ
    (fun i => hD (φ i)) e hU'
  have hDW : ∀ a b : W, dist a b ≤ 10 ^ 3 * Δ := DifferentialGeometry.Geometry.Metric.Approximation.splitting_factor_dist_le_of_limit q
    (fun i => (j i : N → M (φ i))) (fun i => p (φ i)) hpt hdist (fun i => α (φ i)) hβφ
    (fun i => hD (φ i)) e hU'
  have hcover : ∀ a b : ℝ, 0 < a → a < b → ∀ᶠ i in atTop,
      ball (j i q) a ⊆ (j i : N → M (φ i)) '' ball q b := by
    intro a b ha hab
    filter_upwards [hcov a b ha hab] with i hi
    rw [hpt i]
    exact hi
  have he0 : (e q).fst = 0 := by rw [he]; rfl
  obtain ⟨V, hVdir, hdt, hev⟩ := eventually_slimChart_model_embedding (DifferentialGeometry.Analysis.two_le_natCast_sub_two_enat K hK4)
    (finiteMetricReindex K hK4 G) (finiteMetricReindex_enorm K hK4 G) (fun i => g (φ i))
    (fun i => hEnorm (φ i)) (fun i => hmetric (φ i)) (by omega : 2 ≤ K) q j hexh
    (fun x L hL hLt => (hconv x L hL hLt).mono_order (by omega)) hdist hcover e hΔ hσ hσ1 hDW
    (fun i => α (φ i)) (fun i => c (φ i)) hpt hU'
  obtain ⟨i, ⟨hcl, hfib⟩, hsrc⟩ :=
    (hev.and (hexh _ (isCompact_splitting_cylinder e (95 / 100 * (10 ^ 6 * Δ))))).exists
  exact hneg (φ i) ⟨
    { N := N
      instMetricN := mN
      instChartedN := cN
      instManifoldN := hMN
      instProperN := hprop
      instConnectedN := hconn
      instBundleN := ⟨G.toRiemannianMetric⟩
      instRiemannianN := hRiem
      G := finiteMetricReindex K hK4 G
      enorm := finiteMetricReindex_enorm K hK4 G
      sectional_nonneg := fun x v w => hsecG x v w
      W := W
      instMetricW := mW
      instCompactW := hcompW
      factor_dist := hDW
      e := e
      V := V
      vertical := hVdir
      dt_vertical := hdt
      j := j i
      q := q
      q_mem := (hbase i).1
      j_q := (hbase i).2
      t_q := he0
      cylinder_subset := hsrc
      cylinder := hcl
      fibres := hfib }⟩

end DifferentialGeometry.Geometry.Collapse

end MoveSlimModelEmbeddingThreshold

end

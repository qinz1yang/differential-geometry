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
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SlimModelProjectionGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface.SlimSurfaceFactorApplications
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.BijectiveDiffeomorph
public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.SmoothDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardType
public import DifferentialGeometry.Topology.Manifold.SmoothEmbedding

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function Metric WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.SmoothApproximation
open DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.SlimProductModel.instMetricN Collapse.SlimProductModel.instChartedN
  Collapse.SlimProductModel.instManifoldN Collapse.SlimProductModel.instProperN Collapse.SlimProductModel.instConnectedN
  Collapse.SlimProductModel.instBundleN Collapse.SlimProductModel.instRiemannianN Collapse.SlimProductModel.instMetricW
  Collapse.SlimProductModel.instCompactW

attribute [local instance] Collapse.SlimSurfaceFactor.instMetricS Collapse.SlimSurfaceFactor.instChartedS
  Collapse.SlimSurfaceFactor.instManifoldS Collapse.SlimSurfaceFactor.instBundleS Collapse.SlimSurfaceFactor.instRiemannianS

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P2" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

theorem slimSurfaceFactor_zeroFibre_diffeomorph {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    {c : Collapse.SlimChart g hEnorm Δ σ α} {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ) (P : Collapse.SlimProductModel c K)
    (Q : Collapse.SlimSurfaceFactor P) :
    let f := realSlabMap (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
      c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ)
    let z₀ : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) (905 * 10 ^ 3 * Δ) :=
      ⟨0, DifferentialGeometry.Topology.FiberBundle.zero_mem_normedBallOpens (by positivity)⟩
    let _ := regularFiberChartedSpace f z₀
      (contMDiff_realSlabMap isOpen_ball
        (c.contMDiffOn_coord.mono (ball_subset_closedBall.trans c.closedBall_subset_domain)) _)
      (fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball
        (c.contMDiffOn_coord.mono (ball_subset_closedBall.trans c.closedBall_subset_domain))
        c.regular x)
    Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Q.S) ∧
    (Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓡 2⟯ Metric.sphere (0 : E3) 1) ∨
      Nonempty ({x // f x = z₀} ≃ₘ⟮𝓘(ℝ, P2), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)⟯
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) := by
  intro f z₀ instF
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  have hcoordU : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ c.coord (ball p (10 ^ 6 * Δ)) :=
    c.contMDiffOn_coord.mono (ball_subset_closedBall.trans c.closedBall_subset_domain)
  have hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ f := contMDiff_realSlabMap isOpen_ball hcoordU _
  have hreg : ∀ x, f x = z₀ → Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) f x) :=
    fun x _ ↦ surjective_mfderiv_realSlabMap isOpen_ball hcoordU c.regular x
  let F := {x // f x = z₀}
  have hFman : IsManifold 𝓘(ℝ, P2) ∞ F := regularFiberIsManifold f z₀ hf hreg
  have hK0 : (K : ℕ∞ω) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hK1 : (1 : ℕ∞ω) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hKinf : (K : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  let ι : F → M := fun y => (((y : realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
    c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ))) : M)
  have hι : ContMDiff 𝓘(ℝ, P2) 𝓘(ℝ, E3) ∞ ι :=
    contMDiff_subtype_val.comp (contMDiff_regularFiberInclusion f z₀ hf hreg)
  have hιmem : ∀ y : F, ι y ∈ ball p (10 ^ 6 * Δ) ∧ c.coord (ι y) = 0 := by
    intro y
    refine ⟨(mem_realSlabOpens_iff.mp y.1.2).1, ?_⟩
    have h := congrArg Subtype.val y.2
    rw [realSlabMap_coe] at h
    exact h
  have hιtarget : ∀ y : F, ι y ∈ P.j.target := fun y =>
    (P.exists_cylinder_of_coord_eq_zero hΔ0 (hιmem y).1 (hιmem y).2).choose_spec.2.2.2.1
  let G : F → Q.S := fun y => Q.ψ.symm (P.e (P.j.symm (ι y))).snd
  have hG : ContMDiff 𝓘(ℝ, P2) (𝓡 2) K G := by
    intro y
    have h1 :=
      P.j.symm.contMDiffOn.contMDiffAt (P.j.symm.open_source.mem_nhds (hιtarget y))
    exact (Q.contMDiff_proj _).comp y (h1.comp y ((hι y).of_le hKinf))
  have hGinj : Injective G := fun y₁ y₂ h => Subtype.ext (Subtype.ext
    (Q.eq_of_proj_eq (by omega) hΔ0 (hιmem y₁).1 (hιmem y₁).2 (hιmem y₂).1 (hιmem y₂).2 h))
  have hGsurj : Surjective G := by
    intro s
    obtain ⟨m, hm, h0, hs⟩ := Q.exists_proj_eq (by omega) hΔ0 s
    have hmU : m ∈ realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
        c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) :=
      mem_realSlabOpens_iff.mpr ⟨hm, by rw [h0, abs_zero]; positivity⟩
    exact ⟨⟨⟨m, hmU⟩, Subtype.ext (by rw [realSlabMap_coe]; exact h0)⟩, hs⟩
  have hDG : ∀ y : F, Bijective (mfderiv 𝓘(ℝ, P2) (𝓡 2) G y) := by
    intro y
    have hιd : MDifferentiableAt 𝓘(ℝ, P2) 𝓘(ℝ, E3) ι y := (hι y).mdifferentiableAt (by simp)
    have hjsd := P.j.symm.mdifferentiableAt hK0 (hιtarget y)
    have hprd := (Q.contMDiff_proj (P.j.symm (ι y))).mdifferentiableAt hK0
    have hGd : ∀ u, mfderiv 𝓘(ℝ, P2) (𝓡 2) G y u =
        mfderiv 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd) (P.j.symm (ι y))
          (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) P.j.symm (ι y) (mfderiv 𝓘(ℝ, P2) 𝓘(ℝ, E3) ι y u)) := by
      intro u
      have h1 := mfderiv_comp y hjsd hιd
      have h2 := mfderiv_comp y hprd (hjsd.comp y hιd)
      exact (congrArg (fun L => L u) h2).trans
        (congrArg
          (fun v => mfderiv 𝓘(ℝ, E3) (𝓡 2) (fun x : P.N => Q.ψ.symm (P.e x).snd)
            (P.j.symm (ι y)) v)
          (congrArg (fun L => L u) h1))
    have hιinj : Injective (mfderiv 𝓘(ℝ, P2) 𝓘(ℝ, E3) ι y) := by
      have hv1 : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, E3)
          (Subtype.val : realSlabOpens (ball p (10 ^ 6 * Δ)) isOpen_ball c.coord
            c.lipschitz.continuous.continuousOn (905 * 10 ^ 3 * Δ) → M) (y : _) :=
        (contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)
      have hv2 : MDifferentiableAt 𝓘(ℝ, P2) 𝓘(ℝ, E3) (Subtype.val : F → _) y :=
        ((contMDiff_regularFiberInclusion f z₀ hf hreg) y).mdifferentiableAt (by simp)
      have h := mfderiv_comp y hv1 hv2
      intro u v huv
      have huv' := (congrArg (fun L => L u) h).symm.trans
        (huv.trans (congrArg (fun L => L v) h))
      simp only [ContinuousLinearMap.comp_apply, DifferentialGeometry.mfderiv_subtype_val_apply]
        at huv'
      exact mfderiv_regularFiberInclusion_injective f z₀ hf hreg y huv'
    have hηι : ∀ u, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) c.coord (ι y) (mfderiv 𝓘(ℝ, P2) 𝓘(ℝ, E3) ι y u) =
        0 := by
      intro u
      have h := mfderiv_comp y (c.mdifferentiableAt_coord_of_mem_ball (hιmem y).1) hιd
      have hconst : c.coord ∘ ι = fun _ => (0 : ℝ) := funext fun y' => (hιmem y').2
      rw [hconst, mfderiv_const] at h
      exact (congrArg (fun L => L u) h).symm
    have hker : ∀ u, mfderiv 𝓘(ℝ, P2) (𝓡 2) G y u = 0 → u = 0 := by
      intro u hu
      rw [hGd] at hu
      have ha := Q.eq_zero_of_mfderiv_coord_proj (by omega) hΔ0 (hιmem y).1 (hιmem y).2 _
        (hηι u) hu
      exact hιinj (ha.trans (mfderiv 𝓘(ℝ, P2) 𝓘(ℝ, E3) ι y).toLinearMap.map_zero.symm)
    have hinj : Injective (mfderiv 𝓘(ℝ, P2) (𝓡 2) G y) := by
      rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact hker
    refine ⟨hinj, ?_⟩
    have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, P2) y) =
        Module.finrank ℝ (TangentSpace (𝓡 2) (G y)) := Collapse.finrank_splittingSurfaceModel_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (mfderiv 𝓘(ℝ, P2) (𝓡 2) G y).toLinearMap)).mp hinj
  have hFcpt : CompactSpace F :=
    isCompact_iff_compactSpace.mp (c.isProperMap.isCompact_preimage isCompact_singleton)
  have hFK : IsManifold 𝓘(ℝ, P2) (K : ℕ∞ω) F := IsManifold.of_le hKinf
  have hSK : IsManifold (𝓡 2) (K : ℕ∞ω) Q.S := IsManifold.of_le hKinf
  obtain ⟨ΦK, -⟩ := exists_diffeomorph_of_bijective_mfderiv hK1
    (show (K : ℕ∞ω) ≠ ∞ from by exact_mod_cast (WithTop.natCast_ne_top K)) hG
    ⟨hGinj, hGsurj⟩ hDG
  obtain ⟨Φs⟩ := nonempty_diffeomorph_of_diffeomorph K (by omega) ΦK
  refine ⟨⟨Φs⟩, ?_⟩
  rcases Q.sphere_or_flat_torus (by omega) with ⟨⟨Ψs⟩⟩ | ⟨⟨Ψt⟩, -⟩
  · exact Or.inl ⟨Φs.trans Ψs⟩
  · exact Or.inr ⟨Φs.trans Ψt⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

section x_descaf_design_111_21

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Function Metric WithLp Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.SlimProductModel.instMetricN Collapse.SlimProductModel.instChartedN
  Collapse.SlimProductModel.instManifoldN Collapse.SlimProductModel.instProperN Collapse.SlimProductModel.instConnectedN
  Collapse.SlimProductModel.instBundleN Collapse.SlimProductModel.instRiemannianN Collapse.SlimProductModel.instMetricW
  Collapse.SlimProductModel.instCompactW

attribute [local instance] Collapse.SlimSurfaceFactor.instMetricS Collapse.SlimSurfaceFactor.instChartedS
  Collapse.SlimSurfaceFactor.instManifoldS Collapse.SlimSurfaceFactor.instBundleS Collapse.SlimSurfaceFactor.instRiemannianS

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "𝓘S" => 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)

universe u

variable {M : Type*} [MetricSpace M] [ChartedSpace E3 M] [IsManifold 𝓘(ℝ, E3) ∞ M]
  [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]
  [IsRiemannianManifold 𝓘(ℝ, E3) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E3 (fun x : M => TangentSpace 𝓘(ℝ, E3) x)]

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimChart.zero_fibre_standard_type {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    (c : Collapse.SlimChart g hEnorm Δ σ α) {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (P : Collapse.SlimProductModel c K) (Q : Collapse.SlimSurfaceFactor P) :
    letI := c.fibreChartedSpace le_rfl
      (Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ))
    Nonempty ({x // c.slabMap (905 * 10 ^ 3 * Δ) x =
        Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ)} ≃ₘ⟮𝓘S, 𝓡 2⟯
          ClosureSphere.{u}) ∨
      Nonempty ({x // c.slabMap (905 * 10 ^ 3 * Δ) x =
        Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ)} ≃ₘ⟮𝓘S, torusModel⟯ Torus) := by
  let _ := c.fibreChartedSpace le_rfl
    (Collapse.SlimChart.zeroPoint (lt_of_lt_of_le zero_lt_one hΔ))
  obtain ⟨-, h⟩ := slimSurfaceFactor_zeroFibre_diffeomorph hK hΔ P Q
  rcases h with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · exact Or.inl ⟨d.trans Collapse.sphereClosureSphereDiffeomorph⟩
  · exact Or.inr ⟨d.trans Collapse.addTorusDiffeomorph⟩

theorem _root_.DifferentialGeometry.Geometry.Collapse.SlimChart.exists_standard_level_embedding {g : SmoothRiemannianMetric 𝓘(ℝ, E3) M}
    {hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm g} {Δ σ : ℝ}
    {Y : Type*} [MetricSpace Y] {p : M} {y₀ : Y} {β : ℝ}
    {α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β}
    (c : Collapse.SlimChart g hEnorm Δ σ α) {K : ℕ} (hK : 5 ≤ K) (hΔ : 1 ≤ Δ)
    (P : Collapse.SlimProductModel c K) (Q : Collapse.SlimSurfaceFactor P) :
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : ClosureSphere.{u} → M,
      IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = a}) ∨
    (∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ e : Torus → M,
      IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ e ∧
        range e = {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = a}) := by
  have hΔ0 : 0 < Δ := lt_of_lt_of_le zero_lt_one hΔ
  let _ := c.fibreChartedSpace le_rfl (Collapse.SlimChart.zeroPoint hΔ0)
  have _ := regularFiberIsManifold (c.slabMap (905 * 10 ^ 3 * Δ))
    (Collapse.SlimChart.zeroPoint hΔ0) (c.contMDiff_slabMap _)
    (fun x _ => c.surjective_mfderiv_slabMap le_rfl x)
  have hemb : ∀ a : ℝ, |a| < 905 * 10 ^ 3 * Δ → ∃ ι : {x //
      c.slabMap (905 * 10 ^ 3 * Δ) x = Collapse.SlimChart.zeroPoint hΔ0} → M,
      ContMDiff 𝓘S 𝓘(ℝ, E3) ∞ ι ∧ Topology.IsEmbedding ι ∧
        (∀ y, Injective (mfderiv 𝓘S 𝓘(ℝ, E3) ι y)) ∧
        range ι = {x | x ∈ ball p (10 ^ 6 * Δ) ∧ c.coord x = a} := fun a ha =>
    c.exists_embedding_fibre hΔ0 ⟨a, DifferentialGeometry.Topology.FiberBundle.mem_normedBallOpens_iff.mpr (by rw [Real.norm_eq_abs]; exact ha)⟩
  rcases c.zero_fibre_standard_type hK hΔ P Q with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · refine Or.inl fun a ha => ?_
    obtain ⟨ι, hι, he, hi, hr⟩ := hemb a ha
    obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm ι hι he hi d
    exact ⟨ι ∘ d.symm, h1, h2.trans hr⟩
  · refine Or.inr fun a ha => ?_
    obtain ⟨ι, hι, he, hi, hr⟩ := hemb a ha
    obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm ι hι he hi d
    exact ⟨ι ∘ d.symm, h1, h2.trans hr⟩
end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.FiniteSurface
end
end x_descaf_design_111_21

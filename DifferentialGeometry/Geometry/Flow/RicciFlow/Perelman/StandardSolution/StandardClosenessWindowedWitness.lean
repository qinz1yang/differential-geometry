module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedWitnessPerturbation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCloseness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFamilyCompactness
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions
open DifferentialGeometry.Geometry.Neck.StaticCap
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.RicciFlow

open scoped TopologicalSpace.Opens

section Core

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact

theorem eventually_orientedWitness_of_strict_standard_witness
    {δ μ Θ D T₀ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hΘ : Θ < 1)
    {Q : ℕ → StandardSolution} {Q' : StandardSolution}
    (hQ : ∀ K : Set (standardCapWindow D), IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc 0 Θ,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (((Q i).val.metric t).restrictOpen (standardCapWindow D))
          ((Q'.val.metric t).restrictOpen (standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < e)
    {T T' : ℕ → ℝ} (hT' : ∀ n, 0 ≤ T' n)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := standardCapWindow D))
    (hS : ∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n))) (hT0 : ∀ n, 0 ≤ T n) (hTμ : ∀ n, T n + μ ≤ T' n)
    (hT'Θ : ∀ n, T' n ≤ Θ)
    (hclose : ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 (T' n), ∀ i ≤ p,
      ∀ v : standardCapWindow D, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i ((S n).metric τ)
        (((Q n).val.metric τ).restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) v < e)
    (hT : Tendsto T atTop (𝓝 T₀)) {z : ℕ → standardCapWindow D} {z₀ : standardCapWindow D}
    (hz : Tendsto z atTop (𝓝 z₀))
    (hT₀mem : T₀ ∈ Q'.val.domain)
    (W : WindowedModelWitness δ standardModelKappa
      (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
      (parabolicInterval (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos) T₀ 1 hT₀mem) z₀.val 0)
    (hstrict : ∀ a b, a + 2 * b ≤ modelOrder δ → ∀ s ∈ Icc (-modelDepth δ) 0,
      ∀ y ∈ riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint (modelRadius δ),
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith a (W.comparison.jet b s)
          (W.model.S.metric s) (W.model.S.metric s) y < δ)
    (hU : W.embedding '' riemannianClosedBallOf (W.model.S.metric 0) W.model.basepoint
      (modelRadius δ + 1) ⊆ (standardCapWindow D : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace))
    (hO : ∀ o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (standardCapWindow D),
      ∃ oN : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection W.model.M,
        ∀ y ∈ (W.toRestrictOpen hU).embedding.source,
          ∃ hf : Function.Bijective (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (W.toRestrictOpen hU).embedding y),
            DifferentialGeometry.Topology.Manifold.Background.PreservesTangentOrientationAt oN o (W.toRestrictOpen hU).embedding y hf)
    (hmargin : 4 * (δ * (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos).scalar 0
      z₀.val)⁻¹ ≤ T₀) :
    ∀ᶠ n in atTop, ∀ o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (standardCapWindow D),
      OrientedWitness (S n) (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n)) o δ standardModelKappa (z n) (T n) := by
  have hT₀μ : T₀ + μ ≤ Θ :=
    le_of_tendsto' (hT.add_const μ) fun n => (hTμ n).trans (hT'Θ n)
  have hR := W.scalar_pos
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = 2 * (δ *
      (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos).scalar 0 z₀.val)⁻¹ :=
    ⟨_, rfl⟩
  have hw0 : 0 < (δ * (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos).scalar 0
      z₀.val)⁻¹ := inv_pos.mpr (mul_pos hδ hR)
  have hbT : b < T₀ := by linarith only [hw0, hbdef, hmargin]
  have hwb : (δ * (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos).scalar 0
      z₀.val)⁻¹ < b := by linarith only [hw0, hbdef]
  have hbμ : -b ≤ μ := by linarith only [hw0, hbdef, hμ]
  have hcarP : (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).carrier ⊆
      (parabolicInterval (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos) T₀ 1
        hT₀mem).carrier := by
    intro s hs
    have hs' : s ∈ Icc (-b) μ := hs
    change parabolicTime T₀ 1 s ∈ (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos).carrier
    rw [mem_lifetimeInterval_carrier]
    simp only [parabolicTime, div_one]
    exact ⟨by linarith only [hbT, hs'.1],
      (ENNReal.ofReal_lt_one.mpr
        (by linarith only [hT₀μ, hΘ, hs'.2])).trans_eq Q'.lifetime_eq_one.symm⟩
  have hregP : (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).regular ⊆
      (parabolicInterval (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos) T₀ 1
        hT₀mem).regular := by
    intro s hs
    have hs' : s ∈ Ioo (-b) μ := hs
    change parabolicTime T₀ 1 s ∈ (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos).regular
    rw [mem_lifetimeInterval_regular]
    simp only [parabolicTime, div_one]
    exact ⟨by linarith only [hbT, hs'.1],
      (ENNReal.ofReal_lt_one.mpr
        (by linarith only [hT₀μ, hΘ, hs'.2])).trans_eq Q'.lifetime_eq_one.symm⟩
  have hP : IsSolutionOn (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos) _ :=
    parabolicSolution_isSolutionOn _ Q'.val.isSolutionOn T₀ 1 one_pos hT₀mem
  have hS₀ : IsSolutionOn ((solutionOnRestrictOpen
      (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
      (standardCapWindow D))) _ :=
    isSolutionOn_timeRestrict (isSolutionOn_restrictOpen _ hP _) hcarP hregP
  have hRs : (solutionOnRestrictOpen (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
      (standardCapWindow D)).scalar 0 z₀ =
      (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos).scalar 0 z₀.val :=
    scalar_restrictOpen _ _ 0 z₀
  have htime : (0 : ℝ) ∈ (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).carrier :=
    show (0 : ℝ) ∈ Icc (-b) μ from ⟨by linarith only [hw0, hbdef], hμ.le⟩
  have hwinR : Icc (0 - (δ * (solutionOnRestrictOpen
      (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
      (standardCapWindow D)).scalar 0 z₀)⁻¹) 0 ⊆
        (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).carrier := by
    rw [hRs]
    intro u hu
    exact ⟨by linarith only [hu.1, hwb], hu.2.trans hμ.le⟩
  have hwindow : Icc (0 - (δ * ((solutionOnRestrictOpen
      (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
      (standardCapWindow D))).scalar 0 z₀)⁻¹)
      0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).regular := by
    rw [hRs]
    intro u hu
    exact ⟨by linarith only [hu.1, hwb], hu.2.trans_lt hμ⟩
  have hTn : ∀ n, T n ∈ (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n)).carrier :=
    fun n => show T n ∈ Icc 0 (T' n) from ⟨hT0 n, by linarith only [hTμ n, hμ]⟩
  have hcarS : ∀ n, b ≤ T n → (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).carrier ⊆
      (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n)) (T n) 1
        (hTn n)).carrier := by
    intro n hbn s hs
    have hs' : s ∈ Icc (-b) μ := hs
    change parabolicTime (T n) 1 s ∈ Icc 0 (T' n)
    simp only [parabolicTime, div_one]
    exact ⟨by linarith only [hbn, hs'.1], by linarith only [hs'.2, hTμ n]⟩
  have hregS : ∀ n, b ≤ T n → (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).regular ⊆
      (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n)) (T n) 1
        (hTn n)).regular := by
    intro n hbn s hs
    have hs' : s ∈ Ioo (-b) μ := hs
    change parabolicTime (T n) 1 s ∈ Ioo 0 (T' n)
    simp only [parabolicTime, div_one]
    exact ⟨by linarith only [hbn, hs'.1], by linarith only [hs'.2, hTμ n]⟩
  let S' : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := standardCapWindow D) := fun n =>
    if h : b ≤ T n then
      (parabolicSolution (S n) (T n) 1 one_pos)
    else (solutionOnRestrictOpen (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
      (standardCapWindow D))
  have hS'pos : ∀ n, b ≤ T n → S' n =
      (parabolicSolution (S n) (T n) 1 one_pos) := fun n h => dite_eq_left h
  have hS' : ∀ n, IsSolutionOn (S' n) (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ) := by
    intro n
    by_cases h : b ≤ T n
    · rw [hS'pos n h]
      exact isSolutionOn_timeRestrict
        (parabolicSolution_isSolutionOn (S n) (hS n) (T n) 1 one_pos (hTn n))
        (hcarS n h) (hregS n h)
    · rw [show S' n = _ from dite_eq_right h]
      exact hS₀
  have hbev : ∀ᶠ n in atTop, b ≤ T n :=
    (hT.eventually (Ioi_mem_nhds hbT)).mono fun n h => le_of_lt h
  have hclose' : ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 (T n + μ), ∀ i ≤ p,
      ∀ v : standardCapWindow D, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i ((S n).metric τ)
        (((Q n).val.metric τ).restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) v < e :=
    fun p e he => (hclose p e he).mono fun n hn τ hτ => hn τ ⟨hτ.1, hτ.2.trans (hTμ n)⟩
  have hL5 := StandardSolution.eventually_shifted_window_metricDerivNormSupOn_lt
    (T₀ := T₀ + μ) hΘ (show 0 < T₀ - b by linarith only [hbT]) hQ
    (T := fun n => T n + μ) (fun n => (hTμ n).trans (hT'Θ n)) (hT.add_const μ)
    (g := fun n τ => (S n).metric τ) hclose' (J := Icc (T₀ - b) (T₀ + μ)) subset_rfl
  have hconv : ∀ K : Set (standardCapWindow D), IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e →
      ∀ᶠ n in atTop, ∀ τ ∈ (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ).carrier,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p ((S' n).metric τ)
          (((solutionOnRestrictOpen (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos)
            (standardCapWindow D))).metric
              τ) (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < e := by
    intro K hK p e he
    filter_upwards [hL5 K hK p e he, hbev] with n hn hbn τ hτ
    have hτ' : τ ∈ Icc (-b) μ := hτ
    have e1 : (S' n).metric τ =
        (S n).metric ((T₀ + τ) + ((T n + μ) - (T₀ + μ))) := by
      rw [hS'pos n hbn]
      change scaleMetric 1 one_pos ((S n).metric (parabolicTime (T n) 1 τ)) = _
      rw [scaleMetric_one_eq]
      congr 1
      simp only [parabolicTime, div_one]
      ring
    have e2 : ((solutionOnRestrictOpen (parabolicSolution Q'.val.toSolutionOn T₀ 1 one_pos
        ) (standardCapWindow D))).metric τ =
        (Q'.val.metric (T₀ + τ)).restrictOpen (standardCapWindow D) := by
      change (scaleMetric 1 one_pos (Q'.val.toSolutionOn.metric
        (parabolicTime T₀ 1 τ))).restrictOpen _ = _
      rw [scaleMetric_one_eq]
      simp only [parabolicTime, div_one]
      rfl
    rw [e1, e2]
    exact hn (T₀ + τ) ⟨by linarith only [hτ'.1], by linarith only [hτ'.2]⟩
  have hscalar := DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.tendsto_scalar_of_metricDerivNormSupOn
    (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) hconv htime hz
  have hL4 := ((W.toRestrictOpen hU).timeRestrict (Analysis.TimeInterval.RealTimeInterval.closed (-b) μ hbμ) htime
    hwinR).eventually_strict_of_tendsto_flows hS₀ hS' hwindow
    (W.toRestrictOpen_strict hU hstrict) _ hconv hz hscalar
  filter_upwards [hL4, hbev] with n hn hbn
  intro o
  obtain ⟨-, W', horient, -⟩ := hn
  obtain ⟨oN'', hO''⟩ := hO o
  obtain ⟨oN', hO'⟩ := horient o oN'' hO''
  have hw : OrientedWitness (S' n) _ o δ standardModelKappa (z n) 0 := ⟨W', oN', hO'⟩
  rw [hS'pos n hbn] at hw
  have hw3 := (orientedWitness_paraSolution_iff (S n) o one_pos (hTn n) 0 (z n) δ
    standardModelKappa).mp (orientedWitness_of_timeRestrict (hcarS n hbn) hw)
  rwa [parabolicTime_zero] at hw3

private theorem eventually_orientedWitness_of_standard_close
    {δ μ Θ D T₀ Λ r : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hμ : 0 < μ) (hΘ : Θ < 1)
    {Q : ℕ → StandardSolution} {Q' : StandardSolution}
    (hQ : ∀ K : Set (standardCapWindow D), IsCompact K → ∀ p : ℕ, ∀ e : ℝ, 0 < e →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc 0 Θ,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNormSupOn K p (((Q i).val.metric t).restrictOpen (standardCapWindow D))
          ((Q'.val.metric t).restrictOpen (standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) < e)
    {T T' : ℕ → ℝ} (hT' : ∀ n, 0 ≤ T' n)
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := standardCapWindow D))
    (hS : ∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n))) (hT0 : ∀ n, 0 ≤ T n) (hTμ : ∀ n, T n + μ ≤ T' n)
    (hT'Θ : ∀ n, T' n ≤ Θ)
    (hclose : ∀ p : ℕ, ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 (T' n), ∀ i ≤ p,
      ∀ v : standardCapWindow D, DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i ((S n).metric τ)
        (((Q n).val.metric τ).restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) v < e)
    (hT : Tendsto T atTop (𝓝 T₀)) {z : ℕ → standardCapWindow D} {z₀ : standardCapWindow D}
    (hz : Tendsto z atTop (𝓝 z₀))
    (hwit : ∀ o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace,
      OrientedWitness Q'.val.toSolutionOn (lifetimeInterval Q'.val.lifetime Q'.val.lifetime_pos) o (δ / 4) standardModelKappa z₀.val T₀)
    (hT₀ : 0 < T₀) (hR1 : 1 ≤ Q'.val.toSolutionOn.scalar T₀ z₀.val) (hΛ1 : 1 ≤ Λ)
    (hΛ : ∀ y (v : TangentSpace (𝓡 3) y),
      Λ⁻¹ * DifferentialGeometry.Geometry.Neck.metric.inner y v v ≤ (Q'.val.metric T₀).inner y v v)
    (hz₀ : ‖z₀.val‖ ≤ r) (hD : r + 2 * (modelRadius δ + 1) * Real.sqrt Λ ≤ D) :
    ∀ᶠ n in atTop, ∀ o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (standardCapWindow D),
      OrientedWitness (S n) (Analysis.TimeInterval.RealTimeInterval.closed 0 (T' n) (hT' n)) o δ standardModelKappa (z n) (T n) := by
  have hT₀μ : T₀ + μ ≤ Θ :=
    le_of_tendsto' (hT.add_const μ) fun n => (hTμ n).trans (hT'Θ n)
  have hT₀1 : T₀ + μ < 1 := hT₀μ.trans_lt hΘ
  have hT₀mem : T₀ ∈ Q'.val.domain := by
    refine (mem_lifetimeInterval_carrier _ _ T₀).mpr ⟨hT₀.le, ?_⟩
    rw [Q'.lifetime_eq_one]
    exact ENNReal.ofReal_lt_one.mpr (by linarith)
  obtain ⟨W, hstrict, hU, hO, hmargin⟩ :=
    StandardSolution.exists_strict_oriented_witness (x := z₀) hδ hδ1 hT₀mem hwit hR1 hΛ1
      hΛ hz₀ hD
  exact eventually_orientedWitness_of_strict_standard_witness hδ hμ hΘ hQ hT' S hS hT0 hTμ
    hT'Θ hclose hT hz hT₀mem W hstrict hU hO hmargin

theorem exists_uniform_orientedWitness_of_standard_close {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ τQ : ℝ, 0 < τQ ∧ ∀ (Θ r μ : ℝ), Θ < 1 → 0 < μ →
    ∃ (D : ℝ) (N : ℕ) (e : ℝ), r < D ∧ 0 < e ∧
    ∀ (Q : StandardSolution) (T T' : ℝ) (hT' : 0 ≤ T'), 0 ≤ T → T + μ ≤ T' → T' ≤ Θ →
    ∀ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := standardCapWindow D)), IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 T' hT') →
    (∀ τ ∈ Icc 0 T', ∀ i ≤ N, ∀ v : standardCapWindow D,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i (S.metric τ)
        ((Q.val.metric τ).restrictOpen (standardCapWindow D))
        (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) v < e) →
    ∀ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (standardCapWindow D)) (z : standardCapWindow D),
      ‖z.val‖ < r → τQ ≤ T * S.scalar T z →
      OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closed 0 T' hT') o δ standardModelKappa z T := by
  obtain ⟨τQ, hτQ1, hage⟩ :=
    StandardSolution.exists_oriented_witness_of_age (ε := δ / 4) (by positivity) (by linarith)
  refine ⟨τQ, by linarith, fun Θ r μ hΘ hμ => ?_⟩
  have hΘ' : max Θ 0 < 1 := max_lt hΘ one_pos
  have hlt : ENNReal.ofReal (max Θ 0) < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one]
    exact ENNReal.ofReal_lt_one.mpr hΘ'
  obtain ⟨hlife, K, hK, hRm⟩ := uniformStandardLifetime_slab (max Θ 0) (le_max_right _ _) hlt
  obtain ⟨Λ, hΛ1, C, L, -, -, hstd⟩ :=
    standard_metric_bounds_on_shorter_windows (max Θ 0) K (le_max_right _ _) hK
  have hΛ : ∀ (Q : StandardSolution), ∀ t ∈ Icc 0 Θ, ∀ y (v : TangentSpace (𝓡 3) y),
      Λ⁻¹ * DifferentialGeometry.Geometry.Neck.metric.inner y v v ≤ (Q.val.metric t).inner y v v := by
    intro Q t ht y v
    have h := (hstd Q.val (max Θ 0) (le_max_right _ _) le_rfl (hlife Q) (hRm Q)).1 t
      ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
    exact (h.2 y (mem_univ y) v).1
  set D := r + 2 * (modelRadius δ + 1) * Real.sqrt Λ with hDdef
  have hrD : r < D := by
    have : 0 < modelRadius δ := inv_pos.mpr (Real.sqrt_pos.mpr hδ)
    have : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr (by linarith)
    rw [hDdef]
    nlinarith
  refine ⟨D, ?_⟩
  by_contra hcon
  have hex : ∀ n : ℕ, ∃ (Q : StandardSolution) (T T' : ℝ) (hT' : 0 ≤ T'),
      0 ≤ T ∧ T + μ ≤ T' ∧ T' ≤ Θ ∧ ∃ (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := standardCapWindow D)), IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed 0 T' hT') ∧
      (∀ τ ∈ Icc 0 T', ∀ i ≤ n, ∀ v : standardCapWindow D,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm i (S.metric τ)
          ((Q.val.metric τ).restrictOpen (standardCapWindow D))
          (DifferentialGeometry.Geometry.Neck.metric.restrictOpen (standardCapWindow D)) v < 1 / ((n : ℝ) + 1)) ∧
      ∃ (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection (standardCapWindow D)) (z : standardCapWindow D),
        ‖z.val‖ < r ∧ τQ ≤ T * S.scalar T z ∧
          ¬ OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closed 0 T' hT') o δ standardModelKappa z T := by
    intro n
    by_contra h
    refine hcon ⟨n, 1 / ((n : ℝ) + 1), hrD, by positivity, ?_⟩
    intro Q T T' hT' hT0 hTμ hT'Θ S hS hcl o z hz hag
    by_contra hw
    exact h ⟨Q, T, T', hT', hT0, hTμ, hT'Θ, S, hS, hcl, o, z, hz, hag, hw⟩
  choose Q T T' hT' hT0 hTμ hT'Θ S hS hcl o z hz hag hw using hex
  obtain ⟨p, hp, φ, hφ, hlim⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := Θ)).prod (isCompact_closedBall
    (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) r)).tendsto_subseq (x := fun n => (T n, (z n).val))
    fun n => ⟨⟨hT0 n, by linarith [hTμ n, hT'Θ n]⟩,
      mem_closedBall_zero_iff.mpr (hz n).le⟩
  obtain ⟨ρ, hρ, Q', hQ'⟩ := StandardSolution.exists_subseq_tendsto hΘ (Q ∘ φ)
  have hψ : StrictMono (φ ∘ ρ) := hφ.comp hρ
  have hTψ : Tendsto (fun n => T (φ (ρ n))) atTop (𝓝 p.1) :=
    ((continuous_fst.tendsto p).comp hlim).comp hρ.tendsto_atTop
  have hzr : ‖p.2‖ ≤ r := mem_closedBall_zero_iff.mp hp.2
  let z₀ : standardCapWindow D := ⟨p.2, show ‖p.2‖ < D + 1 by linarith⟩
  have hzψ : Tendsto (fun n => z (φ (ρ n))) atTop (𝓝 z₀) :=
    tendsto_subtype_rng.mpr (((continuous_snd.tendsto p).comp hlim).comp hρ.tendsto_atTop)
  have hcloseψ := DifferentialGeometry.Geometry.Metric.eventually_forall_metricDerivNorm_lt_of_tendsto
    (g := fun n τ => (S (φ (ρ n))).metric τ)
    (h := fun n τ => ((Q (φ (ρ n))).val.metric τ).restrictOpen (standardCapWindow D))
    (A := fun n => Icc 0 (T' (φ (ρ n)))) (N := fun n => φ (ρ n))
    (ε := fun n => 1 / (((φ (ρ n) : ℕ) : ℝ) + 1)) hψ.tendsto_atTop
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    fun n => hcl (φ (ρ n))
  have hTΘ : ∀ n, T (φ (ρ n)) ∈ Icc 0 Θ :=
    fun n => ⟨hT0 _, by linarith [hTμ (φ (ρ n)), hT'Θ (φ (ρ n))]⟩
  have hscal := StandardSolution.tendsto_scalar_of_close hΘ (hQ' D) hTΘ hTψ
    (g := fun n => (S (φ (ρ n))).metric (T (φ (ρ n))))
    (fun p e he => (hcloseψ p e he).mono fun n hn i hi v =>
      hn _ ⟨hT0 _, by linarith [hTμ (φ (ρ n))]⟩ i hi v) hzψ
  have hagelim : τQ ≤ p.1 * Q'.val.toSolutionOn.scalar p.1 z₀.val :=
    ge_of_tendsto (hTψ.mul hscal) (Eventually.of_forall fun n => hag (φ (ρ n)))
  have hp1 : p.1 ∈ Icc 0 Θ := isClosed_Icc.mem_of_tendsto hTψ (Eventually.of_forall hTΘ)
  have hp1μ : p.1 + μ ≤ Θ :=
    le_of_tendsto' (hTψ.add_const μ) fun n => (hTμ _).trans (hT'Θ _)
  have hp1lt : p.1 < 1 := by linarith
  have hRpos : 0 < Q'.val.toSolutionOn.scalar p.1 z₀.val := by
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos hp1.1 (le_of_not_gt hneg)
    linarith
  have hT₀ : 0 < p.1 := by
    rcases hp1.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at hagelim
      linarith
    · exact h0
  have hR1 : 1 ≤ Q'.val.toSolutionOn.scalar p.1 z₀.val := by
    have := mul_le_mul_of_nonneg_right hp1lt.le hRpos.le
    linarith
  have hfin := eventually_orientedWitness_of_standard_close hδ hδ1 hμ hΘ (hQ' D)
    (fun n => hT' (φ (ρ n))) (fun n => S (φ (ρ n))) (fun n => hS _) (fun n => hT0 _)
    (fun n => hTμ _) (fun n => hT'Θ _) hcloseψ hTψ hzψ
    (fun o => hage Q' o z₀.val p.1 hp1.1 hp1lt hagelim) hT₀ hR1 hΛ1 (hΛ Q' p.1 hp1) hzr le_rfl
  obtain ⟨n, hn⟩ := hfin.exists
  exact hw (φ (ρ n)) (hn (o (φ (ρ n))))

end Core

end DifferentialGeometry.RicciFlow

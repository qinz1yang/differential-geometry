module

public import DifferentialGeometry.Analysis.Integration.Integral.ParametricIntervalContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Regularized.Defs
public import DifferentialGeometry.Geometry.Metric.CurveSpeed
public import DifferentialGeometry.Topology.Manifold.CurveEndpointPerturbation

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Filter MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology Interval

variable {F E H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

variable [FiniteDimensional ℝ E] [T2Space M]

theorem continuousOn_lRegularizedLagrangian_family_of_contMDiffOn_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) {alpha : F × ℝ → M} {V : Set F} {K J : Set ℝ}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ K))
    (hJK : J ⊆ K) (hcarrier : ∀ s ∈ J, T - s ^ 2 ∈ D.carrier) :
    ContinuousOn
      (fun q : F × ℝ => lRegularizedLagrangian S T (fun s => alpha (q.1, s)) q.2)
      (V ×ˢ J) := by
  let P := {q : F × ℝ // q ∈ V ×ˢ J}
  let timeLift : P → {t : ℝ // t ∈ D.carrier} :=
    fun q => ⟨T - q.1.2 ^ 2, hcarrier q.1.2 q.2.2⟩
  let velocityLift : P → TangentBundle I M := fun q =>
    ⟨alpha q.1, DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2⟩
  have htime : Continuous timeLift :=
    (continuous_const.sub ((continuous_snd.comp continuous_subtype_val).pow 2)).subtype_mk _
  have hvel : Continuous velocityLift :=
    ((DifferentialGeometry.Geometry.Metric.continuousOn_lVelocity_family hVopen hKopen halpha).mono
      (prod_mono subset_rfl hJK)).domRestrict
  have hbase : Continuous (fun q : P => alpha q.1) :=
    (halpha.continuousOn.mono (prod_mono subset_rfl hJK)).domRestrict
  have hquad := DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn
    (I := I) (M := M) S.metric hS.smoothMetric
    (K := D.carrier) (fun _ ht => ht)
  have hkin0 := hquad.comp (htime.prodMk hvel)
  have hkin : Continuous (fun q : P =>
      (S.metric (T - q.1.2 ^ 2)).inner (alpha q.1)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2)
        (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2)) := hkin0
  let hSc : ScalarContinuousOn (I := I) (M := M) S D := ⟨hS.scalarCont⟩
  have hscalar := hSc.continuous_subtype.comp (htime.prodMk hbase)
  have hlag : Continuous (fun q : P =>
      (1 / 2 : ℝ) *
          (S.metric (T - q.1.2 ^ 2)).inner (alpha q.1)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2)
            (DifferentialGeometry.Geometry.Metric.Defs.lVelocity (I := I) (fun s => alpha (q.1.1, s)) q.1.2) +
        2 * q.1.2 ^ 2 * S.scalar (T - q.1.2 ^ 2) (alpha q.1)) :=
    (continuous_const.mul hkin).add
      ((continuous_const.mul
        ((continuous_snd.comp continuous_subtype_val).pow 2)).mul hscalar)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hlag

theorem continuousOn_lRegularizedAction_family_of_contMDiffOn_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T a b : ℝ) {alpha : F × ℝ → M} {V : Set F} {K : Set ℝ}
    (hVopen : IsOpen V) (hKopen : IsOpen K)
    (halpha : ContMDiffOn (𝓘(ℝ, F).prod 𝓘(ℝ, ℝ)) I 1 alpha (V ×ˢ K))
    (hcarrier : ∀ s ∈ [[a, b]], T - s ^ 2 ∈ D.carrier) (hslab : [[a, b]] ⊆ K) :
    ContinuousOn (fun A => lRegularizedAction S T (fun s => alpha (A, s)) a b) V := by
  have hlag := continuousOn_lRegularizedLagrangian_family_of_contMDiffOn_one
    S hS T hVopen hKopen halpha hslab hcarrier
  exact intervalIntegral.continuousOn_integral_of_continuousOn_prod hVopen hlag

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_open_endpoint_family_of_lRegularizedAction_lt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b L : ℝ} (hab : a < b)
    (hcarrier : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hact : lRegularizedAction S T γ a b < L) :
    ∃ U : Set M, IsOpen U ∧ γ b ∈ U ∧ ∃ α : M → ℝ → M,
      (∀ y ∈ U, ContMDiff 𝓘(ℝ, ℝ) I 1 (α y)) ∧
      (∀ y ∈ U, α y a = γ a) ∧ (∀ y ∈ U, α y b = y) ∧
      (∀ t, α (γ b) t = γ t) ∧
      ∀ y ∈ U, lRegularizedAction S T (α y) a b < L := by
  obtain ⟨V, hV, hqV, β, hβ, hslices, hstart, hend, hcenter⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_contMDiff_endpoint_perturbation γ hγ hab
  let p := γ b
  let q : E := extChartAt I p p
  have hcont := continuousOn_lRegularizedAction_family_of_contMDiffOn_one S hS T a b
    hV isOpen_univ hβ (by simpa only [uIcc_of_le hab.le] using hcarrier) (subset_univ _)
  have hactq : lRegularizedAction S T (fun t => β (q, t)) a b < L := by
    have heq : (fun t => β (q, t)) = γ := funext hcenter
    rwa [heq]
  have hq : q ∈ V := hqV
  have hparam : ∀ᶠ A in 𝓝 q, lRegularizedAction S T (fun t => β (A, t)) a b < L :=
    ((hcont q hq).continuousAt (hV.mem_nhds hq)).eventually (Iio_mem_nhds hactq)
  have hcoord : ContinuousAt (fun y : M => extChartAt I p y) p := continuousAt_extChartAt p
  have hnear : {y : M | lRegularizedAction S T (fun t => β (extChartAt I p y, t)) a b < L ∧
      extChartAt I p y ∈ V ∧ y ∈ (extChartAt I p).source} ∈ 𝓝 p := by
    filter_upwards [hcoord.tendsto.eventually hparam,
      hcoord.tendsto.eventually (hV.mem_nhds hq),
      (isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)] with y hyact hyV hys
    exact ⟨hyact, hyV, hys⟩
  obtain ⟨U, hUsub, hU, hpU⟩ := mem_nhds_iff.mp hnear
  let α : M → ℝ → M := fun y t => β (extChartAt I p y, t)
  refine ⟨U, hU, hpU, α, ?_, ?_, ?_, hcenter, ?_⟩
  · intro y hy
    exact hslices _ (hUsub hy).2.1
  · intro y hy
    exact hstart _ (hUsub hy).2.1
  · intro y hy
    exact (hend _ (hUsub hy).2.1).trans ((extChartAt I p).left_inv (hUsub hy).2.2)
  · intro y hy
    exact (hUsub hy).1

end DifferentialGeometry.RicciFlow.Perelman

end

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.RicciFlow.Perelman

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval}

theorem exists_open_two_endpoint_family_of_lRegularizedAction_lt
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) (T : ℝ)
    {a b L : ℝ} (hab : a < b)
    (hcarrier : ∀ t ∈ Icc a b, T - t ^ 2 ∈ D.carrier)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ)
    (hact : lRegularizedAction S T γ a b < L) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ γ a ∈ U ∧ γ b ∈ V ∧
      ∃ α : M × M → ℝ → M,
        (∀ x ∈ U, ∀ y ∈ V, ContMDiff 𝓘(ℝ, ℝ) I 1 (α (x, y))) ∧
        (∀ x ∈ U, ∀ y ∈ V, α (x, y) a = x) ∧
        (∀ x ∈ U, ∀ y ∈ V, α (x, y) b = y) ∧
        (∀ t, α (γ a, γ b) t = γ t) ∧
        ∀ x ∈ U, ∀ y ∈ V, lRegularizedAction S T (α (x, y)) a b < L := by
  obtain ⟨A, B, hA, hB, hqa, hqb, β, hβ, hslices, hstart, hend, hcenter⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_contMDiff_two_endpoint_perturbation γ hγ hab
  let p := γ a
  let q := γ b
  let z : E × E := (extChartAt I p p, extChartAt I q q)
  have hz : z ∈ A ×ˢ B := ⟨hqa, hqb⟩
  have hcont := continuousOn_lRegularizedAction_family_of_contMDiffOn_one S hS T a b
    (hA.prod hB) isOpen_univ hβ (by simpa only [uIcc_of_le hab.le] using hcarrier) (subset_univ _)
  have hcenterAct : lRegularizedAction S T (fun t => β (z, t)) a b < L := by
    have heq : (fun t => β (z, t)) = γ := funext hcenter
    rwa [heq]
  have hparam : ∀ᶠ C in 𝓝 z, lRegularizedAction S T (fun t => β (C, t)) a b < L :=
    ((hcont z hz).continuousAt ((hA.prod hB).mem_nhds hz)).eventually (Iio_mem_nhds hcenterAct)
  let coord : M × M → E × E := fun w => (extChartAt I p w.1, extChartAt I q w.2)
  have hp : ContinuousAt (fun x : M => extChartAt I p x) p := continuousAt_extChartAt p
  have hq : ContinuousAt (fun x : M => extChartAt I q x) q := continuousAt_extChartAt q
  have hfst : ContinuousAt (fun w : M × M => w.1) (p, q) := continuous_fst.continuousAt
  have hsnd : ContinuousAt (fun w : M × M => w.2) (p, q) := continuous_snd.continuousAt
  have hcoord : ContinuousAt coord (p, q) := (hp.comp_of_eq hfst rfl).prodMk (hq.comp_of_eq hsnd rfl)
  have hnear : {w : M × M |
      lRegularizedAction S T (fun t => β (coord w, t)) a b < L ∧
      coord w ∈ A ×ˢ B ∧ w.1 ∈ (extChartAt I p).source ∧ w.2 ∈ (extChartAt I q).source} ∈ 𝓝 (p, q) := by
    filter_upwards [hcoord.tendsto.eventually hparam,
      hcoord.tendsto.eventually ((hA.prod hB).mem_nhds hz),
      continuous_fst.continuousAt.eventually ((isOpen_extChartAt_source (I := I) p).mem_nhds (mem_extChartAt_source p)),
      continuous_snd.continuousAt.eventually ((isOpen_extChartAt_source (I := I) q).mem_nhds (mem_extChartAt_source q))]
      with w hwact hwAB hwA hwB
    exact ⟨hwact, hwAB, hwA, hwB⟩
  obtain ⟨U, hUp, V, hVq, hUV⟩ := mem_nhds_prod_iff.mp hnear
  obtain ⟨U', hU'sub, hU', hpU'⟩ := mem_nhds_iff.mp hUp
  obtain ⟨V', hV'sub, hV', hqV'⟩ := mem_nhds_iff.mp hVq
  let α : M × M → ℝ → M := fun w t => β (coord w, t)
  have hmem (x : M) (hx : x ∈ U') (y : M) (hy : y ∈ V') :
      lRegularizedAction S T (fun t => β (coord (x, y), t)) a b < L ∧
      coord (x, y) ∈ A ×ˢ B ∧ x ∈ (extChartAt I p).source ∧ y ∈ (extChartAt I q).source :=
    hUV (show (x, y) ∈ U ×ˢ V from ⟨hU'sub hx, hV'sub hy⟩)
  refine ⟨U', V', hU', hV', hpU', hqV', α, ?_, ?_, ?_, hcenter, ?_⟩
  · intro x hx y hy
    exact hslices _ (hmem x hx y hy).2.1.1 _ (hmem x hx y hy).2.1.2
  · intro x hx y hy
    exact (hstart _ (hmem x hx y hy).2.1.1 _ (hmem x hx y hy).2.1.2).trans
      ((extChartAt I p).left_inv (hmem x hx y hy).2.2.1)
  · intro x hx y hy
    exact (hend _ (hmem x hx y hy).2.1.1 _ (hmem x hx y hy).2.1.2).trans
      ((extChartAt I q).left_inv (hmem x hx y hy).2.2.2)
  · intro x hx y hy
    exact (hmem x hx y hy).1

end DifferentialGeometry.RicciFlow.Perelman

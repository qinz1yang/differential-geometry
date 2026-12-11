module

public import DifferentialGeometry.Analysis.Pinching.Admissible
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelTheorem

@[expose] public section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

noncomputable section

universe u uE uH

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

section PerFlow

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] {D : Analysis.TimeInterval.RealTimeInterval}

structure OrientedBadPointSelected (orient : OrientationDatum I) (eps kappa : Real)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
    (T depth : Real) (xhat : M) (that : Real) (x : M) (t : Real) : Prop where
  bad : ¬ IsOrientedGoodPoint (I := I) orient eps kappa S D x t
  scalar_pos : 0 < S.scalar t x
  scalar_ge : S.scalar that xhat ≤ S.scalar t x
  time_le : t ≤ that
  displacement : that - 2 * depth / S.scalar that xhat ≤ t
  time_ge : 1 / 2 ≤ t
  depth_ratio : depth / S.scalar t x ≤ 1 / 4
  window_subset : Set.Icc (t - depth / S.scalar t x) t ⊆ Set.Icc (0 : Real) T
  higher_curvature_good : ∀ (y : M) (s : Real),
    s ∈ Set.Icc (t - depth / S.scalar t x) t → 2 * S.scalar t x ≤ S.scalar s y →
      IsOrientedGoodPoint (I := I) orient eps kappa S D y s

theorem OrientedBadPointSelected.higher_curvature_isGoodPoint
    {orient : OrientationDatum I} {eps kappa T depth that t : Real}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {xhat x : M}
    (h : OrientedBadPointSelected orient eps kappa S D T depth xhat that x t)
    {y : M} {s : Real} (hs : s ∈ Set.Icc (t - depth / S.scalar t x) t)
    (hR : 2 * S.scalar t x ≤ S.scalar s y) :
    IsGoodPoint.{u, uE, uH} (I := I) eps kappa S D y s :=
  isGoodPoint_of_isOrientedGoodPoint (h.higher_curvature_good y s hs hR)

theorem orientedBadPointSelected_trivial_iff
    {eps kappa T depth that t : Real} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {xhat x : M} :
    OrientedBadPointSelected (trivialOrientationDatum I) eps kappa S D T depth xhat that x t ↔
      BadPointSelected (I := I) eps kappa S D T depth xhat that x t := by
  constructor
  · intro h
    exact ⟨fun hg => h.bad (isOrientedGoodPoint_trivialOrientationDatum_iff.2 hg),
      h.scalar_pos, h.scalar_ge, h.time_le, h.displacement, h.time_ge, h.depth_ratio,
      h.window_subset, fun y s hs hR => h.higher_curvature_isGoodPoint hs hR⟩
  · intro h
    exact ⟨fun hg => h.bad (isOrientedGoodPoint_trivialOrientationDatum_iff.1 hg),
      h.scalar_pos, h.scalar_ge, h.time_le, h.displacement, h.time_ge, h.depth_ratio,
      h.window_subset, fun y s hs hR =>
        isOrientedGoodPoint_trivialOrientationDatum_iff.2 (h.higher_curvature_good y s hs hR)⟩

private theorem exists_orientedBadPoint_of_floor_weight
    {orient : OrientationDatum I} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {eps kappa T K depth : Real} (hdepth : 0 ≤ depth)
    (hK : ∀ (y : M) (s : Real), s ∈ Set.Icc (0 : Real) T → S.scalar s y ≤ K) :
    ∀ (n : ℕ) (y : M) (s : Real), ⌊K / S.scalar s y⌋₊ = n →
      (¬ IsOrientedGoodPoint (I := I) orient eps kappa S D y s) →
      0 < S.scalar s y → s ≤ T → 0 ≤ s - 2 * depth / S.scalar s y →
      ∃ (x : M) (t : Real),
        (¬ IsOrientedGoodPoint (I := I) orient eps kappa S D x t) ∧ 0 < S.scalar t x ∧
          S.scalar s y ≤ S.scalar t x ∧ t ≤ s ∧
          s - 2 * depth / S.scalar s y ≤ t - depth / S.scalar t x ∧
          ∀ (y' : M) (s' : Real), s' ∈ Set.Icc (t - depth / S.scalar t x) t →
            2 * S.scalar t x ≤ S.scalar s' y' →
              IsOrientedGoodPoint (I := I) orient eps kappa S D y' s' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y s hn hbad hR hsT hs0
  have hnn : (0 : Real) ≤ depth / S.scalar s y := div_nonneg hdepth hR.le
  have hdouble : 2 * depth / S.scalar s y = 2 * (depth / S.scalar s y) := by ring
  by_cases hex : ∃ (y' : M) (s' : Real), s' ∈ Set.Icc (s - depth / S.scalar s y) s ∧
      2 * S.scalar s y ≤ S.scalar s' y' ∧
      ¬ IsOrientedGoodPoint (I := I) orient eps kappa S D y' s'
  · obtain ⟨y', s', hs'mem, hR2, hbad'⟩ := hex
    have hR' : 0 < S.scalar s' y' := lt_of_lt_of_le (by linarith) hR2
    have hnn' : (0 : Real) ≤ 2 * depth / S.scalar s' y' :=
      div_nonneg (by linarith) hR'.le
    have hhalf : 2 * depth / S.scalar s' y' ≤ depth / S.scalar s y := by
      have h1 : 2 * depth / S.scalar s' y' ≤ 2 * depth / (2 * S.scalar s y) :=
        div_le_div_of_nonneg_left (by linarith) (by linarith) hR2
      have h2 : 2 * depth / (2 * S.scalar s y) = depth / S.scalar s y :=
        mul_div_mul_left depth (S.scalar s y) (by norm_num : (2 : Real) ≠ 0)
      rw [h2] at h1
      exact h1
    have hchain : s - 2 * depth / S.scalar s y ≤ s' - 2 * depth / S.scalar s' y' := by
      have h1 : s - depth / S.scalar s y ≤ s' := hs'mem.1
      linarith
    have hs'0 : 0 ≤ s' - 2 * depth / S.scalar s' y' := le_trans hs0 hchain
    have hs'T : s' ≤ T := le_trans hs'mem.2 hsT
    have hKbound : S.scalar s' y' ≤ K := hK y' s' ⟨by linarith, hs'T⟩
    have hlt : ⌊K / S.scalar s' y'⌋₊ < ⌊K / S.scalar s y⌋₊ :=
      Analysis.Calculus.floor_div_lt_floor_div_of_two_mul_le hR hR2 hKbound
    rw [hn] at hlt
    obtain ⟨x, t, hbadx, hRx, hRle, htle, hwin, hgood⟩ :=
      ih _ hlt y' s' rfl hbad' hR' hs'T hs'0
    exact ⟨x, t, hbadx, hRx, by linarith, le_trans htle hs'mem.2, by linarith, hgood⟩
  · refine ⟨y, s, hbad, hR, le_rfl, le_rfl, by linarith, ?_⟩
    intro y' s' hs' hRy'
    by_contra hcon
    exact hex ⟨y', s', hs', hRy', hcon⟩

theorem exists_orientedBadPointSelected
    {orient : OrientationDatum I} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    {eps kappa T K depth : Real} (hdepth : 0 ≤ depth)
    (hK : ∀ (y : M) (s : Real), s ∈ Set.Icc (0 : Real) T → S.scalar s y ≤ K)
    {xhat : M} {that : Real} (hthat : 1 ≤ that) (hthatT : that ≤ T)
    (hQhat : 0 < S.scalar that xhat) (hdepthQ : depth ≤ S.scalar that xhat / 4)
    (hbad : ¬ IsOrientedGoodPoint (I := I) orient eps kappa S D xhat that) :
    ∃ (x : M) (t : Real),
      OrientedBadPointSelected orient eps kappa S D T depth xhat that x t := by
  have hhalf : 2 * depth / S.scalar that xhat ≤ 1 / 2 := by
    rw [div_le_iff₀ hQhat]
    linarith
  have hs0 : 0 ≤ that - 2 * depth / S.scalar that xhat := by linarith
  obtain ⟨x, t, hbadx, hRx, hRle, htle, hwin, hgood⟩ :=
    exists_orientedBadPoint_of_floor_weight (I := I) (S := S) (orient := orient)
      (eps := eps) (kappa := kappa) (T := T) (K := K)
      hdepth hK _ xhat that rfl hbad hQhat hthatT hs0
  have hdepthRx : 0 ≤ depth / S.scalar t x := div_nonneg hdepth hRx.le
  have hratio : depth / S.scalar t x ≤ 1 / 4 := by
    have h1 : depth / S.scalar t x ≤ depth / S.scalar that xhat :=
      div_le_div_of_nonneg_left hdepth hQhat hRle
    have h2 : depth / S.scalar that xhat ≤ 1 / 4 := by
      rw [div_le_iff₀ hQhat]
      linarith
    linarith
  exact ⟨x, t,
    { bad := hbadx
      scalar_pos := hRx
      scalar_ge := hRle
      time_le := htle
      displacement := by linarith
      time_ge := by linarith
      depth_ratio := hratio
      window_subset := Set.Icc_subset_Icc (by linarith) (le_trans htle hthatT)
      higher_curvature_good := hgood }⟩

end PerFlow

theorem eventually_exists_orientedBadPointSelected
    {Mi : ℕ → Type u} [∀ i, TopologicalSpace (Mi i)] [∀ i, ChartedSpace H (Mi i)]
    [∀ i, IsManifold I ∞ (Mi i)] [∀ i, IsManifold I 1 (Mi i)]
    {Di : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Mi i)}
    {orient : OrientationDatum I} {eps kappa : Real} {T K : ℕ → Real}
    (hK : ∀ (i : ℕ) (y : Mi i) (s : Real),
      s ∈ Set.Icc (0 : Real) (T i) → (S i).scalar s y ≤ K i)
    {xhat : ∀ i, Mi i} {that : ℕ → Real}
    (hthat : ∀ i, 1 ≤ that i) (hthatT : ∀ i, that i ≤ T i)
    (hbad : ∀ i, ¬ IsOrientedGoodPoint (I := I) orient eps kappa (S i) (Di i) (xhat i) (that i))
    (hQhat : Filter.Tendsto (fun i => (S i).scalar (that i) (xhat i))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun i => selectionDepth ((S i).scalar (that i) (xhat i)))
        Filter.atTop Filter.atTop ∧
      ∀ᶠ i in Filter.atTop, ∃ (x : Mi i) (t : Real),
        OrientedBadPointSelected orient eps kappa (S i) (Di i) (T i)
          (selectionDepth ((S i).scalar (that i) (xhat i))) (xhat i) (that i) x t := by
  refine ⟨tendsto_selectionDepth hQhat, ?_⟩
  filter_upwards [hQhat.eventually_gt_atTop 0] with i hi
  have hdepth : selectionDepth ((S i).scalar (that i) (xhat i)) ≤
      (S i).scalar (that i) (xhat i) / 4 := by
    simpa only [selectionDepth] using
      min_le_right (Real.sqrt ((S i).scalar (that i) (xhat i)))
        ((S i).scalar (that i) (xhat i) / 4)
  exact exists_orientedBadPointSelected (I := I) (selectionDepth_nonneg hi.le) (hK i)
    (hthat i) (hthatT i) hi hdepth (hbad i)

def OrientedModelRadiusWorks (I : ModelWithCorners Real E H)
    (eps kappa sigma : Real) (Phi : Real → Real) (orient : OrientationDatum I) (r0 : Real) : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
    (T : Real) (hT : (0 : Real) < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)),
    ModelFlowHypotheses (I := I) kappa sigma Phi T hT S →
    ∀ (x0 : M) (t0 : Real), 1 ≤ t0 → t0 < T → (r0 ^ 2)⁻¹ ≤ S.scalar t0 x0 →
      IsOrientedGoodPoint.{u, uE, uH} (I := I) orient eps kappa S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) x0 t0

theorem modelRadiusWorks_of_oriented
    {eps kappa sigma : Real} {Phi : Real → Real} {orient : OrientationDatum I} {r0 : Real}
    (h : OrientedModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi orient r0) :
    ModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi r0 := by
  intro M itop ichart ism ism1 it2 isc T hT S hyp x0 t0 h1 h2 h3
  exact isGoodPoint_of_isOrientedGoodPoint (h M T hT S hyp x0 t0 h1 h2 h3)

theorem orientedModelRadiusWorks_trivial_iff
    {eps kappa sigma : Real} {Phi : Real → Real} {r0 : Real} :
    OrientedModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi
        (trivialOrientationDatum I) r0 ↔
      ModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi r0 := by
  constructor
  · intro h M itop ichart ism ism1 it2 isc T hT S hyp x0 t0 h1 h2 h3
    exact isOrientedGoodPoint_trivialOrientationDatum_iff.1 (h M T hT S hyp x0 t0 h1 h2 h3)
  · intro h M itop ichart ism ism1 it2 isc T hT S hyp x0 t0 h1 h2 h3
    exact isOrientedGoodPoint_trivialOrientationDatum_iff.2 (h M T hT S hyp x0 t0 h1 h2 h3)

def OrientedSelectedSequenceEventuallyGood (I : ModelWithCorners Real E H)
    (eps kappa sigma : Real) (Phi : Real → Real) (orient : OrientationDatum I) : Prop :=
  ∀ (Mi : ℕ → Type u) [∀ i, TopologicalSpace (Mi i)] [∀ i, ChartedSpace H (Mi i)]
    [∀ i, IsManifold I ∞ (Mi i)] [∀ i, IsManifold I 1 (Mi i)]
    [∀ i, T2Space (Mi i)] [∀ i, SigmaCompactSpace (Mi i)]
    (T : ℕ → Real) (hT : ∀ i, (0 : Real) < T i)
    (S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := Mi i)),
    0 < eps → eps < 1 → 0 < kappa → 0 < sigma →
    Module.finrank Real E = 3 → DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
    (∀ i, ModelFlowHypotheses (I := I) kappa sigma Phi (T i) (hT i) (S i)) →
    ∀ (Tsel : ℕ → Real), (∀ i, Tsel i < T i) →
    ∀ (depth : ℕ → Real) (xhat : ∀ i, Mi i) (that : ℕ → Real) (x : ∀ i, Mi i) (t : ℕ → Real),
    (∀ᶠ i in Filter.atTop, OrientedBadPointSelected (I := I) orient eps kappa (S i) (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (T i) (hT i)) (Tsel i) (depth i)
      (xhat i) (that i) (x i) (t i)) →
    Filter.Tendsto depth Filter.atTop Filter.atTop →
    Filter.Tendsto (fun i => (S i).scalar (t i) (x i)) Filter.atTop Filter.atTop →
    ∀ᶠ i in Filter.atTop, IsOrientedGoodPoint (I := I) orient eps kappa (S i) (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 (T i) (hT i)) (x i) (t i)

theorem orientedSelectedSequenceEventuallyGood_trivial_iff
    {eps kappa sigma : Real} {Phi : Real → Real} :
    OrientedSelectedSequenceEventuallyGood.{u, uE, uH} I eps kappa sigma Phi
        (trivialOrientationDatum I) ↔
      SelectedSequenceEventuallyGood.{u, uE, uH} I eps kappa sigma Phi
        (trivialOrientationDatum I) := by
  constructor
  · intro h Mi itop ichart ism ism1 it2 isc T hT S heps heps1 hkappa hsigma hdim hPhi hhyp
      Tsel hTsel depth xhat that x t hsel hdepth hQ
    refine h Mi T hT S heps heps1 hkappa hsigma hdim hPhi hhyp Tsel hTsel depth xhat that x t
      ?_ hdepth hQ
    filter_upwards [hsel] with i hi
    exact orientedBadPointSelected_trivial_iff.mpr hi
  · intro h Mi itop ichart ism ism1 it2 isc T hT S heps heps1 hkappa hsigma hdim hPhi hhyp
      Tsel hTsel depth xhat that x t hsel hdepth hQ
    refine h Mi T hT S heps heps1 hkappa hsigma hdim hPhi hhyp Tsel hTsel depth xhat that x t
      ?_ hdepth hQ
    filter_upwards [hsel] with i hi
    exact orientedBadPointSelected_trivial_iff.mp hi

private structure OrientedModelTheoremCounterexample (I : ModelWithCorners Real E H)
    (eps kappa sigma : Real) (Phi : Real → Real) (orient : OrientationDatum I) (r0 : Real) where
  M : Type u
  [topology : TopologicalSpace M]
  [charted : ChartedSpace H M]
  [smooth : IsManifold I ∞ M]
  [smooth1 : IsManifold I 1 M]
  [t2 : T2Space M]
  [sigmaCompact : SigmaCompactSpace M]
  T : Real
  hT : (0 : Real) < T
  S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)
  hyp : ModelFlowHypotheses (I := I) kappa sigma Phi T hT S
  x0 : M
  t0 : Real
  one_le_t0 : 1 ≤ t0
  t0_lt_T : t0 < T
  scalar_ge : (r0 ^ 2)⁻¹ ≤ S.scalar t0 x0
  bad : ¬ IsOrientedGoodPoint.{u, uE, uH} (I := I) orient eps kappa S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) x0 t0

private theorem nonempty_orientedModelTheoremCounterexample_of_not_orientedModelRadiusWorks
    {eps kappa sigma : Real} {Phi : Real → Real} {orient : OrientationDatum I} {r0 : Real}
    (h : ¬ OrientedModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi orient r0) :
    Nonempty (OrientedModelTheoremCounterexample.{u, uE, uH} I eps kappa sigma Phi orient r0) := by
  by_contra hc
  refine h ?_
  intro M itop ichart ism ism1 it2 isc T hT S hyp x0 t0 h1 h2 h3
  by_contra hbad
  exact hc ⟨{ M := M, topology := itop, charted := ichart, smooth := ism, smooth1 := ism1
              t2 := it2, sigmaCompact := isc, T := T, hT := hT, S := S, hyp := hyp
              x0 := x0, t0 := t0, one_le_t0 := h1, t0_lt_T := h2, scalar_ge := h3
              bad := hbad }⟩

theorem exists_orientedModelRadius_of_selectedSequenceEventuallyGood
    {eps kappa sigma : Real} {Phi : Real → Real}
    (heps : 0 < eps) (heps1 : eps < 1) (hkappa : 0 < kappa) (hsigma : 0 < sigma)
    (hdim : Module.finrank Real E = 3) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (orient : OrientationDatum.{u, uE, uH} I)
    (hblock : OrientedSelectedSequenceEventuallyGood.{u, uE, uH} I eps kappa sigma Phi orient) :
    ∃ r0 : Real, 0 < r0 ∧ r0 ≤ Real.sqrt eps ∧
      OrientedModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi orient r0 := by
  by_contra hcontra
  have hcon : ∀ r0 : Real, 0 < r0 → r0 ≤ Real.sqrt eps →
      ¬ OrientedModelRadiusWorks.{u, uE, uH} I eps kappa sigma Phi orient r0 := by
    intro r0 h1 h2 h3
    exact hcontra ⟨r0, h1, h2, h3⟩
  have hsq : (0 : Real) < Real.sqrt eps := Real.sqrt_pos.2 heps
  have hrpos : ∀ n : ℕ, (0 : Real) < min (Real.sqrt eps) (1 / ((n : Real) + 1)) := by
    intro n
    have hn : (0 : Real) < 1 / ((n : Real) + 1) := by positivity
    exact lt_min hsq hn
  have hnat : Filter.Tendsto (fun i : ℕ => (i : Real)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨⌈b⌉₊, fun n hn => ?_⟩
    refine le_trans (Nat.le_ceil b) ?_
    exact_mod_cast hn
  have hCE : ∀ n : ℕ, OrientedModelTheoremCounterexample.{u, uE, uH} I eps kappa sigma Phi orient
      (min (Real.sqrt eps) (1 / ((n : Real) + 1))) := fun n =>
    (nonempty_orientedModelTheoremCounterexample_of_not_orientedModelRadiusWorks
      (hcon _ (hrpos n) (min_le_left _ _))).some
  let itop : ∀ n : ℕ, TopologicalSpace (hCE n).M := fun n => (hCE n).topology
  let ichart : ∀ n : ℕ, ChartedSpace H (hCE n).M := fun n => (hCE n).charted
  let ism : ∀ n : ℕ, IsManifold I ∞ (hCE n).M := fun n => (hCE n).smooth
  let ism1 : ∀ n : ℕ, IsManifold I 1 (hCE n).M := fun n => (hCE n).smooth1
  let it2 : ∀ n : ℕ, T2Space (hCE n).M := fun n => (hCE n).t2
  let isc : ∀ n : ℕ, SigmaCompactSpace (hCE n).M := fun n => (hCE n).sigmaCompact
  obtain ⟨K, hK⟩ : ∃ K : ℕ → Real, ∀ (i : ℕ) (y : (hCE i).M) (s : Real),
      s ∈ Set.Icc (0 : Real) ((hCE i).t0) → (hCE i).S.scalar s y ≤ K i := by
    choose K hK using fun i : ℕ => (hCE i).hyp.scalarBddAbove ((hCE i).t0) (hCE i).t0_lt_T
    exact ⟨K, hK⟩
  have hQhat : Filter.Tendsto
      (fun i : ℕ => (hCE i).S.scalar ((hCE i).t0) ((hCE i).x0)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun i => ?_) hnat
    refine le_trans ?_ (hCE i).scalar_ge
    have hden : (0 : Real) < (i : Real) + 1 := by positivity
    have hr : (0 : Real) < min (Real.sqrt eps) (1 / ((i : Real) + 1)) := hrpos i
    have hrle : min (Real.sqrt eps) (1 / ((i : Real) + 1)) ≤ 1 / ((i : Real) + 1) :=
      min_le_right _ _
    have hi0 : (0 : Real) ≤ (i : Real) := Nat.cast_nonneg i
    have hmul : min (Real.sqrt eps) (1 / ((i : Real) + 1)) * ((i : Real) + 1) ≤ 1 := by
      rw [← le_div_iff₀ hden]
      exact hrle
    have hr1 : min (Real.sqrt eps) (1 / ((i : Real) + 1)) ≤ 1 := by
      refine le_trans hrle ?_
      rw [div_le_one hden]
      linarith
    have hsq2 : (0 : Real) < min (Real.sqrt eps) (1 / ((i : Real) + 1)) ^ 2 := pow_pos hr 2
    rw [inv_eq_one_div, le_div_iff₀ hsq2]
    have hm2 : min (Real.sqrt eps) (1 / ((i : Real) + 1)) ^ 2 ≤
        min (Real.sqrt eps) (1 / ((i : Real) + 1)) := by
      rw [pow_two]
      have hmm := mul_le_mul_of_nonneg_left hr1 hr.le
      rwa [mul_one] at hmm
    have hi2 : (i : Real) * min (Real.sqrt eps) (1 / ((i : Real) + 1)) ^ 2 ≤
        (i : Real) * min (Real.sqrt eps) (1 / ((i : Real) + 1)) :=
      mul_le_mul_of_nonneg_left hm2 hi0
    have him : (i : Real) * min (Real.sqrt eps) (1 / ((i : Real) + 1)) ≤
        min (Real.sqrt eps) (1 / ((i : Real) + 1)) * ((i : Real) + 1) := by
      rw [mul_comm (i : Real) (min (Real.sqrt eps) (1 / ((i : Real) + 1)))]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le
    exact le_trans (le_trans hi2 him) hmul
  obtain ⟨hdepthTend, hev⟩ :=
    eventually_exists_orientedBadPointSelected (I := I) (Mi := fun i => (hCE i).M)
      (Di := fun i => Analysis.TimeInterval.RealTimeInterval.closedOpen 0 ((hCE i).T) ((hCE i).hT))
      (S := fun i => (hCE i).S) (eps := eps) (kappa := kappa)
      (T := fun i => (hCE i).t0) (K := K) hK (xhat := fun i => (hCE i).x0)
      (that := fun i => (hCE i).t0) (fun i => (hCE i).one_le_t0) (fun _ => le_rfl)
      (fun i => (hCE i).bad) hQhat
  have hchoice : ∀ i : ℕ, ∃ (y : (hCE i).M) (s : Real),
      (∃ (y' : (hCE i).M) (s' : Real), OrientedBadPointSelected (I := I) orient eps kappa ((hCE i).S) (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 ((hCE i).T) ((hCE i).hT))
          ((hCE i).t0) (selectionDepth ((hCE i).S.scalar ((hCE i).t0) ((hCE i).x0)))
          ((hCE i).x0) ((hCE i).t0) y' s') →
        OrientedBadPointSelected (I := I) orient eps kappa ((hCE i).S) (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 ((hCE i).T) ((hCE i).hT)) ((hCE i).t0)
          (selectionDepth ((hCE i).S.scalar ((hCE i).t0) ((hCE i).x0)))
          ((hCE i).x0) ((hCE i).t0) y s := by
    intro i
    by_cases h : ∃ (y' : (hCE i).M) (s' : Real), OrientedBadPointSelected (I := I) orient eps kappa
        ((hCE i).S) (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 ((hCE i).T) ((hCE i).hT)) ((hCE i).t0)
        (selectionDepth ((hCE i).S.scalar ((hCE i).t0) ((hCE i).x0)))
        ((hCE i).x0) ((hCE i).t0) y' s'
    · obtain ⟨y, s, hy⟩ := h
      exact ⟨y, s, fun _ => hy⟩
    · exact ⟨(hCE i).x0, 0, fun h' => absurd h' h⟩
  choose xsel tsel hxsel using hchoice
  have hsel : ∀ᶠ i in Filter.atTop, OrientedBadPointSelected (I := I) orient eps kappa ((hCE i).S) (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 ((hCE i).T) ((hCE i).hT))
      ((hCE i).t0) (selectionDepth ((hCE i).S.scalar ((hCE i).t0) ((hCE i).x0)))
      ((hCE i).x0) ((hCE i).t0) (xsel i) (tsel i) := by
    filter_upwards [hev] with i hi
    exact hxsel i hi
  have hQsel : Filter.Tendsto (fun i : ℕ => (hCE i).S.scalar (tsel i) (xsel i))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hQhat
    filter_upwards [hsel] with i hi
    exact hi.scalar_ge
  have hgood := hblock (fun i => (hCE i).M) (fun i => (hCE i).T) (fun i => (hCE i).hT)
    (fun i => (hCE i).S) heps heps1 hkappa hsigma hdim hPhi (fun i => (hCE i).hyp)
    (fun i => (hCE i).t0) (fun i => (hCE i).t0_lt_T)
    (fun i => selectionDepth ((hCE i).S.scalar ((hCE i).t0) ((hCE i).x0)))
    (fun i => (hCE i).x0) (fun i => (hCE i).t0) xsel tsel hsel hdepthTend hQsel
  obtain ⟨i, hgi, hsi⟩ := (hgood.and hsel).exists
  exact hsi.bad hgi

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

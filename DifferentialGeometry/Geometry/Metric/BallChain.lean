module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Geometry.Geodesic.SeedSegment
public import DifferentialGeometry.Geometry.Metric.ForwardTransfer
public import DifferentialGeometry.Geometry.Metric.RestrictionDistance
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Analysis.Sequences.Basic

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set TopologicalSpace
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Metric

theorem exists_ball_chain_of_radial_geodesics_of_step
    {X : Type*} [PseudoEMetricSpace X] (p : X) {S δ : ℝ}
    (hS : 0 ≤ S) (N : ℕ) (hN : 0 < N)
    (hstep : S / (N : ℝ) ≤ δ)
    (hseg : ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ γ : ℝ → X, γ 0 = p ∧ γ (edist p x).toReal = x ∧
        ∀ s ∈ Icc 0 (edist p x).toReal, ∀ t ∈ Icc 0 (edist p x).toReal,
          edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ c : ℕ → X, c 0 = p ∧ c N = x ∧
        (∀ k ≤ N, edist p (c k) ≤ ENNReal.ofReal S) ∧
        ∀ k < N, edist (c k) (c (k + 1)) ≤ ENNReal.ofReal δ := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  intro x hx
  obtain ⟨γ, h0, hL, hdist⟩ := hseg x hx
  let L := (edist p x).toReal
  change γ L = x at hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have hLS : L ≤ S := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    simpa only [L, ENNReal.toReal_ofReal hS] using hle
  have hparam (k : ℕ) (hk : k ≤ N) : (k : ℝ) * L / (N : ℝ) ∈ Icc 0 L := by
    refine ⟨by positivity, ?_⟩
    apply (div_le_iff₀ hNr).mpr
    have hkn : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    nlinarith
  let c : ℕ → X := fun k => γ ((k : ℝ) * L / (N : ℝ))
  have htimeN : (N : ℝ) * L / (N : ℝ) = L := by field_simp
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · simpa only [c, Nat.cast_zero, zero_mul, zero_div] using h0
  · simpa only [c, htimeN] using hL
  · intro k hk
    change edist p (γ ((k : ℝ) * L / (N : ℝ))) ≤ ENNReal.ofReal S
    have hkL := hparam k hk
    have hkL' : (k : ℝ) * L / (N : ℝ) ∈ Icc 0 (edist p x).toReal := by
      simpa only [L] using hkL
    have hd := hdist 0 ⟨le_rfl, ENNReal.toReal_nonneg⟩ ((k : ℝ) * L / (N : ℝ)) hkL'
    rw [← h0, hd, zero_sub, abs_neg, abs_of_nonneg hkL.1]
    exact ENNReal.ofReal_le_ofReal (hkL.2.trans hLS)
  · intro k hk
    change edist (γ ((k : ℝ) * L / (N : ℝ)))
      (γ (((k + 1 : ℕ) : ℝ) * L / (N : ℝ))) ≤ ENNReal.ofReal δ
    have hkL := hparam k hk.le
    have hk1L := hparam (k + 1) hk
    have hkL' : (k : ℝ) * L / (N : ℝ) ∈ Icc 0 (edist p x).toReal := by
      simpa only [L] using hkL
    have hk1L' : ((k + 1 : ℕ) : ℝ) * L / (N : ℝ) ∈ Icc 0 (edist p x).toReal := by
      simpa only [L] using hk1L
    have hd := hdist ((k : ℝ) * L / (N : ℝ)) hkL'
      (((k + 1 : ℕ) : ℝ) * L / (N : ℝ)) hk1L'
    rw [hd]
    have hdiff : (k : ℝ) * L / (N : ℝ) - ((k + 1 : ℕ) : ℝ) * L / (N : ℝ) =
        -(L / (N : ℝ)) := by push_cast; ring
    rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hL0 hNr.le)]
    exact ENNReal.ofReal_le_ofReal
      ((div_le_div_of_nonneg_right hLS hNr.le).trans hstep)

theorem exists_uniform_ball_chain_of_radial_geodesics
    {X : Type*} [PseudoEMetricSpace X] (p : X) {S δ : ℝ}
    (hS : 0 ≤ S) (hδ : 0 < δ)
    (hseg : ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ γ : ℝ → X, γ 0 = p ∧ γ (edist p x).toReal = x ∧
        ∀ s ∈ Icc 0 (edist p x).toReal, ∀ t ∈ Icc 0 (edist p x).toReal,
          edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    ∃ N : ℕ, 0 < N ∧ ∀ x, edist p x ≤ ENNReal.ofReal S →
      ∃ c : ℕ → X, c 0 = p ∧ c N = x ∧
        (∀ k ≤ N, edist p (c k) ≤ ENNReal.ofReal S) ∧
        ∀ k < N, edist (c k) (c (k + 1)) ≤ ENNReal.ofReal δ := by
  let N := Nat.ceil (S / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep : S / (N : ℝ) ≤ δ := by
    have hceil := Nat.le_ceil (S / δ)
    have hbound : S / δ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul := (div_le_iff₀ hδ).mp hbound
    exact (div_le_iff₀ hNr).mpr (by nlinarith)
  exact ⟨N, hN,
    exists_ball_chain_of_radial_geodesics_of_step p hS N hN hstep hseg⟩

section CompactBallChain

open DifferentialGeometry
open DifferentialGeometry.Geometry.Geodesic
open DifferentialGeometry.Topology.Manifold.Background

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace in
theorem exists_uniform_compact_ball_chain {S δ : ℝ} (hS : 0 ≤ S) (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M]
      (g : SmoothRiemannianMetric ThreeModel M) (p x : M),
      x ∈ riemannianClosedBallOf g p S → ∃ points : ℕ → M,
        points 0 = p ∧ points N = x ∧
        (∀ k ≤ N, points k ∈ riemannianClosedBallOf g p S) ∧
        ∀ k < N, riemannianEDistOf g (points k) (points (k + 1)) ≤ ENNReal.ofReal δ := by
  let N := Nat.ceil (S / δ) + 1
  have hN : 0 < N := Nat.succ_pos _
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep : S / (N : ℝ) ≤ δ := by
    have hceil := Nat.le_ceil (S / δ)
    have hbound : S / δ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul := (div_le_iff₀ hδ).mp hbound
    exact (div_le_iff₀ hNr).mpr (by nlinarith)
  refine ⟨N, hN, ?_⟩
  intro M _ _ _ _ _ g p x hx
  let : RiemannianBundle (TangentSpace ThreeModel : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace ThreeModel : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : RegularSpace M := inferInstance
  let : PseudoEMetricSpace M :=
    PseudoEMetricSpace.ofEDistOfTopology (riemannianEDistOf g)
      (fun a => riemannianEDistOf_self g a)
      (fun a b => riemannianEDistOf_comm g a b)
      (fun a b c => riemannianEDistOf_triangle g a b c)
      (fun a => (Filter.basis_sets (𝓝 a)).to_hasBasis'
        (fun _ hs => setOfPred_riemannianEDist_lt_subset_nhds' (I := ThreeModel) hs)
        (fun _ hc => eventually_riemannianEDist_lt (I := ThreeModel) a hc))
  have hseg : ∀ z, edist p z ≤ ENNReal.ofReal S →
      ∃ γ : ℝ → M, γ 0 = p ∧ γ (edist p z).toReal = z ∧
        ∀ s ∈ Icc 0 (edist p z).toReal, ∀ t ∈ Icc 0 (edist p z).toReal,
          edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
    intro z hz
    by_cases hpz : p = z
    · subst z
      refine ⟨fun _ => p, rfl, ?_, ?_⟩
      · rfl
      · intro s hs t ht
        have hzero : (edist p p).toReal = 0 := by simp
        have hs0 : s = 0 := le_antisymm (by simpa [hzero] using hs.2) hs.1
        have ht0 : t = 0 := le_antisymm (by simpa [hzero] using ht.2) ht.1
        subst s
        subst t
        simp
    · have hzS : riemannianEDistOf g p z ≤ ENNReal.ofReal S := hz
      have hzopen : z ∈ riemannianBallOf g p (S + 1) :=
        hzS.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      obtain ⟨L, γ, hL, -, hstart, hend, -, -, hdist⟩ :=
        exists_seed_segment_of_compact g p z hzopen hpz
      have hdistpz : riemannianEDistOf g p z = ENNReal.ofReal L := by
        rw [← hstart, ← hend, hdist 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩,
          zero_sub, abs_neg, abs_of_nonneg hL]
      have hLz : (edist p z).toReal = L := by
        change (riemannianEDistOf g p z).toReal = L
        rw [hdistpz, ENNReal.toReal_ofReal hL]
      refine ⟨γ, hstart, ?_, ?_⟩
      · rw [hLz]
        exact hend
      · intro s hs t ht
        have hs' : s ∈ Icc 0 L := by simpa only [hLz] using hs
        have ht' : t ∈ Icc 0 L := by simpa only [hLz] using ht
        change riemannianEDistOf g (γ s) (γ t) = ENNReal.ofReal |s - t|
        exact hdist s hs' t ht'
  have hxS : edist p x ≤ ENNReal.ofReal S := hx
  obtain ⟨points, hstart, hend, hinside, hstepdist⟩ :=
    exists_ball_chain_of_radial_geodesics_of_step p hS N hN hstep hseg x hxS
  refine ⟨points, hstart, hend, ?_, ?_⟩
  · intro k hk
    exact hinside k hk
  · intro k hk
    exact hstepdist k hk

end CompactBallChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem riemannianEDistOf_lt_of_ball_center
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    {p : M} {δ : ℝ}
    (hdom : ∀ q, q ∈ riemannianBallOf g p δ →
      ∀ v : TangentSpace I q, h.inner q v v ≤ c * g.inner q v v)
    (w : M) (hw : w ∈ riemannianBallOf g p δ) :
    riemannianEDistOf h p w < ENNReal.ofReal (Real.sqrt c * δ) := by
  exact riemannianBallOf_subset_of_inner_le_mul g h p (r := δ) hc hdom hw

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    {N : ℕ} {p : ℕ → M} {δ : ℕ → ℝ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hchain : ∀ k < N, p (k + 1) ∈ riemannianBallOf g (p k) (δ k))
    (hdom : ∀ x : M, (∃ k ≤ N, x ∈ riemannianBallOf g (p k) (δ k)) →
      ∀ v : TangentSpace I x, h.inner x v v ≤ c * g.inner x v v) :
    ∀ k ≤ N, ∀ w : M, w ∈ riemannianBallOf g (p k) (δ k) →
      riemannianEDistOf h (p 0) w <
        ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1), δ i) := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    have h0 := riemannianEDistOf_lt_of_ball_center g h hc
      (fun q hq v => hdom q ⟨0, Nat.zero_le _, hq⟩ v) w hw
    rwa [zero_add, Finset.sum_range_one]
  | succ k ih =>
    intro hk w hw
    have hkN : k < N := hk
    have hmem := hchain k hkN
    have h1 := ih hkN.le (p (k + 1)) hmem
    have h2 := riemannianEDistOf_lt_of_ball_center g h hc
      (fun q hq v => hdom q ⟨k + 1, hk, hq⟩ v) w hw
    have hs0 : 0 ≤ ∑ i ∈ Finset.range (k + 1), δ i :=
      Finset.sum_nonneg fun i hi => (hδ i (by
        have := Finset.mem_range.mp hi
        omega)).le
    have hsq := Real.sqrt_nonneg c
    calc riemannianEDistOf h (p 0) w ≤
          riemannianEDistOf h (p 0) (p (k + 1)) + riemannianEDistOf h (p (k + 1)) w :=
          riemannianEDistOf_triangle h (p 0) (p (k + 1)) w
      _ < ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1), δ i) +
          ENNReal.ofReal (Real.sqrt c * δ (k + 1)) := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1 + 1), δ i) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hsq hs0) (mul_nonneg hsq (hδ (k + 1) hk).le),
            Finset.sum_range_succ _ (k + 1), mul_add]

theorem riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain_restrictOpen
    [FiniteDimensional ℝ E]
    (g : SmoothRiemannianMetric I M) (U : Opens M) [T2Space U]
    (h : SmoothRiemannianMetric I U) {c : ℝ} (hc : 0 < c)
    {N : ℕ} {p : ℕ → M} {δ : ℕ → ℝ} (hδ : ∀ k ≤ N, 0 < δ k)
    (hU : ∀ k ≤ N, riemannianBallOf g (p k) (δ k) ⊆ U)
    (hchain : ∀ k < N, p (k + 1) ∈ riemannianBallOf g (p k) (δ k))
    (hdom : ∀ q : U, (∃ k ≤ N, (q : M) ∈ riemannianBallOf g (p k) (δ k)) →
      ∀ v : TangentSpace I q, h.inner q v v ≤ c * (g.restrictOpen U).inner q v v)
    (y : U) (hy : (y : M) = p 0) :
    ∀ k ≤ N, ∀ w : U, (w : M) ∈ riemannianBallOf g (p k) (δ k) →
      riemannianEDistOf h y w <
        ENNReal.ofReal (Real.sqrt c * ∑ i ∈ Finset.range (k + 1), δ i) := by
  let gU := g.restrictOpen U
  have hmem (k : ℕ) (hk : k ≤ N) : p k ∈ U := by
    refine hU k hk ?_
    change riemannianEDistOf g (p k) (p k) < ENNReal.ofReal (δ k)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (hδ k hk)
  let pU : ℕ → U := fun k =>
    if hk : k ≤ N then ⟨p k, hmem k hk⟩ else ⟨p 0, hmem 0 (Nat.zero_le N)⟩
  have hpU (k : ℕ) (hk : k ≤ N) : (pU k : M) = p k := by
    simp only [pU, hk, dite_true]
  have hchainU : ∀ k < N, pU (k + 1) ∈ riemannianBallOf gU (pU k) (δ k) := by
    intro k hk
    change riemannianEDistOf gU (pU k) (pU (k + 1)) < ENNReal.ofReal (δ k)
    have hamb : riemannianEDistOf g (pU k : M) (pU (k + 1) : M) <
        ENNReal.ofReal (δ k) := by
      change (pU (k + 1) : M) ∈ riemannianBallOf g (pU k) (δ k)
      simpa only [hpU k hk.le, hpU (k + 1) hk] using hchain k hk
    exact riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
      g U (pU k) (pU (k + 1)) (by simpa only [hpU k hk.le] using hU k hk.le) hamb
  have hdomU : ∀ q : U, (∃ k ≤ N, q ∈ riemannianBallOf gU (pU k) (δ k)) →
      ∀ v : TangentSpace I q, h.inner q v v ≤ c * gU.inner q v v := by
    intro q hq v
    obtain ⟨k, hk, hqk⟩ := hq
    have hqM : (q : M) ∈ riemannianBallOf g (p k) (δ k) := by
      change riemannianEDistOf g (p k) (q : M) < ENNReal.ofReal (δ k)
      have hlt : riemannianEDistOf g (pU k : M) (q : M) < ENNReal.ofReal (δ k) :=
        (riemannianEDistOf_le_restrictOpen g U (pU k) q).trans_lt hqk
      simpa only [hpU k hk] using hlt
    simpa only [gU] using hdom q ⟨k, hk, hqM⟩ v
  have hmain := riemannianEDistOf_lt_sqrt_mul_sum_of_ball_chain
    gU h hc hδ hchainU hdomU
  have hpU0 : pU 0 = y := by
    apply Subtype.ext
    rw [hpU 0 (Nat.zero_le N), ← hy]
  intro k hk w hw
  have hwU : w ∈ riemannianBallOf gU (pU k) (δ k) := by
    change riemannianEDistOf gU (pU k) w < ENNReal.ofReal (δ k)
    have hamb : riemannianEDistOf g (pU k : M) (w : M) < ENNReal.ofReal (δ k) := by
      change (w : M) ∈ riemannianBallOf g (pU k) (δ k)
      simpa only [hpU k hk] using hw
    exact riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
      g U (pU k) w (by simpa only [hpU k hk] using hU k hk) hamb
  simpa only [hpU0] using hmain k hk w hwU


namespace BallChain

theorem riemannianEDistOf_le_sum_range_of_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {p : ℕ → M} {r : ℕ → Real}
    (hchain : ∀ k : ℕ, riemannianEDistOf (I := I) g (p k) (p (k + 1)) ≤
      ENNReal.ofReal (r k)) :
    ∀ n : ℕ, riemannianEDistOf (I := I) g (p 0) (p n) ≤
      ∑ k ∈ Finset.range n, ENNReal.ofReal (r k) := by
  intro n
  induction n with
  | zero => simp [riemannianEDistOf_self]
  | succ n ih =>
    calc riemannianEDistOf (I := I) g (p 0) (p (n + 1))
        ≤ riemannianEDistOf (I := I) g (p 0) (p n) +
            riemannianEDistOf (I := I) g (p n) (p (n + 1)) :=
          riemannianEDistOf_triangle (I := I) g (p 0) (p n) (p (n + 1))
      _ ≤ (∑ k ∈ Finset.range n, ENNReal.ofReal (r k)) + ENNReal.ofReal (r n) :=
          add_le_add ih (hchain n)
      _ = ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (r k) := by
          rw [Finset.sum_range_succ]

theorem riemannianEDistOf_lt_geomSeries_of_chain {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {p : ℕ → M} {Q D : Real} (hD : 1 < D) (hQ : 0 < Q)
    (hchain : ∀ k : ℕ, riemannianEDistOf (I := I) g (p k) (p (k + 1)) ≤
      ENNReal.ofReal (1 / Real.sqrt (D ^ k * Q))) :
    ∀ n : ℕ, riemannianEDistOf (I := I) g (p 0) (p n) <
      ENNReal.ofReal (1 / Real.sqrt Q * (1 - 1 / Real.sqrt D)⁻¹) := by
  have hDpos : 0 < D := lt_trans zero_lt_one hD
  have htermpos : ∀ k : ℕ, 0 ≤ 1 / Real.sqrt (D ^ k * Q) := by
    intro k
    rw [one_div]
    exact (inv_pos.2 (Real.sqrt_pos.2 (mul_pos (pow_pos hDpos k) hQ))).le
  have hgeom : 0 < 1 / Real.sqrt Q * (1 - 1 / Real.sqrt D)⁻¹ := by
    have h1 : 0 < 1 / Real.sqrt Q := by
      rw [one_div]
      exact inv_pos.2 (Real.sqrt_pos.2 hQ)
    have h2 : 0 < 1 - 1 / Real.sqrt D := by
      have hlt : 1 / Real.sqrt D < 1 := by
        rw [one_div, inv_lt_one₀ (Real.sqrt_pos.2 hDpos)]
        simpa [Real.sqrt_one] using
          Real.sqrt_lt_sqrt (by norm_num : (0 : Real) ≤ 1) hD
      linarith
    exact mul_pos h1 (inv_pos.2 h2)
  intro n
  refine lt_of_le_of_lt
    (riemannianEDistOf_le_sum_range_of_chain (I := I) g hchain n) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => htermpos k)]
  exact (ENNReal.ofReal_lt_ofReal_iff hgeom).2
    (DifferentialGeometry.Analysis.Sequences.sum_range_one_div_sqrt_mul_lt hD hQ n)

end BallChain

universe w

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem monotone_and_cover_of_riemannianBallOf_eq {P : PointedRiemannianManifold.{w, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel}
    (hconn : ConnectedSpace P.M) {V : ℕ → Opens P.M}
    (hV : ∀ k, (V k : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) :
    Monotone V ∧ ∀ x : P.M, ∃ k, x ∈ V k := by
  refine ⟨fun k l hkl z hz => ?_, fun x => ?_⟩
  · change z ∈ (V l : Set P.M)
    have hz' : z ∈ (V k : Set P.M) := hz
    rw [hV] at hz' ⊢
    refine DifferentialGeometry.riemannianBallOf_mono _ _ ?_ hz'
    have : ((k + 1 : ℕ) : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hkl 1
    linarith
  · have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr ?_
    push_cast
    linarith


end DifferentialGeometry.Geometry.Metric

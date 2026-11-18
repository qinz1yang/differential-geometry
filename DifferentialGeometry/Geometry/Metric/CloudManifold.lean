module

public import DifferentialGeometry.Geometry.Metric.LargeCloudNearestBindings
public import DifferentialGeometry.Geometry.Metric.LargeCloudStageMean
public import DifferentialGeometry.Geometry.Metric.LargeCloudCover
public import DifferentialGeometry.Analysis.Calculus.Inverse.SmoothLocalInverse
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Ball
public import DifferentialGeometry.Analysis.InnerProductSpace.RetainedCoordinateOrthogonalGraph
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection.Basic
public import DifferentialGeometry.Topology.Manifold.SmoothExtension
public import DifferentialGeometry.Analysis.ParameterSelection.ThresholdModulus

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Function DifferentialGeometry.Analysis
open scoped BigOperators NNReal ContDiff Manifold Topology

namespace DifferentialGeometry.MetricGeometry

universe u

section Defs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def cloudDomain (S : Set H) (r : H → ℝ) : TopologicalSpace.Opens H :=
  ⟨⋃ x : S, ((⟨ball (x : H) (r x), isOpen_ball⟩ : TopologicalSpace.Opens H) : Set H),
    isOpen_iUnion (fun x : S =>
      (⟨ball (x : H) (r x), isOpen_ball⟩ : TopologicalSpace.Opens H).isOpen)⟩

def cloudWeight (ε : ℝ) (r : H → ℝ) {I : Set H} (hI : I.Finite) (i y : H) : ℝ :=
  ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y /
    (∑ a ∈ hI.toFinset, ballCutoff a (40 * ε⁻¹ * r a) (2 * (40 * ε⁻¹ * r a)) y)

def cloudSpectralSubmodule (ε : ℝ) (r : H → ℝ) (P : H → Submodule ℝ H) {I : Set H} (hI : I.Finite)
    (y : H) : Submodule ℝ H :=
  ⨆ μ ∈ ball (1 : ℝ) (1 / 2), Module.End.eigenspace
    (∑ i ∈ hI.toFinset, cloudWeight ε r hI i y • (P i)ᗮ.starProjection).toLinearMap μ

def cloudSpectralSection (ε : ℝ) (r : H → ℝ) (P : H → Submodule ℝ H) {I : Set H} (hI : I.Finite)
    (y : H) : H :=
  (cloudSpectralSubmodule ε r P hI y).starProjection
    (y - ∑ i ∈ hI.toFinset, cloudWeight ε r hI i y • i)

def cloudTube (ε : ℝ) (r : H → ℝ) (I : Set H) : Set H :=
  ⋃ i ∈ I, ball i (20 * ε⁻¹ * r i)

def cloudZeroSet (ε : ℝ) (r : H → ℝ) (P : H → Submodule ℝ H) {I : Set H}
    (hI : I.Finite) : Set H :=
  {z | z ∈ cloudTube ε r I ∧ cloudSpectralSection ε r P hI z = 0}

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem mem_cloudDomain {S : Set H} {r : H → ℝ} {z : H} :
    z ∈ cloudDomain S r ↔ ∃ x ∈ S, z ∈ ball x (r x) := by
  change z ∈ ⋃ x : S, ball (x : H) (r x) ↔ _
  simp only [mem_iUnion, Subtype.exists, exists_prop]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem mem_cloudDomain_of_mem {S : Set H} {r : H → ℝ} {x z : H} (hx : x ∈ S)
    (hz : z ∈ ball x (r x)) : z ∈ cloudDomain S r :=
  mem_cloudDomain.mpr ⟨x, hx, hz⟩

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem cloudDomain_coe (S : Set H) (r : H → ℝ) :
    (cloudDomain S r : Set H) = ⋃ x ∈ S, ball x (r x) := by
  ext z
  change z ∈ ⋃ x : S, ball (x : H) (r x) ↔ _
  simp only [mem_iUnion, Subtype.exists, exists_prop]

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem isOpen_cloudTube (ε : ℝ) (r : H → ℝ) (I : Set H) : IsOpen (cloudTube ε r I) :=
  isOpen_biUnion fun _ _ => isOpen_ball

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem cloudWeight_nonneg (ε : ℝ) (r : H → ℝ) {I : Set H} (hI : I.Finite) (i y : H) :
    0 ≤ cloudWeight ε r hI i y :=
  normalized_ballCutoff_nonneg hI.toFinset (fun a => a) (fun a => 40 * ε⁻¹ * r a) i y

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem mem_ball_of_cloudWeight_ne_zero {ε : ℝ} (hε : 0 < ε) {r : H → ℝ} {I : Set H} (hI : I.Finite)
    {i y : H} (hri : 0 < r i) (hne : cloudWeight ε r hI i y ≠ 0) :
    y ∈ ball i (80 * ε⁻¹ * r i) := by
  have hpos : 0 < 40 * ε⁻¹ * r i := by positivity
  have hnum : ballCutoff i (40 * ε⁻¹ * r i) (2 * (40 * ε⁻¹ * r i)) y ≠ 0 := by
    intro h0
    apply hne
    simp only [cloudWeight, h0, zero_div]
  have hb := ballCutoff_support_subset_ball hpos.le (by linarith) hnum
  have heq : 2 * (40 * ε⁻¹ * r i) = 80 * ε⁻¹ * r i := by ring
  rwa [heq] at hb

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem exists_mem_closedBall_of_mem_cloudTube {ε : ℝ} (hε : 0 < ε) {r : H → ℝ} {I : Set H} (hI : I.Finite)
    (hr : ∀ i ∈ I, 0 < r i) {y : H} (hy : y ∈ cloudTube ε r I) :
    ∃ i ∈ hI.toFinset, dist y i ≤ 40 * ε⁻¹ * r i := by
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
  refine ⟨i, hI.mem_toFinset.mpr hi, ?_⟩
  have h1 : dist y i < 20 * ε⁻¹ * r i := hyi
  have h2 : 0 < ε⁻¹ * r i := by have := hr i hi; positivity
  linarith

omit [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] in
theorem sum_cloudWeight_eq_one {ε : ℝ} (hε : 0 < ε) {r : H → ℝ} {I : Set H} (hI : I.Finite)
    (hr : ∀ i ∈ I, 0 < r i) {y : H} (hy : y ∈ cloudTube ε r I) :
    ∑ i ∈ hI.toFinset, cloudWeight ε r hI i y = 1 :=
  sum_normalized_ballCutoffs_eq_one_of_cover hI.toFinset (fun a => a) (fun a => 40 * ε⁻¹ * r a)
    (fun a ha => by have := hr a (hI.mem_toFinset.mp ha); positivity)
    (exists_mem_closedBall_of_mem_cloudTube hε hI hr hy)

omit [FiniteDimensional ℝ H] in
theorem cloudWeight_contDiffOn {ε : ℝ} (hε : 0 < ε) {r : H → ℝ} {I : Set H} (hI : I.Finite)
    (hr : ∀ i ∈ I, 0 < r i) (i : H) :
    ContDiffOn ℝ ∞ (cloudWeight ε r hI i) (cloudTube ε r I) :=
  contDiffOn_normalized_ballCutoff_of_cover hI.toFinset (fun a => a) (fun a => 40 * ε⁻¹ * r a)
    (fun a ha => by have := hr a (hI.mem_toFinset.mp ha); positivity)
    (fun _ hy => exists_mem_closedBall_of_mem_cloudTube hε hI hr hy) i

end Defs

section Output

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

structure CloudManifold (k K : ℕ) (ε cw : ℝ) (S T : Set H) (r : H → ℝ)
    (P : H → Submodule ℝ H) where
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 10
  radius_pos : ∀ x ∈ S, 0 < r x
  I : Set H
  hI : I.Finite
  I_subset : I ⊆ S
  disjoint : I.PairwiseDisjoint (fun i => ball i (r i))
  cover : ∀ x ∈ S, ∃ i ∈ I, r x ≤ 2 * r i ∧ dist x i < 3 * r i
  tube : (⋃ x ∈ S, ball x (8 * ε⁻¹ * r x)) ⊆ cloudTube ε r I
  weight_bound : ∀ x ∈ S, ∀ y ∈ ball x (8 * ε⁻¹ * r x),
    ∑ i ∈ hI.toFinset, ‖fderiv ℝ (cloudWeight ε r hI i) y‖ ≤ cw / r x
  proper : IsProperMap (fun z : cloudZeroSet ε r P hI => (⟨z.1, z.2.1⟩ : cloudTube ε r I))
  [cs : ChartedSpace (Fin k → ℝ) (cloudZeroSet ε r P hI)]
  isManifold : IsManifold 𝓘(ℝ, Fin k → ℝ) ∞ (cloudZeroSet ε r P hI)
  embedding : _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, H) ∞
    (Subtype.val : cloudZeroSet ε r P hI → H)
  p : C^∞⟮𝓘(ℝ, H), cloudDomain S r; 𝓘(ℝ, Fin k → ℝ), cloudZeroSet ε r P hI⟯
  submersion : _root_.Manifold.IsSubmersion 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) ∞ p
  nearest : ∀ z : cloudDomain S r,
    IsMinOn (fun y => dist (z : H) y) (cloudZeroSet ε r P hI) (p z : H) ∧
      (∀ y ∈ cloudZeroSet ε r P hI,
        IsMinOn (fun w => dist (z : H) w) (cloudZeroSet ε r P hI) y → y = (p z : H))
  value_deriv : ∀ x : S, ∀ (z : H) (hz : z ∈ ball (x : H) (r x)),
    ‖(p ⟨z, mem_iUnion.mpr ⟨x, hz⟩⟩ : H) - ((x : H) + (P x).starProjection (z - x))‖ ≤
        ε * r x ∧
      (let D : H →L[ℝ] H := mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : cloudDomain S r => (p y : H))
          ⟨z, mem_iUnion.mpr ⟨x, hz⟩⟩;
        ‖D - (P x).starProjection‖ ≤ ε)
  ambient_jets : ∀ x : S, ∀ z ∈ ball (x : H) (r x), ∀ j ≤ K,
    ‖iteratedFDeriv ℝ j (fun y => nearestAmbientExtension (cloudDomain S r)
        (cloudZeroSet ε r P hI) p y - ((x : H) + (P x).starProjection (y - x))) z‖ ≤
      (ε / 3) * r x * ((r x)⁻¹) ^ j
  retraction : ∀ z : cloudZeroSet ε r P hI, ∀ hz : (z : H) ∈ cloudDomain S r,
    p ⟨(z : H), hz⟩ = z
  normal_proj : ∀ x : S, ∀ z : cloudZeroSet ε r P hI, (z : H) ∈ ball (x : H) (r x) →
    ‖actualZeroSetNormalProjector k (cloudZeroSet ε r P hI) z - (P x)ᗮ.starProjection‖ ≤ ε
  proper_over : IsProperMap (Subtype.val :
    {z : (⋃ x ∈ S, ball x (r x) : Set H) | (z : H) ∈ cloudZeroSet ε r P hI} →
      (⋃ x ∈ S, ball x (r x) : Set H))
  near_cloud : cloudZeroSet ε r P hI ⊆ ⋃ q ∈ T, ball q (ε * r q)
  hausdorff : ∀ x ∈ S,
    hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 ε⁻¹)
        (((fun y => (r x)⁻¹ • (y - x)) '' cloudZeroSet ε r P hI) ∩ closedBall 0 ε⁻¹) ≤
        ENNReal.ofReal (7 * ε / 16) ∧
      hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 ε⁻¹)
        (((fun y => (r x)⁻¹ • (y - x)) '' cloudZeroSet ε r P hI) ∩ ball 0 ε⁻¹) ≤
        ENNReal.ofReal (7 * ε / 16)
  g : ∀ x : S, P x → (P x)ᗮ
  graph_smooth : ∀ x : S, ContDiffOn ℝ ∞ (g x) (ball 0 (4 * ε⁻¹ * r x))
  graph_mem : ∀ x : S, ∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ‖g x t‖ ≤ r x / 4 ∧
    (x : H) + orthogonalCoordinateSum (P x) (t, g x t) ∈ cloudZeroSet ε r P hI
  graph_unique : ∀ x : S, ∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
    ∀ n ∈ closedBall (0 : (P x)ᗮ) (r x),
      cloudSpectralSection ε r P hI ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 →
        n = g x t
  graph_eq : ∀ x : S, cloudZeroSet ε r P hI ∩ ball (x : H) (3 * ε⁻¹ * r x) =
    {z : H | ∃ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x),
      z = (x : H) + orthogonalCoordinateSum (P x) (t, g x t)} ∩ ball (x : H) (3 * ε⁻¹ * r x)
  graph_jets : ∀ x : S, ∀ t ∈ ball (0 : P x) (4 * ε⁻¹ * r x), ∀ j ≤ K + 1,
    ‖iteratedFDeriv ℝ j (g x) t‖ ≤ (ε / 3) * r x * ((r x)⁻¹) ^ j

namespace CloudManifold

variable {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}

abbrev zeroSet (O : CloudManifold k K ε cw S T r P) : Set H := cloudZeroSet ε r P O.hI

def ambient (O : CloudManifold k K ε cw S T r P) : H → H :=
  nearestAmbientExtension (cloudDomain S r) (cloudZeroSet ε r P O.hI) O.p

theorem ambient_eq (O : CloudManifold k K ε cw S T r P) (z : H)
    (hz : z ∈ cloudDomain S r) : O.ambient z = O.p ⟨z, hz⟩ :=
  dite_eq_left hz

theorem eqOn_of_extension (O : CloudManifold k K ε cw S T r P) (a : H → H)
    (ha : ∀ y (hy : y ∈ cloudDomain S r), a y = O.p ⟨y, hy⟩) :
    EqOn a O.ambient (cloudDomain S r : Set H) :=
  fun y hy => (ha y hy).trans (O.ambient_eq y hy).symm

theorem ambient_mem (O : CloudManifold k K ε cw S T r P) {z : H}
    (hz : z ∈ cloudDomain S r) : O.ambient z ∈ O.zeroSet := by
  rw [O.ambient_eq z hz]
  exact (O.p ⟨z, hz⟩).2

theorem ambient_contDiffAt (O : CloudManifold k K ε cw S T r P) {z : H}
    (hz : z ∈ cloudDomain S r) : ContDiffAt ℝ ∞ O.ambient z := by
  let _ := O.cs
  have heq : (fun y : cloudDomain S r => O.ambient y) =
      (fun y : cloudDomain S r => (O.p y : H)) := funext fun y => O.ambient_eq y y.2
  have hsm : ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ (fun y : cloudDomain S r => (O.p y : H)) :=
    O.embedding.contMDiff.comp O.p.contMDiff
  have h : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ (fun y : cloudDomain S r => O.ambient y)
      (⟨z, hz⟩ : cloudDomain S r) := by
    rw [heq]
    exact hsm _
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp h)

theorem ambient_fderiv (O : CloudManifold k K ε cw S T r P) {z : H}
    (hz : z ∈ cloudDomain S r) :
    fderiv ℝ O.ambient z =
      mfderiv 𝓘(ℝ, H) 𝓘(ℝ, H) (fun y : cloudDomain S r => (O.p y : H)) ⟨z, hz⟩ := by
  have heq : (fun y : cloudDomain S r => O.ambient y) =
      (fun y : cloudDomain S r => (O.p y : H)) := funext fun y => O.ambient_eq y y.2
  change fderiv ℝ O.ambient ((⟨z, hz⟩ : cloudDomain S r) : H) = _
  rw [← heq, DifferentialGeometry.mfderiv_restrict_open, mfderiv_eq_fderiv]
  rfl

theorem ambient_contDiffOn (O : CloudManifold k K ε cw S T r P) :
    ContDiffOn ℝ ∞ O.ambient (⋃ x ∈ S, ball x (r x)) := by
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  exact (O.ambient_contDiffAt (mem_cloudDomain_of_mem hx hyx)).contDiffWithinAt

theorem ambient_value_deriv (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S)
    {z : H} (hz : z ∈ ball x (r x)) :
    ‖O.ambient z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
      DifferentiableAt ℝ O.ambient z ∧ ‖fderiv ℝ O.ambient z - (P x).starProjection‖ ≤ ε := by
  have hzΩ := mem_cloudDomain_of_mem hx hz
  have hv := O.value_deriv ⟨x, hx⟩ z hz
  refine ⟨?_, (O.ambient_contDiffAt hzΩ).differentiableAt (by simp), ?_⟩
  · rw [O.ambient_eq z hzΩ]
    exact hv.1
  · rw [O.ambient_fderiv hzΩ]
    exact hv.2

theorem section_ambient_eq_zero (O : CloudManifold k K ε cw S T r P) {z : H}
    (hz : z ∈ cloudDomain S r) : cloudSpectralSection ε r P O.hI (O.ambient z) = 0 :=
  (O.ambient_mem hz).2

theorem radius_pos_I (O : CloudManifold k K ε cw S T r P) : ∀ i ∈ O.I, 0 < r i :=
  fun i hi => O.radius_pos i (O.I_subset hi)

theorem ball_subset_tube (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S) :
    ball x (8 * ε⁻¹ * r x) ⊆ cloudTube ε r O.I :=
  fun _ hy => O.tube (mem_iUnion₂.mpr ⟨x, hx, hy⟩)

theorem ambient_mem_ball (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S)
    {z : H} (hz : z ∈ ball x (r x)) : O.ambient z ∈ ball x (8 * ε⁻¹ * r x) := by
  have hrx := O.radius_pos x hx
  have hinv : 1 ≤ ε⁻¹ := one_le_inv₀ O.eps_pos |>.mpr (O.eps_le.trans (by norm_num))
  have hzx : ‖z - x‖ < r x := by rw [← dist_eq_norm]; exact hz
  have hproj : ‖(P x).starProjection (z - x)‖ ≤ ‖z - x‖ :=
    Submodule.norm_starProjection_apply_le (P x) (z - x)
  have htri : ‖O.ambient z - x‖ ≤ ‖O.ambient z - (x + (P x).starProjection (z - x))‖ +
      ‖(P x).starProjection (z - x)‖ := by
    have := norm_add_le (O.ambient z - (x + (P x).starProjection (z - x)))
      ((P x).starProjection (z - x))
    rwa [show O.ambient z - (x + (P x).starProjection (z - x)) +
      (P x).starProjection (z - x) = O.ambient z - x by abel] at this
  have hv := (O.ambient_value_deriv hx hz).1
  have hε1 : ε ≤ 1 := O.eps_le.trans (by norm_num)
  rw [mem_ball, dist_eq_norm]
  have h8 : 2 * r x ≤ 8 * ε⁻¹ * r x := by nlinarith
  nlinarith

theorem graph_unique_iff {O : CloudManifold k K ε cw S T r P} {x : S} {t : P x}
    (ht : t ∈ ball (0 : P x) (4 * ε⁻¹ * r x)) {n : (P x)ᗮ}
    (hn : n ∈ closedBall (0 : (P x)ᗮ) (r x)) :
    cloudSpectralSection ε r P O.hI ((x : H) + orthogonalCoordinateSum (P x) (t, n)) = 0 ↔
      n = O.g x t := by
  refine ⟨O.graph_unique x t ht n hn, fun h => ?_⟩
  rw [h]
  exact ((O.graph_mem x t ht).2).2

theorem exists_orthogonalGraph_representation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (O : CloudManifold k K ε cw S T r P) (u : H →L[ℝ] E) (x : S) {m : ℝ} (hm : ∀ v ∈ P x, m * ‖v‖ ≤ ‖u v‖)
    (hεm : ε / 3 < m) (hdim : Module.finrank ℝ (P x) = Module.finrank ℝ E) :
    ∃ (R₀ m' sl : ℝ) (L : Submodule ℝ H) (g : L → Lᗮ), (∀ v' ∈ L, m' * ‖v'‖ ≤ ‖u v'‖) ∧
      sl < m' ∧ Module.finrank ℝ L = Module.finrank ℝ E ∧ ContDiffOn ℝ ∞ g (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ g t‖ ≤ sl) ∧
      O.zeroSet ∩ ball (x : H) (3 * ε⁻¹ * r x) =
        {z | ∃ t ∈ ball (0 : L) R₀, z = (x : H) + orthogonalCoordinateSum L (t, g t)} ∩
          ball (x : H) (3 * ε⁻¹ * r x) := by
  have hr : 0 < r x := O.radius_pos x x.2
  refine ⟨4 * ε⁻¹ * r x, m, ε / 3, P x, O.g x, hm, hεm, hdim, O.graph_smooth x,
    fun t ht => norm_fderiv_le_of_iteratedFDeriv_one (O.g x) hr
      (O.graph_jets x t ht 1 (by omega)), O.graph_eq x⟩

theorem section_orth (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (hSQ : ∀ x ∈ S, x ∈ Q) (hPQ : ∀ x ∈ S, P x ≤ Q) :
    ∀ z ∈ cloudTube ε r O.I,
      Qᗮ.starProjection (cloudSpectralSection ε r P O.hI z) = Qᗮ.starProjection z := by
  intro z hz
  have h := Submodule.affine_marker_weighted_normal_spectral_section O.hI.toFinset
    (cloudTube ε r O.I) (cloudWeight ε r O.hI)
    (fun y hy => sum_cloudWeight_eq_one O.eps_pos O.hI O.radius_pos_I hy) P (fun i => i) Qᗮ 0
    (fun i hi _ => by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hSQ i (O.I_subset (O.hI.mem_toFinset.mp hi)))
    (fun i hi _ => by
      rw [Submodule.orthogonal_orthogonal]
      exact hPQ i (O.I_subset (O.hI.mem_toFinset.mp hi))) z hz
  rw [sub_zero] at h
  exact h

theorem zeroSet_subset_stageQ (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (hSQ : ∀ x ∈ S, x ∈ Q) (hPQ : ∀ x ∈ S, P x ≤ Q) : O.zeroSet ⊆ Q := by
  intro z hz
  have h := O.section_orth Q hSQ hPQ z hz.1
  rw [hz.2, map_zero] at h
  have h0 : z ∈ Qᗮᗮ := (Submodule.starProjection_apply_eq_zero_iff Qᗮ).mp h.symm
  rwa [Submodule.orthogonal_orthogonal] at h0

theorem projected_nearest_eq_native (O : CloudManifold k K ε cw S T r P) (Q : Submodule ℝ H)
    (hSQ : ∀ x ∈ S, x ∈ Q) (hPQ : ∀ x ∈ S, P x ≤ Q) (z : H) (hz : z ∈ cloudDomain S r) :
    Q.starProjection (O.ambient z) = O.p ⟨z, hz⟩ := by
  rw [Submodule.starProjection_eq_self_iff.mpr (O.zeroSet_subset_stageQ Q hSQ hPQ
    (O.ambient_mem hz)), O.ambient_eq z hz]

theorem locality (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S)
    (Kk : Submodule ℝ H) (c : H)
    (hcontrib : ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      Kk.starProjection i = c ∧ P i ≤ Kkᗮ) :
    (∀ z ∈ ball x (8 * ε⁻¹ * r x),
      Kk.starProjection (cloudSpectralSection ε r P O.hI z) = Kk.starProjection z - c) ∧
    (∀ w ∈ O.zeroSet ∩ ball x (8 * ε⁻¹ * r x), Kk.starProjection w = c) ∧
    (∀ z ∈ ball x (r x), Kk.starProjection (O.ambient z) = c) := by
  have hloc := large_cloud_affine_marker_locality O.I O.hI r P O.eps_pos
    (O.eps_le.trans (by norm_num)) O.radius_pos_I x (O.ball_subset_tube hx) Kk c hcontrib
  refine ⟨hloc.1, fun w hw => hloc.2.1 w hw.2 hw.1.2, fun z hz => ?_⟩
  exact hloc.2.2 z hz (O.ambient z) (O.section_ambient_eq_zero (mem_cloudDomain_of_mem hx hz))
    (O.ambient_value_deriv hx hz).1

theorem mean (O : CloudManifold k K ε cw S T r P) {x : H} (ℓ : H →L[ℝ] ℝ)
    (hplane : ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) :
    ∀ w ∈ O.zeroSet ∩ ball x (8 * ε⁻¹ * r x),
      ℓ w = ∑ i ∈ O.hI.toFinset, cloudWeight ε r O.hI i w * ℓ i := by
  intro w hw
  exact functional_eq_weightedMean_of_section_eq_zero O.hI.toFinset
    (fun i => cloudWeight ε r O.hI i w)
    (sum_cloudWeight_eq_one O.eps_pos O.hI O.radius_pos_I hw.1.1) P (fun i => i) ℓ
    (fun i hi hne => hplane i (O.hI.mem_toFinset.mp hi)
      ⟨w, ball_subset_closedBall (mem_ball_of_cloudWeight_ne_zero O.eps_pos O.hI
        (O.radius_pos_I i (O.hI.mem_toFinset.mp hi)) hne), hw.2⟩) w hw.1.2

theorem scalar_mean_value_estimate (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S) (ℓ : H →L[ℝ] ℝ)
    (hplane : ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) (R₀ β : ℝ)
    (hβ : ∀ i ∈ O.I, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      |ℓ i - R₀| ≤ β) :
    ∀ z ∈ ball x (r x),
      |ℓ (O.ambient z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ O.ambient z)‖ ≤ 2 * cw * β / r x := by
  intro z hz
  have hrx := O.radius_pos x hx
  have hvd := O.ambient_value_deriv hx hz
  have hDa : ‖fderiv ℝ O.ambient z‖ ≤ 2 := by
    have h1 := norm_add_le (fderiv ℝ O.ambient z - (P x).starProjection) (P x).starProjection
    rw [sub_add_cancel] at h1
    have h3 := (P x).starProjection_norm_le
    have h4 : ε ≤ 1 := O.eps_le.trans (by norm_num)
    linarith [hvd.2.2]
  have hIS : ((O.hI.toFinset : Finset H) : Set H) ⊆ O.I := fun i hi => O.hI.mem_toFinset.mp hi
  refine stage_mean_functional O.I r P O.hI.toFinset hIS (cloudWeight ε r O.hI)
    hrx (cloudWeight_nonneg ε r O.hI)
    (fun i hi y hne => mem_ball_of_cloudWeight_ne_zero O.eps_pos O.hI
      (O.radius_pos_I i (O.hI.mem_toFinset.mp hi)) hne)
    (fun y hy => sum_cloudWeight_eq_one O.eps_pos O.hI O.radius_pos_I (O.ball_subset_tube hx hy))
    (fun i _ y hy => ((cloudWeight_contDiffOn O.eps_pos O.hI O.radius_pos_I i).contDiffAt
      ((isOpen_cloudTube ε r O.I).mem_nhds (O.ball_subset_tube hx hy))).differentiableAt
        (by simp))
    (O.weight_bound x hx) O.ambient
    (fun z' hz' => ⟨O.ambient_mem_ball hx hz',
      O.section_ambient_eq_zero (mem_cloudDomain_of_mem hx hz')⟩)
    hz hvd.2.1 hDa ℓ hplane R₀ β hβ

theorem locality_of_cloud (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S)
    (Kk : Submodule ℝ H) (c : H)
    (hcontrib : ∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      Kk.starProjection i = c ∧ P i ≤ Kkᗮ) :
    (∀ z ∈ ball x (8 * ε⁻¹ * r x),
      Kk.starProjection (cloudSpectralSection ε r P O.hI z) = Kk.starProjection z - c) ∧
    (∀ w ∈ O.zeroSet ∩ ball x (8 * ε⁻¹ * r x), Kk.starProjection w = c) ∧
    (∀ z ∈ ball x (r x), Kk.starProjection (O.ambient z) = c) :=
  O.locality hx Kk c fun i hi => hcontrib i (O.I_subset hi)

theorem mean_of_cloud (O : CloudManifold k K ε cw S T r P) {x : H}
    (ℓ : H →L[ℝ] ℝ)
    (hplane : ∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) :
    ∀ w ∈ O.zeroSet ∩ ball x (8 * ε⁻¹ * r x),
      ℓ w = ∑ i ∈ O.hI.toFinset, cloudWeight ε r O.hI i w * ℓ i :=
  O.mean ℓ fun i hi => hplane i (O.I_subset hi)

theorem scalar_mean_value_estimate_of_cloud (O : CloudManifold k K ε cw S T r P) {x : H} (hx : x ∈ S)
    (ℓ : H →L[ℝ] ℝ)
    (hplane : ∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) (R₀ β : ℝ)
    (hβ : ∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩ ball x (8 * ε⁻¹ * r x)).Nonempty →
      |ℓ i - R₀| ≤ β) :
    ∀ z ∈ ball x (r x),
      |ℓ (O.ambient z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ O.ambient z)‖ ≤ 2 * cw * β / r x :=
  O.scalar_mean_value_estimate hx ℓ (fun i hi => hplane i (O.I_subset hi)) R₀ β (fun i hi => hβ i (O.I_subset hi))

theorem smoothing_properties (O : CloudManifold k K ε cw S T r P) :
    ((∀ x ∈ S,
      hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 ε⁻¹)
          (((fun y => (r x)⁻¹ • (y - x)) '' O.zeroSet) ∩ closedBall 0 ε⁻¹) ≤ ENNReal.ofReal ε ∧
        hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 ε⁻¹)
          (((fun y => (r x)⁻¹ • (y - x)) '' O.zeroSet) ∩ ball 0 ε⁻¹) ≤ ENNReal.ofReal ε) ∧
      O.zeroSet ⊆ ⋃ q ∈ T, ball q (ε * r q)) ∧
    (IsProperMap (Subtype.val :
        {z : (⋃ x ∈ S, ball x (r x) : Set H) | (z : H) ∈ O.zeroSet} → (⋃ x ∈ S, ball x (r x) : Set H)) ∧
      (let _ := O.cs
       ∀ x : S, ∀ z : O.zeroSet, (z : H) ∈ ball (x : H) (r x) →
        ‖actualZeroSetNormalProjector k O.zeroSet z - (P x)ᗮ.starProjection‖ ≤ ε)) ∧
    (let _ := O.cs
     _root_.Manifold.IsSubmersion 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) ∞ O.p ∧
      (∀ z : cloudDomain S r,
        IsMinOn (fun y => dist (z : H) y) O.zeroSet (O.p z : H) ∧
          (∀ y ∈ O.zeroSet, IsMinOn (fun w => dist (z : H) w) O.zeroSet y → y = (O.p z : H))) ∧
      (∀ z : cloudDomain S r, O.ambient z = O.p z) ∧
      ∀ x ∈ S, ∀ z ∈ ball x (r x),
        ‖O.ambient z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
        ∀ q, 1 ≤ q → q ≤ K →
          ‖iteratedFDeriv ℝ q (fun y => O.ambient y - (x + (P x).starProjection (y - x))) z‖ ≤
            ε * r x * (r x)⁻¹ ^ q) := by
  have hε := O.eps_pos
  have h716 : ENNReal.ofReal (7 * ε / 16) ≤ ENNReal.ofReal ε :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨⟨fun x hx => ⟨(O.hausdorff x hx).1.trans h716, (O.hausdorff x hx).2.trans h716⟩,
    O.near_cloud⟩, ⟨O.proper_over, O.normal_proj⟩, O.submersion, O.nearest,
    fun z => O.ambient_eq z z.2, fun x hx z hz => ⟨(O.ambient_value_deriv hx hz).1, ?_⟩⟩
  intro q _ hqK
  have hrx := O.radius_pos x hx
  have hj := O.ambient_jets ⟨x, hx⟩ z hz q hqK
  have hnn : 0 ≤ r x * (r x)⁻¹ ^ q := by positivity
  calc ‖iteratedFDeriv ℝ q (fun y => O.ambient y - (x + (P x).starProjection (y - x))) z‖
      ≤ ε / 3 * r x * (r x)⁻¹ ^ q := hj
    _ = ε / 3 * (r x * (r x)⁻¹ ^ q) := by ring
    _ ≤ ε * (r x * (r x)⁻¹ ^ q) := mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = ε * r x * (r x)⁻¹ ^ q := by ring

theorem graph_tangent (O : CloudManifold k K ε cw S T r P) (x : S) {t₀ : P x}
    (ht₀ : t₀ ∈ ball (0 : P x) (4 * ε⁻¹ * r x))
    (hw : (x : H) + orthogonalCoordinateSum (P x) (t₀, O.g x t₀) ∈ cloudDomain S r)
    (u : P x) :
    (u : H) + (fderiv ℝ (O.g x) t₀ u : H) ∈ LinearMap.range
      (fderiv ℝ O.ambient ((x : H) + orthogonalCoordinateSum (P x) (t₀, O.g x t₀))).toLinearMap := by
  let γ : P x → H := fun t => (x : H) + orthogonalCoordinateSum (P x) (t, O.g x t)
  have hgd : DifferentiableAt ℝ (O.g x) t₀ :=
    ((O.graph_smooth x).contDiffAt (isOpen_ball.mem_nhds ht₀)).differentiableAt (by simp)
  let Dγ : P x →L[ℝ] H := (orthogonalCoordinateSum (P x)).comp
    ((ContinuousLinearMap.id ℝ (P x)).prod (fderiv ℝ (O.g x) t₀))
  have hγd : HasFDerivAt γ Dγ t₀ :=
    (((orthogonalCoordinateSum (P x)).hasFDerivAt.comp t₀
      ((hasFDerivAt_id t₀).prodMk hgd.hasFDerivAt)).const_add (x : H))
  have hev : (fun t => O.ambient (γ t)) =ᶠ[𝓝 t₀] γ := by
    have h1 : ∀ᶠ t in 𝓝 t₀, γ t ∈ cloudDomain S r :=
      hγd.continuousAt.preimage_mem_nhds ((cloudDomain S r).isOpen.mem_nhds hw)
    have h2 : ∀ᶠ t in 𝓝 t₀, t ∈ ball (0 : P x) (4 * ε⁻¹ * r x) := isOpen_ball.mem_nhds ht₀
    filter_upwards [h1, h2] with t hΩt hbt
    have hZ : γ t ∈ O.zeroSet := (O.graph_mem x t hbt).2
    rw [O.ambient_eq (γ t) hΩt, O.retraction ⟨γ t, hZ⟩ hΩt]
  have hDa : DifferentiableAt ℝ O.ambient (γ t₀) := (O.ambient_contDiffAt hw).differentiableAt (by simp)
  have huniq := (hDa.hasFDerivAt.comp t₀ hγd).unique (hγd.congr_of_eventuallyEq hev)
  refine ⟨Dγ u, ?_⟩
  have h := congrArg (fun A : P x →L[ℝ] H => A u) huniq
  simp only [ContinuousLinearMap.comp_apply] at h
  change (fderiv ℝ O.ambient (γ t₀)) (Dγ u) = _
  rw [h]
  rfl

theorem graphMap_contDiffOn
    (O : CloudManifold k K ε cw S T r P)
    (x : S) :
    ContDiffOn ℝ ∞ (fun s : P x => (x : H) + orthogonalCoordinateSum (P x) (s, O.g x s))
      (ball 0 (4 * ε⁻¹ * r x)) :=
  contDiffOn_const.add ((orthogonalCoordinateSum (P x)).contDiff.comp_contDiffOn
    (contDiffOn_id.prodMk (O.graph_smooth x)))

theorem exists_localInverse
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (O : CloudManifold k K ε cw S T r P)
    (x : S) {z : H} (hz : z ∈ ball (x : H) (r x)) (κ : H →L[ℝ] F)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ (P x))
    (hsurj : ∀ v : F, ∃ u : H, κ (fderiv ℝ O.ambient z u) = v) :
    ∃ (V : Set H) (δ : ℝ) (ζ : F → H), IsOpen V ∧ O.ambient z ∈ V ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ ζ (ball (κ (O.ambient z)) δ) ∧
      (∀ b ∈ ball (κ (O.ambient z)) δ, ζ b ∈ O.zeroSet ∩ V ∧ κ (ζ b) = b) ∧
      (∀ w ∈ O.zeroSet ∩ V, κ w ∈ ball (κ (O.ambient z)) δ ∧ ζ (κ w) = w) := by
  have hε := O.eps_pos
  have hε1 := O.eps_le
  have hr := O.radius_pos x x.2
  have hinv : 10 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  set L : Submodule ℝ H := P x with hL
  let G : L → H := fun s => (x : H) + orthogonalCoordinateSum L (s, O.g x s)
  let τ : H → L := fun w => L.orthogonalProjectionOnto (w - x)
  have hτc : Continuous τ :=
    (L.orthogonalProjectionOnto : H →L[ℝ] L).continuous.comp (continuous_id.sub continuous_const)
  have hav := O.ambient_value_deriv x.2 hz
  have hgraph : ∀ w ∈ O.zeroSet ∩ ball (x : H) (3 * ε⁻¹ * r x),
      w = G (τ w) ∧ τ w ∈ ball (0 : L) (4 * ε⁻¹ * r x) := by
    intro w hw
    have hw' := hw
    rw [O.graph_eq x] at hw'
    obtain ⟨⟨t, ht, hwt⟩, -⟩ := hw'
    have hτ : τ w = t := by
      change L.orthogonalProjectionOnto (w - x) = t
      rw [hwt]
      exact orthogonalProjectionOnto_graph L x t (O.g x t)
    rw [hτ]
    exact ⟨hwt, ht⟩
  have hτG : ∀ t : L, τ (G t) = t := fun t => orthogonalProjectionOnto_graph L x t (O.g x t)
  have hzΩ := mem_cloudDomain_of_mem x.2 hz
  have haz : ‖O.ambient z - x‖ ≤ 2 * r x := by
    have h1 : ‖(P x).starProjection (z - x)‖ ≤ ‖z - x‖ :=
      Submodule.norm_starProjection_apply_le _ _
    have h2 : ‖z - x‖ < r x := by
      rw [← dist_eq_norm]
      exact hz
    have h3 : ‖O.ambient z - x‖ ≤ ‖O.ambient z - (x + (P x).starProjection (z - x))‖ +
        ‖(P x).starProjection (z - x)‖ := by
      have := norm_add_le (O.ambient z - (x + (P x).starProjection (z - x)))
        ((P x).starProjection (z - x))
      rwa [show O.ambient z - (x + (P x).starProjection (z - x)) + (P x).starProjection (z - x) =
        O.ambient z - x by abel] at this
    have h4 : ε * r x ≤ r x := by nlinarith
    linarith [hav.1]
  have h3r : 2 * r x < 3 * ε⁻¹ * r x := by nlinarith
  have hball : O.ambient z ∈ ball (x : H) (3 * ε⁻¹ * r x) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hcont : ContinuousAt O.ambient z := (O.ambient_contDiffAt hzΩ).continuousAt
  have hev : O.ambient =ᶠ[𝓝 z] fun y => G (τ (O.ambient y)) := by
    have h1 : ∀ᶠ y in 𝓝 z, y ∈ ball (x : H) (r x) := isOpen_ball.mem_nhds hz
    have h2 : ∀ᶠ y in 𝓝 z, O.ambient y ∈ ball (x : H) (3 * ε⁻¹ * r x) :=
      hcont.eventually (isOpen_ball.mem_nhds hball)
    filter_upwards [h1, h2] with y hy1 hy2
    exact (hgraph _ ⟨O.ambient_mem (mem_cloudDomain_of_mem x.2 hy1), hy2⟩).1
  have hgz := hgraph _ ⟨O.ambient_mem hzΩ, hball⟩
  set t₀ : L := τ (O.ambient z) with ht₀
  have ht₀U : t₀ ∈ ball (0 : L) (2 * ε⁻¹ * r x) := by
    rw [mem_ball_zero_iff]
    have h1 : ‖t₀‖ ≤ ‖O.ambient z - x‖ := by
      change ‖L.orthogonalProjectionOnto (O.ambient z - x)‖ ≤ _
      exact L.norm_orthogonalProjectionOnto_apply_le _
    have h2 : 2 * r x < 2 * ε⁻¹ * r x := by nlinarith
    linarith
  have hsub : ball (0 : L) (2 * ε⁻¹ * r x) ⊆ ball (0 : L) (4 * ε⁻¹ * r x) :=
    _root_.Metric.ball_subset_ball (by nlinarith)
  have hGs := O.graphMap_contDiffOn x
  have hgd : DifferentiableAt ℝ (O.g x) t₀ :=
    ((O.graph_smooth x).contDiffAt (isOpen_ball.mem_nhds hgz.2)).differentiableAt (by simp)
  have hG := hasFDerivAt_orthogonalGraph L (O.g x) (x : H) hgd
  have hτd : HasFDerivAt τ (L.orthogonalProjectionOnto : H →L[ℝ] L) (O.ambient z) := by
    have h := (L.orthogonalProjectionOnto : H →L[ℝ] L).hasFDerivAt (x := O.ambient z - x)
    exact h.comp (O.ambient z) ((hasFDerivAt_id _).sub_const (x : H))
  have had : HasFDerivAt O.ambient (fderiv ℝ O.ambient z) z := hav.2.1.hasFDerivAt
  have hcomp := hG.comp z (hτd.comp z had)
  have hfd : fderiv ℝ O.ambient z =
      (L.subtypeL + Lᗮ.subtypeL.comp (fderiv ℝ (O.g x) t₀)).comp
        ((L.orthogonalProjectionOnto : H →L[ℝ] L).comp (fderiv ℝ O.ambient z)) :=
    hev.fderiv_eq.trans hcomp.fderiv
  let Φ : L → F := fun s => κ (G s)
  have hΦs : ContDiffOn ℝ ∞ Φ (ball (0 : L) (2 * ε⁻¹ * r x)) :=
    κ.contDiff.comp_contDiffOn (hGs.mono hsub)
  have hΦd : fderiv ℝ Φ t₀ = κ.comp (L.subtypeL + Lᗮ.subtypeL.comp (fderiv ℝ (O.g x) t₀)) :=
    (κ.hasFDerivAt.comp t₀ hG).fderiv
  have hΦsurj : Surjective (fderiv ℝ Φ t₀) := by
    intro v
    obtain ⟨u, hu⟩ := hsurj v
    refine ⟨(L.orthogonalProjectionOnto : H →L[ℝ] L) (fderiv ℝ O.ambient z u), ?_⟩
    rw [hΦd, ← hu]
    conv_rhs => rw [hfd]
    rfl
  have hΦbij : Bijective (fderiv ℝ Φ t₀) := by
    have hfin : Module.finrank ℝ L = Module.finrank ℝ F := hdim.symm
    refine ⟨?_, hΦsurj⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := (fderiv ℝ Φ t₀ : L →ₗ[ℝ] F))).mpr hΦsurj
  obtain ⟨VL, δ, ψ, hVL, ht₀V, hVLU, hδ, hψs, hψb, hψl⟩ :=
    exists_smooth_localInverse_of_bijective_fderiv isOpen_ball hΦs ht₀U hΦbij
  have hκaz : κ (O.ambient z) = Φ t₀ := by
    change κ (O.ambient z) = κ (G (τ (O.ambient z)))
    rw [← hgz.1]
  let V : Set H := ball (x : H) (3 * ε⁻¹ * r x) ∩ τ ⁻¹' VL ∩ κ ⁻¹' ball (Φ t₀) δ
  have hV : IsOpen V :=
    (isOpen_ball.inter (hVL.preimage hτc)).inter (isOpen_ball.preimage κ.continuous)
  have hGball : ∀ t ∈ ball (0 : L) (2 * ε⁻¹ * r x), G t ∈ ball (x : H) (3 * ε⁻¹ * r x) ∧
      G t ∈ O.zeroSet := by
    intro t ht
    have ht4 := hsub ht
    obtain ⟨hgn, hmem⟩ := O.graph_mem x t ht4
    refine ⟨?_, hmem⟩
    rw [mem_ball, dist_eq_norm]
    have heq : G t - x = (t : H) + ((O.g x t : Lᗮ) : H) := by
      change (x : H) + orthogonalCoordinateSum L (t, O.g x t) - x = _
      rw [add_sub_cancel_left]
      rfl
    rw [heq]
    have h1 := norm_add_le (t : H) ((O.g x t : Lᗮ) : H)
    have h2 : ‖(t : H)‖ < 2 * ε⁻¹ * r x := by
      rw [mem_ball_zero_iff] at ht
      exact ht
    have h3 : ‖((O.g x t : Lᗮ) : H)‖ ≤ r x / 4 := hgn
    have h4 : r x / 4 ≤ ε⁻¹ * r x := by nlinarith
    change ‖(t : H)‖ + ‖((O.g x t : Lᗮ) : H)‖ ≥ ‖(t : H) + ((O.g x t : Lᗮ) : H)‖ at h1
    linarith
  refine ⟨V, δ, fun b => G (ψ b), hV, ⟨⟨hball, ht₀V⟩, by
      change κ (O.ambient z) ∈ ball (Φ t₀) δ
      rw [hκaz]
      exact mem_ball_self hδ⟩, hδ, ?_, ?_, ?_⟩
  · rw [hκaz]
    exact (hGs.mono hsub).comp hψs fun b hb => hVLU (hψb b hb).1
  · intro b hb
    rw [hκaz] at hb
    obtain ⟨hbV, hbΦ⟩ := hψb b hb
    obtain ⟨hGb, hGZ⟩ := hGball _ (hVLU hbV)
    refine ⟨⟨hGZ, ⟨hGb, ?_⟩, ?_⟩, hbΦ⟩
    · change τ (G (ψ b)) ∈ VL
      rw [hτG]
      exact hbV
    · change Φ (ψ b) ∈ ball (Φ t₀) δ
      rw [hbΦ]
      exact hb
  · rintro w ⟨hwZ, ⟨hwb, hwV⟩, hwκ⟩
    have hgw := hgraph w ⟨hwZ, hwb⟩
    have hκw : κ w = Φ (τ w) := by
      change κ w = κ (G (τ w))
      rw [← hgw.1]
    refine ⟨by rw [hκaz]; exact hwκ, ?_⟩
    change G (ψ (κ w)) = w
    rw [hκw, hψl (τ w) hwV (by rw [← hκw]; exact hwκ), ← hgw.1]


end CloudManifold

end Output

theorem mean_modulus (k : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → (∃ m : ℕ, Ξ Γ = (1 / 2 : ℝ) ^ (m + 4)) ∧
        ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * (Ξ Γ)⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ Ξ Γ * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ Ξ Γ ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x := by
  refine ParameterSelection.exists_modulus_of_thresholds
    (P := fun ε Γ => ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x)
    (fun m => ?_)
  have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 4) := by positivity
  have hε1 : (1 / 2 : ℝ) ^ (m + 4) ≤ 1 / 10 := by
    calc (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 10 := by norm_num
  set ε : ℝ := (1 / 2 : ℝ) ^ (m + 4) with hεdef
  have hinv : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr (by linarith)
  obtain ⟨F, -, C, -, δ₀, hδ₀, -, hrest⟩ :=
    exists_uniform_large_cloud_nearest_blueprint_budget.{0} k 0 (5 / 3) ε (by norm_num) hε hε1
  obtain ⟨cw, hcw, hwb⟩ := exists_selection_weight_deriv_bound.{0} k ε⁻¹ (5 / 3) hinv
    (by norm_num)
  set A : ℝ := (80 * (5 / 3 : ℝ) + 31) * ε⁻¹ + 2 with hA
  have hApos : 0 < A := by positivity
  refine ⟨min δ₀ (1 / (2 * A)), lt_min hδ₀ (by positivity), fun Γ hΓ hΓd => ⟨cw, hcw, ?_⟩⟩
  intro H _ _ _ S T hST htb r P hdim rmin R hrmin hlo hhi hmcb hcloud
  have hΓA : Γ * A < 1 := by
    have hs : Γ ≤ 1 / (2 * A) := hΓd.trans (min_le_right _ _)
    have hm : Γ * (2 * A) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs
    nlinarith
  have hr : ∀ x ∈ S, 0 < r x := fun x hx => hrmin.trans_le (hlo x hx)
  have happ := hrest H S T hST htb r P hdim rmin R Γ hrmin hlo hhi hΓ
    (hΓd.trans (min_le_left _ _)) hmcb hcloud
  obtain ⟨I, hI, hIS, hdisj, -, htube, hrest'⟩ := happ
  obtain ⟨⟨-, cs, hcs⟩, -⟩ := hrest'
  obtain ⟨-, hemb, p, -, -, hval, -⟩ := hcs
  obtain ⟨a, hext, hcd, hfd⟩ := _root_.Manifold.exists_contDiffAt_extension_of_smoothEmbedding hemb _ p
  have hΩ : ∀ x ∈ S, ∀ z ∈ ball x (r x), z ∈ ⋃ x : ↥S, ball (x : H) (r x) :=
    fun x hx z hz => mem_iUnion.mpr ⟨⟨x, hx⟩, hz⟩
  have hwb' := hwb H S T hST r P hdim hr Γ hΓ hΓA
    (fun x hx y hy hd => hmcb x (hST hx) y (hST hy) hd) hcloud I hI hIS hdisj htube
  have hval' : ∀ x ∈ S, ∀ z ∈ ball x (r x),
      ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
      DifferentiableAt ℝ a z ∧ ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε := by
    intro x hx z hz
    have hzΩ := hΩ x hx z hz
    have hvx := hval ⟨x, hx⟩ ⟨z, hz⟩
    have haz := hext z hzΩ
    exact ⟨haz ▸ hvx.1, (hcd z hzΩ).differentiableAt (by simp), (hfd z hzΩ) ▸ hvx.2⟩
  have hmean := nearest_mean_of_zero_set S r P I hI hIS hr hε (by linarith) htube _ rfl
    hwb' a hval' (fun x hx z hz => (hext z (hΩ x hx z hz)) ▸ (p ⟨z, hΩ x hx z hz⟩).2.2)
  refine ⟨a, ?_, fun x hx z hz => ⟨(hval' x hx z hz).1, (hval' x hx z hz).2.1,
    (hval' x hx z hz).2.2, hmean x hx z hz⟩⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  exact (hcd y (hΩ x hx y hyx)).contDiffWithinAt

theorem exists_cloud_projection_modulus (k : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → (∃ m : ℕ, Ξ Γ = (1 / 2 : ℝ) ^ (m + 4)) ∧
        Γ * ((80 * (5 / 3) + 31) * (Ξ Γ)⁻¹ + 2) < 1 ∧
        ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * (Ξ Γ)⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ Ξ Γ * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ Ξ Γ ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * (Ξ Γ)⁻¹ * r i) ∩
                    ball x (8 * (Ξ Γ)⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x := by
  refine ParameterSelection.exists_modulus_of_thresholds
    (P := fun ε Γ => Γ * ((80 * (5 / 3) + 31) * ε⁻¹ + 2) < 1 ∧ ∃ cw : ℝ, 0 ≤ cw ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
          (S T : Set H), S ⊆ T → TotallyBounded S →
          ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
          (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
          ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
          (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
            r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
          (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
            ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
              ENNReal.ofReal (Γ * r x)) →
          ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
            ∀ x ∈ S, ∀ z ∈ ball x (r x),
              ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
              DifferentiableAt ℝ a z ∧
              ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε ∧
              (∀ (Kk : Submodule ℝ H) (c : H),
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                Kk.starProjection (a z) = c) ∧
              ∀ ℓ : H →L[ℝ] ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty →
                  P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                ∀ R₀ β : ℝ,
                (∀ i ∈ S, (closedBall i (80 * ε⁻¹ * r i) ∩
                    ball x (8 * ε⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x)
    (fun m => ?_)
  have hε : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 4) := by positivity
  have hε1 : (1 / 2 : ℝ) ^ (m + 4) ≤ 1 / 10 := by
    calc (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ ≤ 1 / 10 := by norm_num
  set ε : ℝ := (1 / 2 : ℝ) ^ (m + 4) with hεdef
  have hinv : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr (by linarith)
  obtain ⟨F, -, C, -, δ₀, hδ₀, -, hrest⟩ :=
    exists_uniform_large_cloud_nearest_blueprint_budget.{0} k 0 (5 / 3) ε (by norm_num) hε hε1
  obtain ⟨cw, hcw, hwb⟩ := exists_selection_weight_deriv_bound.{0} k ε⁻¹ (5 / 3) hinv
    (by norm_num)
  set A : ℝ := (80 * (5 / 3 : ℝ) + 31) * ε⁻¹ + 2 with hA
  have hApos : 0 < A := by positivity
  refine ⟨min δ₀ (1 / (2 * A)), lt_min hδ₀ (by positivity), fun Γ hΓ hΓd => ?_⟩
  have hΓA : Γ * A < 1 := by
    have hs : Γ ≤ 1 / (2 * A) := hΓd.trans (min_le_right _ _)
    have hm : Γ * (2 * A) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs
    nlinarith
  refine ⟨hΓA, cw, hcw, ?_⟩
  intro H _ _ _ S T hST htb r P hdim rmin R hrmin hlo hhi hmcb hcloud
  have hr : ∀ x ∈ S, 0 < r x := fun x hx => hrmin.trans_le (hlo x hx)
  have happ := hrest H S T hST htb r P hdim rmin R Γ hrmin hlo hhi hΓ
    (hΓd.trans (min_le_left _ _)) hmcb hcloud
  obtain ⟨I, hI, hIS, hdisj, -, htube, hrest'⟩ := happ
  obtain ⟨⟨-, cs, hcs⟩, -⟩ := hrest'
  obtain ⟨-, hemb, p, -, -, hval, -⟩ := hcs
  obtain ⟨a, hext, hcd, hfd⟩ := _root_.Manifold.exists_contDiffAt_extension_of_smoothEmbedding hemb _ p
  have hΩ : ∀ x ∈ S, ∀ z ∈ ball x (r x), z ∈ ⋃ x : ↥S, ball (x : H) (r x) :=
    fun x hx z hz => mem_iUnion.mpr ⟨⟨x, hx⟩, hz⟩
  have hwb' := hwb H S T hST r P hdim hr Γ hΓ hΓA
    (fun x hx y hy hd => hmcb x (hST hx) y (hST hy) hd) hcloud I hI hIS hdisj htube
  have hval' : ∀ x ∈ S, ∀ z ∈ ball x (r x),
      ‖a z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
      DifferentiableAt ℝ a z ∧ ‖fderiv ℝ a z - (P x).starProjection‖ ≤ ε := by
    intro x hx z hz
    have hzΩ := hΩ x hx z hz
    have hvx := hval ⟨x, hx⟩ ⟨z, hz⟩
    have haz := hext z hzΩ
    exact ⟨haz ▸ hvx.1, (hcd z hzΩ).differentiableAt (by simp), (hfd z hzΩ) ▸ hvx.2⟩
  have hmean := nearest_mean_of_zero_set S r P I hI hIS hr hε (by linarith) htube _ rfl
    hwb' a hval' (fun x hx z hz => (hext z (hΩ x hx z hz)) ▸ (p ⟨z, hΩ x hx z hz⟩).2.2)
  refine ⟨a, ?_, fun x hx z hz => ⟨(hval' x hx z hz).1, (hval' x hx z hz).2.1,
    (hval' x hx z hz).2.2, hmean x hx z hz⟩⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
  exact (hcd y (hΩ x hx y hyx)).contDiffWithinAt

theorem exists_cloudManifold (k K : ℕ) (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε)
    (hεsmall : ε ≤ 1 / 10) :
    ∃ cw : ℝ, 0 ≤ cw ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        (S T : Set H), S ⊆ T → TotallyBounded S →
        ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
        (∀ x ∈ S, Module.finrank ℝ (P x) = k) →
        ∀ rmin R δ : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        0 < δ → δ ≤ δ₀ →
        (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (r y) (r x) →
          r x / B ≤ r y ∧ r y ≤ B * r x) →
        (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / δ))
          ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / δ)) ≤
            ENNReal.ofReal (δ * r x)) →
        Nonempty (CloudManifold k K ε cw S T r P) := by
  obtain ⟨F, -, C, -, δK, hδK, -, hker⟩ :=
    exists_uniform_large_cloud_nearest_blueprint_budget.{u} k K B ε hB hε hεsmall
  have hinv : 1 ≤ ε⁻¹ := one_le_inv₀ hε |>.mpr (by linarith)
  obtain ⟨cw, hcw, hwb⟩ := exists_selection_weight_deriv_bound.{u} k ε⁻¹ B hinv hB
  have hApos : 0 < (80 * B + 31) * ε⁻¹ + 2 := by positivity
  refine ⟨cw, hcw, min δK (1 / (2 * ((80 * B + 31) * ε⁻¹ + 2))),
    lt_min hδK (by positivity), ?_⟩
  intro H _ _ _ S T hST htb r P hdim rmin R δ hrmin hlo hhi hδ hδ₀ hmcb hcloud
  have hδA : δ * ((80 * B + 31) * ε⁻¹ + 2) < 1 := by
    have hs : δ ≤ 1 / (2 * ((80 * B + 31) * ε⁻¹ + 2)) := hδ₀.trans (min_le_right _ _)
    have hm : δ * (2 * ((80 * B + 31) * ε⁻¹ + 2)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hs
    nlinarith
  have hr : ∀ x ∈ S, 0 < r x := fun x hx => hrmin.trans_le (hlo x hx)
  obtain ⟨I, hI, hIS, hdisj, hcov, htube, hrest⟩ :=
    hker H S T hST htb r P hdim rmin R δ hrmin hlo hhi hδ (hδ₀.trans (min_le_left _ _)) hmcb hcloud
  have hwb' := hwb H S T hST r P hdim hr δ hδ hδA
    (fun x hx y hy hd => hmcb x (hST hx) y (hST hy) hd) hcloud I hI hIS hdisj htube
  obtain ⟨⟨hprop, cs, hcs⟩, hpo, hnc, hhaus, g, hg⟩ := hrest
  obtain ⟨hman, hemb, p, hsub, hnearest, hval, -, hjets, hretr, hnorm⟩ := hcs
  exact ⟨{
    eps_pos := hε
    eps_le := hεsmall
    radius_pos := hr
    I := I
    hI := hI
    I_subset := hIS
    disjoint := hdisj
    cover := hcov
    tube := htube
    weight_bound := hwb'
    proper := hprop
    cs := cs
    isManifold := hman
    embedding := hemb
    p := p
    submersion := hsub
    nearest := hnearest
    value_deriv := fun x z hz => hval x ⟨z, hz⟩
    ambient_jets := hjets
    retraction := hretr
    normal_proj := hnorm
    proper_over := hpo
    near_cloud := hnc
    hausdorff := hhaus
    g := g
    graph_smooth := fun x => (hg x).1
    graph_mem := fun x => (hg x).2.1
    graph_unique := fun x t ht n hn => ((hg x).2.2.1 t ht n hn).mp
    graph_eq := fun x => (hg x).2.2.2.2.1
    graph_jets := fun x => (hg x).2.2.2.2.2 }⟩

namespace CloudManifold

open scoped ENNReal

private theorem stage_cloud_budget_interior {bb δc : ℝ} (hbb : 1 ≤ bb) (hδ : 0 < δc)
    (hds : δc ≤ min (1 / (8 * (5 / 3)))
      (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1))))) :
    δc * ((80 * (5 / 3) + 31) * bb + 2) < 1 := by
  have h1 : δc ≤ 1 / (4 * (128 * bb * (5 / 3) + 3)) :=
    hds.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hpos : 0 < 4 * (128 * bb * (5 / 3) + 3) := by linarith
  have h2 : δc * (4 * (128 * bb * (5 / 3) + 3)) ≤ 1 := (le_div_iff₀ hpos).mp h1
  have h3 : (80 * (5 / 3) + 31) * bb + 2 < 4 * (128 * bb * (5 / 3) + 3) := by linarith
  exact (mul_lt_mul_of_pos_left h3 hδ).trans_le h2

theorem stage_cloud_budget_kernel (k : ℕ) (bb : ℝ) :
    ∃ cw : ℝ, 0 ≤ cw ∧ (1 ≤ bb →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
        (S St : Set H), S ⊆ St → TotallyBounded S → ∀ (r : H → ℝ) (rmin R : ℝ), 0 < rmin →
        (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
        ∀ plane : H → Submodule ℝ H, (∀ x ∈ S, Module.finrank ℝ (plane x) = k) →
        (∀ x ∈ S, ∀ y ∈ S, dist y x ≤ 128 * bb * max (r y) (r x) →
          r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
        ∀ δc : ℝ, 0 < δc → δc ≤ min (1 / (8 * (5 / 3)))
          (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))) →
        (∀ x ∈ S, hausdorffEDist (St ∩ ball x (r x / δc))
          ((AffineSubspace.mk' x (plane x) : Set H) ∩ ball x (r x / δc)) ≤
            ENNReal.ofReal (δc * r x)) →
        (∃ T : Set H, T ⊆ S ∧ T.Finite ∧ T.PairwiseDisjoint (fun i => ball i (r i)) ∧
          (∀ x ∈ S, ∃ i ∈ T, dist x i < 3 * r i ∧ r x ≤ 2 * r i) ∧
          (⋃ x ∈ S, ball x (8 * bb * r x)) ⊆ ⋃ i ∈ T, ball i (20 * bb * r i) ∧
          (⋃ i ∈ T, ball i (20 * bb * r i)) ⊆ ⋃ i ∈ T, ball i (30 * bb * r i)) ∧
        ∀ (I : Set H) (hI : I.Finite), I ⊆ S → I.PairwiseDisjoint (fun i => ball i (r i)) →
          (∀ x ∈ S,
            ((I ∩ {i | (closedBall i (80 * bb * r i) ∩ ball x (30 * bb * r x)).Nonempty}).ncard :
                ℝ) ≤ (⌈(1 + 2 * (5 / 3) * 165 * bb) ^ k⌉₊ : ℝ) ∧
            ∀ i ∈ I, (closedBall i (80 * bb * r i) ∩ ball x (30 * bb * r x)).Nonempty →
              r x / (5 / 3) ≤ r i ∧ r i ≤ (5 / 3) * r x ∧ dist i x < 165 * bb * r x) ∧
          ((⋃ x ∈ S, ball x (8 * bb * r x)) ⊆ ⋃ i ∈ I, ball i (20 * bb * r i) →
            ∀ x ∈ S, ∀ y ∈ ball x (8 * bb * r x),
              (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' => ballCutoff i (40 * bb * r i)
                  (2 * (40 * bb * r i)) y' / (∑ a ∈ hI.toFinset,
                    ballCutoff a (40 * bb * r a) (2 * (40 * bb * r a)) y')) y‖) ≤ cw / r x)) := by
  classical
  by_cases hbb : 1 ≤ bb
  swap
  · exact ⟨0, le_rfl, fun h => (hbb h).elim⟩
  obtain ⟨cw, hcw, hW⟩ :=
    exists_selection_weight_deriv_bound.{0} k bb (5 / 3) hbb (by norm_num)
  refine ⟨cw, hcw, fun _ => ?_⟩
  intro H _ _ _ S St hSSt hS r rmin R hrmin hlower hupper plane hdim hscale δc hδ hds hcloud
  have hr : ∀ x ∈ S, 0 < r x := fun x hx => hrmin.trans_le (hlower x hx)
  have hint := stage_cloud_budget_interior hbb hδ hds
  obtain ⟨T, hTS, hfin, hdisj, hcover, htube8, -⟩ :=
    exists_large_cloud_cover_of_hausdorffEDist_le
      (S := S) (T := St) hSSt hS r (fun x : S => plane x) k
      (fun x => hdim x x.2) rmin R bb (5 / 3) δc hrmin hlower hupper hbb (by norm_num) hδ hint
      hscale (fun x => hcloud x x.2)
  have hcover' : ∀ x ∈ S, ∃ i ∈ T, dist x i < 3 * r i ∧ r x ≤ 2 * r i := by
    intro x hx
    obtain ⟨i, hi, h1, h2⟩ := hcover x hx
    exact ⟨i, hi, h2, h1⟩
  have htube20 : (⋃ i ∈ T, ball i (20 * bb * r i)) ⊆ ⋃ i ∈ T, ball i (30 * bb * r i) := by
    refine iUnion₂_mono ?_
    intro i hi
    exact Metric.ball_subset_ball (by
      have hri : 0 ≤ r i := (hr i (hTS hi)).le
      nlinarith)
  refine ⟨⟨T, hTS, hfin, hdisj, hcover', htube8, htube20⟩, fun I hI hIS hdisjI => ⟨fun x hx => ?_, fun htube x hx y hy => ?_⟩⟩
  · have hgeo := large_cloud_selected_center_geometry S St hSSt r (fun x : S => plane x) k
      (fun x => hdim x x.2) I hIS hI hdisjI hr bb (5 / 3) δc hbb (by norm_num) hδ hint hscale
      (fun x => hcloud x x.2) ⟨x, hx⟩
    have hrx := hr x hx
    refine ⟨hgeo.1.trans ?_, fun i hi hmeet => ?_⟩
    · have hbase : (1 + 2 * (5 / 3) * (80 * (5 / 3) + 31) * bb : ℝ) ≤
          1 + 2 * (5 / 3) * 165 * bb := by linarith
      have h0 : (0 : ℝ) ≤ 1 + 2 * (5 / 3) * (80 * (5 / 3) + 31) * bb := by linarith
      exact (pow_le_pow_left₀ h0 hbase k).trans (Nat.le_ceil _)
    · obtain ⟨h1, h2, h3, -⟩ := hgeo.2 i ⟨hi, hmeet⟩
      refine ⟨h1, h2, h3.trans_le ?_⟩
      have h0 : 0 ≤ bb * r x := by positivity
      nlinarith
  · exact hW H S St hSSt r plane hdim hr δc hδ hint hscale hcloud I hI hIS hdisjI htube x hx y hy

end CloudManifold

end DifferentialGeometry.MetricGeometry

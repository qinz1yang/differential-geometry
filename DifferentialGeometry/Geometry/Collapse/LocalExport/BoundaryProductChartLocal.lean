module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryProductChartCircle
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleConsequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Topology Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

section Base

theorem exists_radius_base_chart {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (σ₀ : EuclideanSpace ℝ (Fin k) → H) (O' : Set H) (hO' : IsOpen O')
    {Dset : Set (EuclideanSpace ℝ (Fin k))} (hD : IsOpen Dset)
    (ha : ContDiffOn ℝ ∞ σ₀ Dset)
    {b₀ : EuclideanSpace ℝ (Fin k)} (hb₀ : b₀ ∈ Dset)
    (hO : σ₀ b₀ ∈ O') :
    ∃ ε : ℝ, 0 < ε ∧ ball b₀ ε ⊆ Dset ∧
      ∀ b ∈ ball b₀ ε, σ₀ b ∈ O' := by
  have hcont : ContinuousAt σ₀ b₀ := ha.continuousOn.continuousAt (hD.mem_nhds hb₀)
  have hpre : σ₀ ⁻¹' O' ∈ nhds b₀ := hcont.preimage_mem_nhds (hO'.mem_nhds hO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre
    (hD.mem_nhds hb₀))
  exact ⟨ε, hε, fun b hb' => (hball hb').2, fun b hb' => (hball hb').1⟩

theorem baseChart_of_localRecord {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (κ : H →L[ℝ] EuclideanSpace ℝ (Fin k)) (σ₀ : EuclideanSpace ℝ (Fin k) → H)
    (Wb Mk O' : Set H) {Dset : Set (EuclideanSpace ℝ (Fin k))}
    (ha : ContDiffOn ℝ ∞ σ₀ Dset)
    (hb : ∀ b ∈ Dset, σ₀ b ∈ Wb ∩ Mk ∧ κ (σ₀ b) = b)
    (hc : ∀ y ∈ Wb ∩ Mk,
      κ y ∈ Dset ∧ σ₀ (κ y) = y)
    {y : H} (hy : y ∈ Wb ∩ O' ∩ Mk) {ε : ℝ} (hε : 0 < ε)
    (hsub : ball (κ y) ε ⊆ Dset)
    (hO : ∀ b ∈ ball (κ y) ε, σ₀ b ∈ O') :
    σ₀ (OpenPartialHomeomorph.univBall (κ y) ε 0) = y ∧
      ContDiff ℝ ∞ (σ₀ ∘ OpenPartialHomeomorph.univBall (κ y) ε) ∧
      IsEmbedding (σ₀ ∘ OpenPartialHomeomorph.univBall (κ y) ε) ∧
      (∀ x, Injective (fderiv ℝ (σ₀ ∘ OpenPartialHomeomorph.univBall (κ y) ε) x)) ∧
      (∀ x, κ (σ₀ (OpenPartialHomeomorph.univBall (κ y) ε x)) =
        OpenPartialHomeomorph.univBall (κ y) ε x) ∧
      range (σ₀ ∘ OpenPartialHomeomorph.univBall (κ y) ε) =
        (Wb ∩ O') ∩ (Mk ∩ κ ⁻¹' ball (κ y) ε) := by
  obtain ⟨⟨hyW, hyO⟩, hyM⟩ := hy
  obtain ⟨hκy, hσy⟩ := hc y ⟨hyW, hyM⟩
  obtain ⟨hesm, hemb, hrange, he0, hde⟩ := univBall_data (κ y) hε
  set e := OpenPartialHomeomorph.univBall (κ y) ε with he
  have heb : ∀ x, e x ∈ ball (κ y) ε := fun x => hrange ▸ mem_range_self x
  have hκσ : ∀ x, κ (σ₀ (e x)) = e x := fun x => (hb _ (hsub (heb x))).2
  have hσsm : ContDiff ℝ ∞ (σ₀ ∘ e) :=
    contDiffOn_univ.mp (ha.comp (hesm.contDiffOn (s := univ)) (fun x _ => hsub (heb x)))
  refine ⟨by rw [he0, hσy], hσsm, ?_, ?_, fun x => hκσ x, ?_⟩
  · refine IsEmbedding.of_comp hσsm.continuous κ.continuous ?_
    have : (⇑κ ∘ σ₀ ∘ ⇑e) = ⇑e := funext hκσ
    rw [this]
    exact hemb
  · intro x u v huv
    have hdσ : DifferentiableAt ℝ (σ₀ ∘ e) x := (hσsm.differentiable (by simp)) x
    have hcomp : HasFDerivAt (κ ∘ (σ₀ ∘ e)) (κ.comp (fderiv ℝ (σ₀ ∘ e) x)) x :=
      κ.hasFDerivAt.comp x hdσ.hasFDerivAt
    have hκe : (κ ∘ (σ₀ ∘ e)) = e := funext hκσ
    rw [hκe] at hcomp
    have h1 : fderiv ℝ e x = κ.comp (fderiv ℝ (σ₀ ∘ e) x) := hcomp.fderiv
    apply hde x
    rw [h1]
    exact congrArg κ huv
  · ext w
    constructor
    · rintro ⟨x, rfl⟩
      have hx := heb x
      have hmem := hb _ (hsub hx)
      refine ⟨⟨hmem.1.1, hO _ hx⟩, hmem.1.2, ?_⟩
      change κ (σ₀ (e x)) ∈ ball (κ y) ε
      rw [hκσ]
      exact hx
    · rintro ⟨⟨hwW, hwO⟩, hwM, hwκ⟩
      obtain ⟨-, hw⟩ := hc w ⟨hwW, hwM⟩
      have hκw : κ w ∈ range e := by rw [hrange]; exact hwκ
      obtain ⟨x, hx⟩ := hκw
      refine ⟨x, ?_⟩
      change σ₀ (e x) = w
      rw [hx, hw]

end Base

section Record

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HN : Type} [TopologicalSpace HN] {I : ModelWithCorners ℝ E HN} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I ∞ N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

end Record

end DifferentialGeometry.Geometry.Collapse

module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimCornerScale
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalLinearization
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.ImmersionOpen
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimRimParam
public import DifferentialGeometry.Topology.Compactness.TubeLemma
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

section Param

variable {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]

theorem rimParamReparam_props {P B : Y → ℝ} (hP : ContMDiff I 𝓘(ℝ, ℝ) ∞ P)
    {U : TopologicalSpace.Opens Y} (Fl : ℝ → U ≃ₘ⟮I, I⟯ U)
    (hFl : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × U => Fl q.1 q.2)) {a₀ b₀ r' : ℝ}
    (hFlP : ∀ z : U, P z = 0 → -r' ≤ B z → ∀ t ∈ Ioo a₀ b₀, P (Fl t z) = t)
    (hFlB : ∀ (z : U) (t : ℝ), |B z| < r' → B (Fl t z) = B z)
    (C : EuclideanSpace ℝ (Fin 2) → Y) {δ : ℝ} (hδ1 : δ < 1) (hδr : δ ≤ r')
    (hC : ContMDiffOn (𝓡 2) I ∞ C {z | |‖z‖ - 1| < δ}) (hCinj : InjOn C {z | |‖z‖ - 1| < δ})
    (hCimm : ∀ z, |‖z‖ - 1| < δ → Injective (mfderiv (𝓡 2) I C z))
    (hCP : ∀ z, |‖z‖ - 1| < δ → P (C z) = 0 ∧ B (C z) = 1 - ‖z‖)
    (hCU : ∀ z, |‖z‖ - 1| < δ → C z ∈ U) {lam : ℝ} (hlam : 0 < lam) (hlamδ : 3 * lam < δ)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτd : ∀ y ∈ Icc (-3 : ℝ) 3, 0 < deriv τ y) (b : Bool)
    (hτw : ∀ y ∈ Icc (-3 : ℝ) 3, endCoord b (τ y) ∈ Ioo a₀ b₀) :
    ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) I ∞
        (rimParam Fl C 1 ∘ rimReparam lam τ b) {p | p.2 ∈ rimBox 3} ∧
      InjOn (rimParam Fl C 1 ∘ rimReparam lam τ b) {p | p.2 ∈ rimBox 3} ∧
      (∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 → Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) I
        (rimParam Fl C 1 ∘ rimReparam lam τ b) p)) ∧
      ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
        P ((rimParam Fl C 1 ∘ rimReparam lam τ b) p) = endCoord b (τ p.2.2) ∧
          B ((rimParam Fl C 1 ∘ rimReparam lam τ b) p) = -(lam * p.2.1) := by
  have hCP' : ∀ z, |‖z‖ - 1| < δ → P (C z) = 0 ∧ B (C z) = 1 * (1 - ‖z‖) := fun z hz =>
    ⟨(hCP z hz).1, by rw [one_mul]; exact (hCP z hz).2⟩
  obtain ⟨hsm, hinj, himm, hval⟩ :=
    rimParam_props hP Fl hFl hFlP hFlB C one_pos hδ1 (by rw [one_mul]; exact hδr) hC hCinj
      hCimm hCP' hCU
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hmaps : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 3 →
      |(rimReparam lam τ b p).2.1| < 1 * δ ∧ (rimReparam lam τ b p).2.2 ∈ Ioo a₀ b₀ := by
    intro p hp
    refine ⟨?_, hτw _ ⟨(abs_lt.mp hp.2).1.le, (abs_lt.mp hp.2).2.le⟩⟩
    change |lam * p.2.1| < 1 * δ
    rw [abs_mul, abs_of_pos hlam, one_mul]
    nlinarith [hp.1, abs_nonneg p.2.1]
  have hΩ : IsOpen {p : Circle × (ℝ × ℝ) | |p.2.1| < 1 * δ ∧ p.2.2 ∈ Ioo a₀ b₀} :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
      (isOpen_Ioo.preimage (continuous_snd.comp continuous_snd))
  have hR := contMDiff_rimReparam lam hτ b
  refine ⟨hsm.comp hR.contMDiffOn fun p hp => hmaps p hp, hinj.comp
    (rimReparam_injOn hlam.ne' hτ hτd b) fun p hp => hmaps p hp, fun p hp => ?_,
    fun p hp => ?_⟩
  · have hFd : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) I (rimParam Fl C 1)
        (rimReparam lam τ b p) :=
      ((hsm _ (hmaps p hp)).contMDiffAt (hΩ.mem_nhds (hmaps p hp))).mdifferentiableAt hn
    have hRd := (hR p).mdifferentiableAt hn
    rw [mfderiv_comp p hFd hRd]
    exact (himm _ (hmaps p hp).1 (hmaps p hp).2).comp (rimReparam_mfderiv_injective
      hlam.ne' hτ b p (hτd _ ⟨(abs_lt.mp hp.2).1.le, (abs_lt.mp hp.2).2.le⟩).ne')
  · obtain ⟨h1, h2⟩ := hval _ (hmaps p hp).1 (hmaps p hp).2
    exact ⟨h1, h2⟩

end Param

section Chart

variable {Y M HM : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Y] [TopologicalSpace HM]
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) HM} [TopologicalSpace M] [ChartedSpace HM M]

theorem exists_rimChart_of_param (ι : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) J Y M ∞)
    (hι : ι.source = univ) (G : Circle × (ℝ × ℝ) → Y)
    (hG : ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G
      {p | p.2 ∈ rimBox 2})
    (hGinj : InjOn G {p | p.2 ∈ rimBox 2})
    (hGimm : ∀ p : Circle × (ℝ × ℝ), p.2 ∈ rimBox 2 →
      Injective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G p)) :
    ∃ χ : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ × ℝ)) J (Circle × (ℝ × ℝ)) M ∞,
      (∀ p, p ∈ χ.source ↔ p.2 ∈ rimBox 2) ∧ ∀ p, p.2 ∈ rimBox 2 → χ p = ι (G p) := by
  have hΩ : IsOpen {p : Circle × (ℝ × ℝ) | p.2 ∈ rimBox 2} :=
    (isOpen_rimBox 2).preimage continuous_snd
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × (ℝ × ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  obtain ⟨χY, hs, -, hχY⟩ := Manifold.exists_partialDiffeomorph_of_injOn_immersion G hΩ hG hGinj
    (fun p hp => hGimm p hp) hd
  refine ⟨χY.trans ι, fun p => ?_, fun p _ => ?_⟩
  · change p ∈ χY.source ∩ χY ⁻¹' ι.source ↔ _
    rw [hs, hι, preimage_univ, inter_univ]
    rfl
  · change ι (χY p) = ι (G p)
    rw [hχY]

end Chart

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

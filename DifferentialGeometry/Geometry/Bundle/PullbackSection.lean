module

public import DifferentialGeometry.Geometry.Bundle.Section

@[expose] public section

open Bundle

open scoped Manifold ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : N → B} {U : Set N}

theorem ContMDiffOn.add_pullbackSection
    {s t : ∀ n, V (f n)}
    (hs : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (s n)) U)
    (ht : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (t n)) U) :
    ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (s n + t n)) U :=
  hs.add_bundle ht

theorem ContMDiffOn.smul_pullbackSection
    (c : ℝ) {s : ∀ n, V (f n)}
    (hs : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (s n)) U) :
    ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (c • s n)) U := by
  have hc : ContMDiffOn I' 𝓘(ℝ, ℝ) ∞ (fun _ : N => c) U := contMDiffOn_const
  exact hc.smul_bundle hs

theorem ContMDiffOn.sub_pullbackSection
    {s t : ∀ n, V (f n)}
    (hs : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (s n)) U)
    (ht : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (t n)) U) :
    ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) (s n - t n)) U := by
  have hneg : ContMDiffOn I' (I.prod 𝓘(ℝ, F)) ∞
      (fun n => TotalSpace.mk' F (E := V) (f n) ((-1 : ℝ) • t n)) U :=
    ContMDiffOn.smul_pullbackSection (-1) ht
  simpa only [sub_eq_add_neg, neg_one_smul] using
    (ContMDiffOn.add_pullbackSection hs hneg)

end

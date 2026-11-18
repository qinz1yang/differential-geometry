module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceFibres
public import DifferentialGeometry.Topology.Manifold.BaseChart
public import DifferentialGeometry.Geometry.Fibration.CircleSlimLocalTriviality
public import DifferentialGeometry.Topology.Manifold.ProductChart
public import DifferentialGeometry.Topology.Fibration.ProductChartLocalRecord
public import DifferentialGeometry.Topology.Manifold.OneManifold.CircleConsequences

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Topology Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold

section CircleChart

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HN : Type} [TopologicalSpace HN] {I : ModelWithCorners ℝ E HN} [I.Boundaryless]
  {N : Type} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold I ∞ N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem smoothProductChartAt_circle_of_record {k : ℕ} (hk : 0 < k)
    (hdimE : Module.finrank ℝ E = k + 1)
    (ι : N → M) (hι : IsSmoothEmbedding I IM ∞ ι) (hιint : ∀ x, IM.IsInteriorPoint (ι x))
    (f : M → H) (X : Set M) (B : Set H)
    (κ : H →L[ℝ] EuclideanSpace ℝ (Fin k)) (σ₀ : EuclideanSpace ℝ (Fin k) → H)
    (Wb Mk O' Pi : Set H) {r : ℝ}
    (hB : B = Wb ∩ O') (hO' : IsOpen O') (hMk : IsOpen Mk) (hPi : IsOpen Pi)
    (ha : ContDiffOn ℝ ∞ σ₀ (ball (0 : EuclideanSpace ℝ (Fin k)) r))
    (hb : ∀ b ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r, σ₀ b ∈ Wb ∩ Mk ∧ κ (σ₀ b) = b)
    (hc : ∀ y ∈ Wb ∩ Mk, κ y ∈ ball (0 : EuclideanSpace ℝ (Fin k)) r ∧ σ₀ (κ y) = y)
    (hXι : X ⊆ range ι) (himg : f '' X = B) (hXopen : IsOpen (ι ⁻¹' X))
    (hfι : Continuous (f ∘ ι))
    (hg : ContMDiff I (𝓡 k) ∞ (fun x => κ (f (ι x))))
    (hreg : ∀ x, ι x ∈ X → f (ι x) ∈ Mk → f (ι x) ∈ Pi →
      Surjective (mfderiv I (𝓡 k) (fun x => κ (f (ι x))) x))
    (hprop : ∀ Kc ⊆ B, IsCompact Kc → IsCompact (X ∩ f ⁻¹' Kc))
    {y : H} (hy : y ∈ B) (hyM : y ∈ Mk) (hyP : y ∈ Pi)
    (hconn : IsConnected {x | ι x ∈ X ∧ f (ι x) = y}) :
    SmoothProductChartAt IM (𝓡 1) (F := Circle) k f X B y := by
  classical
  have hyWO : y ∈ Wb ∩ O' := hB ▸ hy
  obtain ⟨hκy, hσy⟩ := hc y ⟨hyWO.1, hyM⟩
  let g : N → EuclideanSpace ℝ (Fin k) := fun x => κ (f (ι x))
  let R₀ : Set N := {x | ι x ∈ X ∧ f (ι x) ∈ Mk ∩ Pi}
  have hR₀ : IsOpen R₀ := hXopen.inter ((hMk.inter hPi).preimage hfι)
  have hS : R₀ ∩ g ⁻¹' {κ y} = {x | ι x ∈ X ∧ f (ι x) = y} := by
    ext x
    constructor
    · rintro ⟨⟨hxX, hxM⟩, hxg⟩
      have hfB : f (ι x) ∈ B := himg ▸ mem_image_of_mem f hxX
      rw [hB] at hfB
      refine ⟨hxX, ?_⟩
      rw [← (hc _ ⟨hfB.1, hxM.1⟩).2, show κ (f (ι x)) = κ y from hxg, hσy]
    · rintro ⟨hxX, hxy⟩
      exact ⟨⟨hxX, hxy ▸ ⟨hyM, hyP⟩⟩, by rw [mem_preimage, mem_singleton_iff]; exact congrArg κ hxy⟩
  have hcpt : IsCompact {x | ι x ∈ X ∧ f (ι x) = y} := by
    have h := hprop {y} (singleton_subset_iff.mpr hy) isCompact_singleton
    rw [hι.isEmbedding.isCompact_iff]
    convert h using 1
    ext p
    constructor
    · rintro ⟨x, ⟨hxX, hxy⟩, rfl⟩
      exact ⟨hxX, hxy⟩
    · rintro ⟨hpX, hpy⟩
      obtain ⟨x, rfl⟩ := hXι hpX
      exact ⟨x, ⟨hpX, hpy⟩, rfl⟩
  obtain ⟨ψ, hψ, hψr⟩ := DifferentialGeometry.Topology.Manifold.OneManifold.exists_circle_embedding_of_connected_regularFiber hdimE g hg R₀ hR₀
    (κ y) (fun x hx hxg => hreg x hx.1 hx.2.1 hx.2.2) (hS ▸ hcpt) (hS ▸ hconn)
  exact smoothProductChartAt_of_record hk (by omega) (𝓡 1) ι hι hιint f X B κ σ₀ Wb Mk O' Pi
    hB hO' hMk hPi ha hb hc hXι himg hXopen hfι hg hreg hprop hy hyM hyP ψ hψ (hψr.trans hS)

end CircleChart

end DifferentialGeometry.Geometry.Collapse

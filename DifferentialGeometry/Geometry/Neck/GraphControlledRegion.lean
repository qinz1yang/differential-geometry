import Mathlib.Order.Interval.Set.OrdConnected
import DifferentialGeometry.Geometry.Neck.Chart
import DifferentialGeometry.Topology.Connected.EndpointCollarStrip
import DifferentialGeometry.Topology.Embedding.GraphCollarCover
import DifferentialGeometry.Topology.Embedding.ProductChartInwardSegment
import DifferentialGeometry.Topology.Manifold.OrientedProductChart
import DifferentialGeometry.Topology.Embedding.GraphCollarSeparation

noncomputable section
open Set Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold DifferentialGeometry.Topology.Embedding

namespace DifferentialGeometry.Geometry.Neck

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private instance : PathConnectedSpace S² :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (by simp [← Module.finrank_eq_rank] :
      1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3))) _ zero_le_one)

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M]

private theorem oriented_image_eq (C : cylindricalChart J (M := M))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (O : TopologicalSpace.Opens (S² × ℝ))
    (hO : ∀ x : S² × ℝ, x ∈ O ↔ (x.1, σ * x.2) ∈ C.domain)
    (Φ : O ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ C.target)
    (hΦ : ∀ x : O, Φ x = C.chart ⟨((x : S² × ℝ).1, σ * (x : S² × ℝ).2),
      (hO x).mp x.property⟩) (B : Set (S² × ℝ)) :
    (fun x : O ↦ (Φ.toHomeomorph x : M)) '' ((Subtype.val : O → S² × ℝ) ⁻¹' B) =
      C.region {x | (((x : C.domain) : S² × ℝ).1, σ * (x : S² × ℝ).2) ∈ B} := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [cylindricalChart.region, image_image]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨((x : S² × ℝ).1, σ * (x : S² × ℝ).2), (hO x).mp x.property⟩, ?_, ?_⟩
    · change ((x : S² × ℝ).1, σ * (σ * (x : S² × ℝ).2)) ∈ B
      rw [← mul_assoc, hσσ, one_mul]
      exact hx
    · exact congrArg Subtype.val (hΦ x).symm
  · rintro ⟨x, hx, rfl⟩
    have hm : ((x : S² × ℝ).1, σ * (x : S² × ℝ).2) ∈ O := by
      apply (hO _).mpr
      change ((x : S² × ℝ).1, σ * (σ * (x : S² × ℝ).2)) ∈ C.domain
      rw [← mul_assoc, hσσ, one_mul]
      exact x.property
    refine ⟨⟨((x : S² × ℝ).1, σ * (x : S² × ℝ).2), hm⟩, hx, ?_⟩
    change (Φ ⟨((x : S² × ℝ).1, σ * (x : S² × ℝ).2), hm⟩ : M) = (C.chart x : M)
    rw [hΦ]
    apply congrArg (fun z : C.domain ↦ (C.chart z : M))
    apply Subtype.ext
    change ((x : S² × ℝ).1, σ * (σ * (x : S² × ℝ).2)) = (x : S² × ℝ)
    rw [← mul_assoc, hσσ, one_mul]

theorem cylindricalChart.between_subset_controlled_of_signed_graph_collars
    {W : Type*} [TopologicalSpace W] [PreconnectedSpace W] [T2Space M]
    (C : cylindricalChart J (M := M)) (ι : W → M) (hι : Continuous ι)
    (hinj : Function.Injective ι)
    (P₀ K₀ Q₀ P₁ K₁ Q₁ : Set W)
    (hP₀ : IsClosed P₀) (hK₀ : IsClosed K₀) (hQ₀ : IsClosed Q₀)
    (hP₁ : IsClosed P₁) (hK₁ : IsClosed K₁) (hQ₁ : IsClosed Q₁)
    (hcover₀ : P₀ ∪ K₀ ∪ Q₀ = univ) (hcover₁ : P₁ ∪ K₁ ∪ Q₁ = univ)
    (hdisj₀ : Disjoint P₀ Q₀) (hdisj₁ : Disjoint P₁ Q₁)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (a b c d : S² → ℝ) (ha : Continuous a) (hd : Continuous d)
    (hab : ∀ p, a p < b p) (hbc : ∀ p, b p < c p) (hcd : ∀ p, c p < d p)
    (B : Set ℝ) (hB : OrdConnected B)
    (hBa : ∀ p, σ * a p ∈ B) (hBd : ∀ p, σ * d p ∈ B)
    (hsource : ∀ p : S², ∀ t ∈ B, (p, t) ∈ C.domain)
    (himage₀ : ι '' K₀ = C.region {x | a (x : S² × ℝ).1 ≤ σ * (x : S² × ℝ).2 ∧
      σ * (x : S² × ℝ).2 ≤ b (x : S² × ℝ).1})
    (himage₁ : ι '' K₁ = C.region {x | c (x : S² × ℝ).1 ≤ σ * (x : S² × ℝ).2 ∧
      σ * (x : S² × ℝ).2 ≤ d (x : S² × ℝ).1})
    (hleft : C.region {x | σ * (x : S² × ℝ).2 = a (x : S² × ℝ).1} ⊆ ι '' (P₀ ∩ K₀))
    (hright : C.region {x | σ * (x : S² × ℝ).2 = d (x : S² × ℝ).1} ⊆ ι '' (K₁ ∩ Q₁)) :
    (interior P₀)ᶜ ∩ (interior Q₁)ᶜ ⊆
      ι ⁻¹' C.region {x | (x : S² × ℝ).2 ∈ B} := by
  obtain ⟨O, hO, Φ, hΦ, _⟩ := exists_oriented_product_chart C.domain C.target C.chart σ hσ
  have hsig : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsourceO : ∀ p : S², ∀ t ∈ B, (p, σ * t) ∈ O := by
    intro p t ht
    apply (hO (p, σ * t)).mpr
    have heq : σ * (σ * t) = t := by rw [← mul_assoc, hsig, one_mul]
    simpa [heq] using hsource p t ht
  have hband0 : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1}) =
      C.region {x : C.domain | a (x : S² × ℝ).1 ≤ σ * (x : S² × ℝ).2 ∧
        σ * (x : S² × ℝ).2 ≤ b (x : S² × ℝ).1} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ
      (B := {x : S² × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1})]
    congr 1
  have hband1 : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | c x.1 ≤ x.2 ∧ x.2 ≤ d x.1}) =
      C.region {x : C.domain | c (x : S² × ℝ).1 ≤ σ * (x : S² × ℝ).2 ∧
        σ * (x : S² × ℝ).2 ≤ d (x : S² × ℝ).1} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ
      (B := {x : S² × ℝ | c x.1 ≤ x.2 ∧ x.2 ≤ d x.1})]
    congr 1
  have hlevelA : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' range (fun p : S² => (p, a p))) =
      C.region {x : C.domain | σ * (x : S² × ℝ).2 = a (x : S² × ℝ).1} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ (B := range (fun p : S² => (p, a p)))]
    congr 1
    ext x
    simp only [Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy, hay⟩
      rw [hy] at hay
      exact hay.symm
    · intro hx
      exact ⟨(x : S² × ℝ).1, rfl, hx.symm⟩
  have hlevelD : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' range (fun p : S² => (p, d p))) =
      C.region {x : C.domain | σ * (x : S² × ℝ).2 = d (x : S² × ℝ).1} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ (B := range (fun p : S² => (p, d p)))]
    congr 1
    ext x
    simp only [Set.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨y, hy, hay⟩
      rw [hy] at hay
      exact hay.symm
    · intro hx
      exact ⟨(x : S² × ℝ).1, rfl, hx.symm⟩
  have hbandB : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | σ * x.2 ∈ B}) =
      C.region {x : C.domain | (x : S² × ℝ).2 ∈ B} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ
      (B := {x : S² × ℝ | σ * x.2 ∈ B})]
    congr 1
    ext x
    change σ * (σ * (x : S² × ℝ).2) ∈ B ↔ (x : S² × ℝ).2 ∈ B
    rw [← mul_assoc, hsig, one_mul]
  have hmain :=
    DifferentialGeometry.Topology.GraphCollar.between_subset_controlled_of_graph_collars
      ι hι hinj P₀ K₀ Q₀ P₁ K₁ Q₁ hP₀ hK₀ hQ₀ hP₁ hK₁ hQ₁ hcover₀ hcover₁
      hdisj₀ hdisj₁ O C.target Φ.toHomeomorph σ hσ a b c d ha hd hab hbc hcd B hB
      hBa hBd hsourceO (himage₀.trans hband0.symm) (himage₁.trans hband1.symm)
      (hlevelA.le.trans hleft) (hlevelD.le.trans hright)
  intro w hw
  have hw' := hmain hw
  rwa [hbandB] at hw'

theorem cylindricalChart.endpoint_subset_controlled_and_inward_of_signed_graph_collar
    {W : Type*} [TopologicalSpace W] [T2Space M]
    (C : cylindricalChart J (M := M)) (ι : W → M)
    (hι : _root_.Topology.IsClosedEmbedding ι)
    (hregular : closure (interior (range ι)) = range ι)
    (hconnected : IsPreconnected (interior (range ι)))
    (P K Q : Set W) (hP : IsClosed P) (hK : IsClosed K) (hQ : IsClosed Q)
    (hcover : P ∪ K ∪ Q = univ) (hdisj : Disjoint P Q)
    (Sminus Splus : Set W)
    (hboundary : frontier (range ι) = ι '' Sminus ∪ ι '' Splus)
    (hplusQ : Splus ⊆ Q) (hinternal : ι '' K ⊆ interior (range ι))
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (t₀ : ℝ) (a b : S² → ℝ) (ha : Continuous a) (hb : Continuous b)
    (h₀a : ∀ p, t₀ < a p) (hab : ∀ p, a p < b p)
    (B : Set ℝ) (hB : OrdConnected B) (hB₀ : σ * t₀ ∈ B) (hBb : ∀ p, σ * b p ∈ B)
    (hsource : ∀ p : S², ∀ t ∈ B, (p, t) ∈ C.domain)
    (hminus : ι '' Sminus = C.region {x | σ * (x : S² × ℝ).2 = t₀})
    (hcollar : ι '' K = C.region {x | a (x : S² × ℝ).1 ≤ σ * (x : S² × ℝ).2 ∧
      σ * (x : S² × ℝ).2 ≤ b (x : S² × ℝ).1})
    (hfar : ι '' (K ∩ Q) = C.region {x | σ * (x : S² × ℝ).2 = b (x : S² × ℝ).1}) :
    (interior Q)ᶜ ⊆ ι ⁻¹' C.region {x | (x : S² × ℝ).2 ∈ B} ∧
      ∃ d : ℝ, 0 < d ∧
        ∃ hsegment : ∀ p : S², ∀ t ∈ Icc (0 : ℝ) d, (p, σ * (t₀ + t)) ∈ C.domain,
          ∀ p t (ht : t ∈ Icc (0 : ℝ) d),
            (C.chart ⟨(p, σ * (t₀ + t)), hsegment p t ht⟩ : M) ∈ range ι := by
  obtain ⟨O, hO, Φ, hΦ, _⟩ := exists_oriented_product_chart C.domain C.target C.chart σ hσ
  have hsig : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hsourceO : ∀ p : S², ∀ t ∈ B, (p, σ * t) ∈ O := by
    intro p t ht
    apply (hO (p, σ * t)).mpr
    have heq : σ * (σ * t) = t := by rw [← mul_assoc, hsig, one_mul]
    simpa [heq] using hsource p t ht
  have hband : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1}) =
      C.region {x : C.domain | a (x : S² × ℝ).1 ≤ σ * (x : S² × ℝ).2 ∧
        σ * (x : S² × ℝ).2 ≤ b (x : S² × ℝ).1} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ
      (B := {x : S² × ℝ | a x.1 ≤ x.2 ∧ x.2 ≤ b x.1})]
    congr 1
  have hlevelT : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | x.2 = t₀}) =
      C.region {x : C.domain | σ * (x : S² × ℝ).2 = t₀} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ (B := {x : S² × ℝ | x.2 = t₀})]
    congr 1
  have hlevelB : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | x.2 = b x.1}) =
      C.region {x : C.domain | σ * (x : S² × ℝ).2 = b (x : S² × ℝ).1} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ (B := {x : S² × ℝ | x.2 = b x.1})]
    congr 1
  have hbandB : (fun x : O => (Φ.toHomeomorph x : M)) ''
      ((Subtype.val : O → S² × ℝ) ⁻¹' {x : S² × ℝ | σ * x.2 ∈ B}) =
      C.region {x : C.domain | (x : S² × ℝ).2 ∈ B} := by
    rw [oriented_image_eq C σ hσ O hO Φ hΦ
      (B := {x : S² × ℝ | σ * x.2 ∈ B})]
    congr 1
    ext x
    change σ * (σ * (x : S² × ℝ).2) ∈ B ↔ (x : S² × ℝ).2 ∈ B
    rw [← mul_assoc, hsig, one_mul]
  have hmain :=
    DifferentialGeometry.Topology.GraphCollar.graph_collar_separation
      ι hι hregular hconnected P K Q hP hK hQ hcover hdisj Sminus Splus hboundary
      hplusQ hinternal O C.target Φ.toHomeomorph σ hσ t₀ a b ha hb h₀a hab B hB
      hB₀ hBb hsourceO (hminus.trans hlevelT.symm) (hcollar.trans hband.symm)
      (hfar.trans hlevelB.symm)
  constructor
  · intro w hw
    have hw' := hmain.1 hw
    rwa [hbandB] at hw'
  · obtain ⟨r, hr, hseg, hin⟩ := hmain.2
    refine ⟨r, hr, ?_, ?_⟩
    · intro p t ht
      exact (hO (p, t₀ + t)).mp (hseg p t ht)
    · intro p t ht
      have h := hin p t ht
      change (Φ ⟨(p, t₀ + t), hseg p t ht⟩ : M) ∈ range ι at h
      rw [hΦ] at h
      simpa only using h

end DifferentialGeometry.Geometry.Neck

module

public import DifferentialGeometry.Geometry.Thurston.Models

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data

structure SeifertData where
  k : ℕ
  ports : ℕ
  cones : List (ℕ × ℤ)
  normals : List ℤ
  one_le_k : 1 ≤ k
  k_le_three : k ≤ 3
  two_le_of_mem_cones : ∀ c ∈ cones, 2 ≤ c.1
  gcd_eq_one_of_mem_cones : ∀ c ∈ cones, Int.gcd (c.1 : ℤ) c.2 = 1
  ports_add_length_add_length : ports + cones.length + normals.length = k

namespace SeifertData

def orbChi (d : SeifertData) : ℚ :=
  2 - d.ports - (d.cones.map fun c : ℕ × ℤ => 1 - 1 / (c.1 : ℚ)).sum

def euler (d : SeifertData) : ℚ :=
  -((d.cones.map fun c : ℕ × ℤ => (c.2 : ℚ) / c.1).sum +
    (d.normals.map fun q : ℤ => (q : ℚ)).sum)

def retwist (d : SeifertData) (δ : Fin (d.cones.length + d.normals.length) → ℤ) :
    SeifertData where
  k := d.k
  ports := d.ports
  cones := List.ofFn fun i : Fin d.cones.length =>
    (d.cones[i].1, d.cones[i].2 - d.cones[i].1 * δ (Fin.castAdd _ i))
  normals := List.ofFn fun j : Fin d.normals.length => d.normals[j] - δ (Fin.natAdd _ j)
  one_le_k := d.one_le_k
  k_le_three := d.k_le_three
  two_le_of_mem_cones c hc := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    exact d.two_le_of_mem_cones d.cones[i] (List.getElem_mem _)
  gcd_eq_one_of_mem_cones c hc := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    rw [Int.gcd_sub_mul_left_right]
    exact d.gcd_eq_one_of_mem_cones d.cones[i] (List.getElem_mem _)
  ports_add_length_add_length := by simpa using d.ports_add_length_add_length

def IsSolidTorus (d : SeifertData) : Prop := d.ports = 1 ∧ d.cones.length ≤ 1

end SeifertData

abbrev ClosedData : Type := {d : SeifertData // d.ports = 0}

abbrev OpenGoodData : Type := {d : SeifertData // 0 < d.ports ∧ ¬ d.IsSolidTorus}

def closedTable (d : ClosedData) : ThurstonModel :=
  if 0 < d.1.orbChi then (if d.1.euler = 0 then .sphericalProduct else .spherical)
  else if d.1.orbChi = 0 then (if d.1.euler = 0 then .euclidean else .nil)
  else if d.1.euler = 0 then .hyperbolicProduct else .universalSL2

def openTable (d : OpenGoodData) : ThurstonModel :=
  if d.1.orbChi = 0 then .euclidean else .hyperbolicProduct

namespace SeifertData

def modelOf (d : SeifertData) (hclosed : d.ports = 0) : ThurstonModel :=
  closedTable ⟨d, hclosed⟩

def openModelOf (d : SeifertData) (hopen : 0 < d.ports) (hgood : ¬ d.IsSolidTorus) :
    ThurstonModel :=
  openTable ⟨d, hopen, hgood⟩

private def sphereProductExample : SeifertData :=
  ⟨3, 0, [(2, 1), (2, -1)], [0], by norm_num, le_rfl, by decide, by decide, rfl⟩

private def flatTriangleExample : SeifertData :=
  ⟨3, 0, [(3, 1), (3, 1), (3, -2)], [], by norm_num, le_rfl, by decide, by decide, rfl⟩

private def hyperbolicTriangleExample : SeifertData :=
  ⟨3, 0, [(5, 1), (5, 1), (5, -2)], [], by norm_num, le_rfl, by decide, by decide, rfl⟩

private def platonicExample : SeifertData :=
  ⟨3, 0, [(2, 1), (3, 1), (5, 1)], [], by norm_num, le_rfl, by decide, by decide, rfl⟩

private def collarExample : SeifertData :=
  ⟨2, 2, [], [], by norm_num, by norm_num, by decide, by decide, rfl⟩

private def twistedBundleExample : SeifertData :=
  ⟨3, 1, [(2, 1), (2, 1)], [], by norm_num, le_rfl, by decide, by decide, rfl⟩

private def pantsExample : SeifertData :=
  ⟨3, 3, [], [], by norm_num, le_rfl, by decide, by decide, rfl⟩

end SeifertData

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data

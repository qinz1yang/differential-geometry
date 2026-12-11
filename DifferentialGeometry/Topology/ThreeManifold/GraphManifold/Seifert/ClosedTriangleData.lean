module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data

public section

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data.SeifertData



theorem k_eq_three_of_closedTriangle (d : SeifertData) (hc : d.ports = 0)
    (h3 : d.cones.length = 3) : d.k = 3 := by
  have h := d.ports_add_length_add_length
  have hk := d.k_le_three
  omega

theorem normals_eq_nil_of_closedTriangle (d : SeifertData) (hc : d.ports = 0)
    (h3 : d.cones.length = 3) : d.normals = [] := by
  have h := d.ports_add_length_add_length
  have hk := d.k_le_three
  exact List.eq_nil_of_length_eq_zero (by omega)



end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Data.SeifertData

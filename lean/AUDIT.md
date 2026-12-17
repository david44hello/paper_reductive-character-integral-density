# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 27 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 21.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RedChar.eq_10_index` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.lem_3_3_cartan_factor` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.lem_3_3_coxeter_matrix` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.lem_3_3_det` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.lem_3_3_inverse` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.lem_3_3_root_system_det` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.lem_6_3_injective` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_2_1_dense` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_2_1_zariski` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_2_3_cos_sin` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_2_3_integral` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_2_3_rotation` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_2_3_sigma` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_4_1_seed` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_4_2_commutator` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_4_2_typeA` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_4_3_no_fixed` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_3_4_3_root_system` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_7_2_bounds` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_7_2_det_classical` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_7_2_det_exceptional` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.prop_7_2_values` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.sec3_2_E1_degree` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.sec3_3_coreflection` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.sec3_3_coxeter_action` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.sec3_3_simpleRefl_coroot` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RedChar.thm_1_1_degree_bound` | 3 | `Classical.choice`, `Quot.sound`, `propext` |

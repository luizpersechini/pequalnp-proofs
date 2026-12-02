import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131159 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642710090273710304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [8, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [10, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131864 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379752969121754848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [3, 14]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [12, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

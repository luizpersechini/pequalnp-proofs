import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_132379 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14704195668890591402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 15]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

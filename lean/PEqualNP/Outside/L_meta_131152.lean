import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131152 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689556989516095624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [12]⟩, ⟨.not, [9]⟩, ⟨.and, [7, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [16, 17]⟩], 18⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

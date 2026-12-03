import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134830 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18382297418547333144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 5]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 3]⟩, ⟨.not, [11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

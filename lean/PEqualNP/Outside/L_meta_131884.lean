import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131884 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3372332781736550592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [2, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [3, 9]⟩, ⟨.not, [6]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [13, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

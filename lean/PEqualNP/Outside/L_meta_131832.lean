import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131832 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269438556848213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.not, [6]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [10, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.and, [8, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

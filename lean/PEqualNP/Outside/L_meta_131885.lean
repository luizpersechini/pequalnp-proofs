import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_131885 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15602960310233788416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)

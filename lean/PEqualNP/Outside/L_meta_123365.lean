import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123365.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_123365.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_123365 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24620395 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_123365.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_123365.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

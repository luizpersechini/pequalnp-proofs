import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133950.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133950.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133950 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561057 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133950.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133950.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

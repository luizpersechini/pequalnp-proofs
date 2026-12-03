import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133944.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 19]⟩], 21⟩

end PEqualNP.Outside.L_meta_133944.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133944 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560289 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133944.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133944.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

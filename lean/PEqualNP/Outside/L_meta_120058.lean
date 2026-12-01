import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120058.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [9, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_120058.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_120058 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331681 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120058.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120058.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133692.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 5]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [16, 18]⟩], 19⟩

end PEqualNP.Outside.L_meta_133692.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_133692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563437 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133692.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133692.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120098.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 2]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [10, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 17]⟩], 18⟩

end PEqualNP.Outside.L_meta_120098.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_120098 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397633 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120098.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120098.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

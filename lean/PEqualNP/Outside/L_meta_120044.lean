import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120044.W

def C : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [11, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 13]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [15]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_120044.W

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_120044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18324705 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_120044.W.C, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_120044.W.C],
   by first | decide | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel) | (unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack PEqualNP.MetaComplexity.NestedCover.gateAt; decide +kernel),
   by decide,
   by first | decide +kernel | (unfold PEqualNP.Represents.Represents; decide +kernel)⟩

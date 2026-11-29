import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72046 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608869 (5 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [9, 4] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [8, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [3, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [7, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [11, 2] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [8, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [13, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 12] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [17, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.not, inputs := [16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [20, 18] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 5] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [21, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [15, 23] }], output := 24 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

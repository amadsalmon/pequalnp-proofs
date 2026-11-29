import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_68748 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39887280882 (6 * i.val + j.val)) C) := by
  refine ⟨({ gates := [{ op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [4, 1] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [11, 3] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [1, 0] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 7] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [9, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 15] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [14, 6] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [2, 8] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [0, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [5, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [12, 16] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [19, 13] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [18, 17] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [20, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [24, 23] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [13, 19] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [25, 10] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [28, 21] }, { op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [27, 29] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [26, 22] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [25, 31] }, { op := PEqualNP.CircuitLowerBounds.GateOp.or, inputs := [32, 30] }], output := 33 } : PEqualNP.CircuitLowerBounds.Circuit), ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel

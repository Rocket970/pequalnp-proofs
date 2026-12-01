import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120214
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

lemma mono : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_120214

theorem PEqualNP.Outside.L_meta_120214 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423843 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_120214.C0, PEqualNP.Outside.L_meta_120214.mono, PEqualNP.Outside.L_meta_120214.reads, by decide, by decide +kernel⟩

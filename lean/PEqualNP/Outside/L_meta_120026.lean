import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120026
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

lemma mono : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_120026

theorem PEqualNP.Outside.L_meta_120026 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299331 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_120026.C0, PEqualNP.Outside.L_meta_120026.mono, PEqualNP.Outside.L_meta_120026.reads, by decide, by decide +kernel⟩

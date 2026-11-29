import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79958
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [2, 20]⟩, ⟨GateOp.and, [13, 22]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.and, [19, 24]⟩], 25⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_79958

theorem PEqualNP.Outside.L_meta_79958 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 281618028 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_79958.C0, PEqualNP.Outside.L_meta_79958.mono, PEqualNP.Outside.L_meta_79958.reads, by decide, by decide +kernel⟩

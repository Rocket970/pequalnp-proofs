import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80838
open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [12, 3]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [16, 3]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [18, 2]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.or, [20, 2]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [6, 21]⟩, ⟨GateOp.and, [7, 19]⟩, ⟨GateOp.and, [8, 15]⟩, ⟨GateOp.and, [9, 13]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.and, [11, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [29, 25]⟩, ⟨GateOp.or, [30, 26]⟩, ⟨GateOp.or, [31, 27]⟩, ⟨GateOp.or, [32, 28]⟩], 33⟩

lemma mono : PEqualNP.MetaComplexity.Monotone2 C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp

lemma reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide

end PEqualNP.Outside.L_meta_80838

theorem PEqualNP.Outside.L_meta_80838 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 28 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59692987643 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80838.C0, PEqualNP.Outside.L_meta_80838.mono, PEqualNP.Outside.L_meta_80838.reads, by decide, by decide +kernel⟩

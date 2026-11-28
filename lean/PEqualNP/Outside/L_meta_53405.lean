import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53405

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.and, [1, 2]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.not, [12]⟩], 13⟩

private lemma replay : ∀ i j : Fin 5, witness.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4185 : ℕ).testBit (5 * min i.val j.val + max i.val j.val) := by
  decide +kernel

end PEqualNP.Outside.L_meta_53405

theorem PEqualNP.Outside.L_meta_53405 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4185 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_53405.witness, ?_, ?_, PEqualNP.Outside.L_meta_53405.replay⟩
  · simp [PEqualNP.Outside.L_meta_53405.witness, PEqualNP.MetaComplexity.FanInTwo]
  · decide

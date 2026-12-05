import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162812_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_162812_aux

theorem PEqualNP.Outside.L_meta_162812 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2700124400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_162812_aux.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_162812_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel

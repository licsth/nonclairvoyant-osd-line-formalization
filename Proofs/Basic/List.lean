import Mathlib.Data.List.Basic

/-!
# Facts about lists
-/

namespace ServiceWithDelay

theorem getLastD_append {α : Type*} (x : α) (l₁ l₂ : List α) :
    (l₁ ++ l₂).getLastD x = l₂.getLastD (l₁.getLastD x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons y l ih => rw [List.cons_append, List.getLastD_cons, List.getLastD_cons, ih]

end ServiceWithDelay

import FormalConjectures.Wikipedia.GoldbachConjecture
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Wheel421
import FiniteBase

/-! Glue the published, independently replayed finite certificate to the explicitly open tail. -/
namespace Wheel421

/-- This lower bound is an unproved hypothesis, not a theorem. -/
def Tail : Prop := ∀ n : ℕ, 50000 < n → Even n →
  22 * (Nat.nthRoot 11 n - 22) < (positions n).card

theorem goldbach_of_tail (h : Tail) : type_of% @GoldbachConjecture.goldbach := by
  intro n hn he
  by_cases hb : n ≤ 50000
  · exact OMA.solution n hn he hb
  · exact extract (Nat.lt_pow_nthRoot_add_one (by decide : 11 ≠ 0) n) (h n (by omega) he)

end Wheel421

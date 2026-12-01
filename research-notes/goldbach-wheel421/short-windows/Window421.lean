import Wheel421
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite short-window counting for the modulo-421 wheel. No analytic estimate is assumed as an axiom. -/
namespace Wheel421
open Finset

/-- Distinct possible first primes give distinct reflected starts, provided they do not exceed X. -/
theorem reflected_starts (P B : Finset ℕ) (X : ℕ) (hp : ∀ p ∈ P, p ≤ X) :
    (P.filter fun p => X-p ∈ B).card ≤ B.card := by
  apply Finset.card_le_card_of_injOn (fun p => X-p)
  · exact fun _ h => (Finset.mem_filter.mp h).2
  · intro p h q g he
    have h1 := hp p (Finset.mem_filter.mp h).1
    have h2 := hp q (Finset.mem_filter.mp g).1
    change X-p = X-q at he
    omega

def fiber (E : Finset (ℕ × ℕ)) (n : ℕ) : ℕ :=
  (E.filter fun z => z.1+z.2 = n).card

/-- The graph need not be a Cartesian product; the allowable second prime may depend on the first. -/
theorem fiber_le_clean (E : Finset (ℕ × ℕ)) (n : ℕ)
    (good : ∀ z ∈ E, (Odd z.1 ∧ keep z.1 = true ∧ z.1.Prime) ∧
      (Odd z.2 ∧ keep z.2 = true ∧ z.2.Prime)) : fiber E n ≤ (clean n).card := by
  classical
  unfold fiber
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp hz
    change z.1+z.2=n at hs
    obtain ⟨⟨ho1,hr1,hp⟩,ho2,hr2,hq⟩ := good z he
    have hd : n-z.1=z.2 := by omega
    have pp {x : ℕ} (hx : x.Prime) : IsPrimePow x :=
      (isPrimePow_nat_iff _).mpr ⟨x,1,hx,by decide,pow_one _⟩
    unfold clean
    apply Finset.mem_filter.mpr
    constructor
    · unfold positions
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (by omega), by rw [hd]; exact ⟨ho1,ho2,hr1,hr2,pp hp,pp hq⟩⟩
    · rw [hd]; exact ⟨hp,hq⟩
  · rintro ⟨a,b⟩ h ⟨c,d⟩ g e
    change a=c at e
    have h1 : a+b=n := (Finset.mem_filter.mp h).2
    have h2 : c+d=n := (Finset.mem_filter.mp g).2
    exact Prod.ext e (by omega)

/-- First and second moments force a lower bound on the number of distinct large fibers. -/
theorem popularity (S : Finset ℕ) (w : ℕ → ℕ) (t W k : ℕ)
    (hm : S.card*t + W ≤ ∑ n ∈ S, w n)
    (he : k*(∑ n ∈ S, w n ^ 2) < W ^ 2) :
    k < (S.filter fun n => t < w n).card := by
  classical
  let B := S.filter fun n => t < w n
  let D := S.filter fun n => ¬ t < w n
  have hpart : (∑ n ∈ B, w n) + (∑ n ∈ D, w n) = ∑ n ∈ S, w n :=
    Finset.sum_filter_add_sum_filter_not S (fun n => t < w n) w
  have hD : (∑ n ∈ D, w n) ≤ S.card*t := calc
    _ ≤ ∑ _n ∈ D, t := Finset.sum_le_sum fun n hn => Nat.le_of_not_gt (Finset.mem_filter.mp hn).2
    _ = D.card*t := by simp
    _ ≤ _ := Nat.mul_le_mul_right t (Finset.card_le_card (Finset.filter_subset ..))
  have hW : W ≤ ∑ n ∈ B, w n := by omega
  have hCS : (∑ n ∈ B, w n)^2 ≤ B.card * ∑ n ∈ B, w n^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq B (fun _ => (1 : ℕ)) w
  have hsum : (∑ n ∈ B, w n^2) ≤ ∑ n ∈ S, w n^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun _ _ _ => Nat.zero_le _
  change k < B.card
  by_contra! hsmall
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hW 2).trans (hCS.trans
    (Nat.mul_le_mul hsmall hsum)))) he

/-- Application to any admitted pair graph landing inside a specified window of targets. -/
theorem window_popularity (E : Finset (ℕ × ℕ)) (S : Finset ℕ) (t W k : ℕ)
    (good : ∀ z ∈ E, (Odd z.1 ∧ keep z.1 = true ∧ z.1.Prime) ∧
      (Odd z.2 ∧ keep z.2 = true ∧ z.2.Prime))
    (loc : ∀ z ∈ E, z.1+z.2 ∈ S) (hm : S.card*t + W ≤ E.card)
    (he : k*(∑ n ∈ S, fiber E n ^ 2) < W ^ 2) :
    k < (S.filter fun n => t < (clean n).card).card := by
  have hc : E.card = ∑ n ∈ S, fiber E n :=
    Finset.card_eq_sum_card_fiberwise (f := fun z : ℕ × ℕ => z.1+z.2) loc
  apply (popularity S (fiber E) t W k (hc ▸ hm) he).trans_le
  apply Finset.card_le_card
  intro n hn
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1,
    ((Finset.mem_filter.mp hn).2).trans_le (fiber_le_clean E n good)⟩

/-- A modulus in the square-root range cannot isolate one prescribed integer in the window. -/
theorem no_isolation {X H M n : ℕ} (hM : 2 ≤ M) (hsize : M*M ≤ H)
    (hx : X < n) (hn : n ≤ X+H) :
    ∃ m : ℕ, X < m ∧ m ≤ X+H ∧ m ≠ n ∧ m ≡ n [MOD M] := by
  have h2 : M+M ≤ H := calc
    M+M = 2*M := (two_mul M).symm
    _ ≤ M*M := Nat.mul_le_mul_right M hM
    _ ≤ H := hsize
  by_cases h : n+M ≤ X+H
  · exact ⟨n+M, by omega, h, by omega, by simp [Nat.ModEq]⟩
  · refine ⟨n-M, by omega, by omega, by omega, ?_⟩
    have he : n-M+M=n := by omega
    calc n-M ≡ n-M+M [MOD M] := by simp [Nat.ModEq]
         _ = n := he

end Wheel421

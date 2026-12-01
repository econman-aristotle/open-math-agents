import Wheel421
import Mathlib.Combinatorics.Pigeonhole

/-! Finite averaging over a set of targets, not a lower bound at a prescribed target. -/
namespace Wheel421

theorem somewhere {P Q S : Finset ℕ} {t : ℕ}
    (hP : ∀ p ∈ P, Odd p ∧ keep p = true ∧ p.Prime)
    (hQ : ∀ q ∈ Q, Odd q ∧ keep q = true ∧ q.Prime)
    (hm : ∀ p ∈ P, ∀ q ∈ Q, p+q ∈ S) (ht : S.card*t < P.card*Q.card) :
    ∃ n ∈ S, t < (clean n).card := by
  classical
  let f (z : ℕ × ℕ) := z.1 + z.2
  have hmap : ∀ z ∈ P ×ˢ Q, f z ∈ S := by
    intro z hz
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz
    exact hm _ hp _ hq
  have hsize : S.card*t < (P ×ˢ Q).card := by simpa only [Finset.card_product] using ht
  obtain ⟨n,hn,hh⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hsize
  refine ⟨n, hn, hh.trans_le ?_⟩
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro z hz
    obtain ⟨hz,hf⟩ := Finset.mem_filter.mp hz
    change z.1 + z.2 = n at hf
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hz
    obtain ⟨ho1,hr1,pr1⟩ := hP _ hp
    obtain ⟨ho2,hr2,pr2⟩ := hQ _ hq
    have hs : n - z.1 = z.2 := by omega
    have pp {p : ℕ} (h : p.Prime) : IsPrimePow p := (isPrimePow_nat_iff _).mpr ⟨p,1,h,by decide,pow_one _⟩
    unfold clean
    apply Finset.mem_filter.mpr
    constructor
    · unfold positions
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [hs]
      exact ⟨ho1,ho2,hr1,hr2,pp pr1,pp pr2⟩
    · rw [hs]; exact ⟨pr1,pr2⟩
  · rintro ⟨a,b⟩ h1 ⟨c,d⟩ h2 h
    change a = c at h
    have e1 : a+b=n := (Finset.mem_filter.mp h1).2
    have e2 : c+d=n := (Finset.mem_filter.mp h2).2
    exact Prod.ext h (by omega)

end Wheel421
